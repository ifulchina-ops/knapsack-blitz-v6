"""0/1 Knapsack Blitz solver v6 (exact in every regime).

v6 keeps the proven v3/v5 exact routes and spends its effort where
the server suite spends time:

  * tiny cases are solved inline (packed subset expansion for
    n <= 5, SWAR capacity DP for small capacities, packed
    meet-in-the-middle otherwise) with no tuple rebuilds;
  * duplicate-heavy cases are reduced per weight with a bounded
    top-k selection before any DP runs;
  * the core route density-sorts, repairs the order exactly,
    builds a greedy incumbent, strengthens it with a bounded
    one-for-one swap pass, and only then applies reduced-cost
    fixing -- the stronger incumbent shrinks the core and the
    residual capacity in the correlated regime;
  * the core itself is solved by branch-and-bound (integer LP
    bound with a carried break index, or the Martello-Toth bound
    where it pays), SWAR packed-field capacity/value DP, grouped
    monotone-queue DP, Pareto frontier, or packed
    meet-in-the-middle, chosen by limb-cost estimates.

Reads the single batch file in /input and writes /output/<id>.out.
"""
import os
import sys
from bisect import bisect_right
from heapq import nlargest
from itertools import accumulate

_INF = float("inf")
_VALUE_DIRECT_EST = 3000
_REDUCE_MIN_N = 500


def _mitm_tiny_lists(ws, vs, W, total_v):
    shift = total_v.bit_length()
    if shift < 1:
        shift = 1
    mask = (1 << shift) - 1
    limit = (W << shift) | mask
    mid = len(ws) // 2
    left = [0]
    for i in range(mid):
        d = (ws[i] << shift) | vs[i]
        left += [y for x in left if (y := x + d) <= limit]
    right = [0]
    for i in range(mid, len(ws)):
        d = (ws[i] << shift) | vs[i]
        right += [y for x in right if (y := x + d) <= limit]
    right.sort()
    rw = []
    rv = []
    rwa = rw.append
    rva = rv.append
    best = -1
    for x in right:
        vv = x & mask
        if vv > best:
            rwa(x >> shift)
            rva(vv)
            best = vv
    br = bisect_right
    ans = 0
    for x in left:
        cand = (x & mask) + rv[br(rw, W - (x >> shift)) - 1]
        if cand > ans:
            ans = cand
    return ans


def _mitm_lists(ws, vs, W, total_v):
    shift = total_v.bit_length()
    if shift < 1:
        shift = 1
    mask = (1 << shift) - 1
    n = len(ws)
    n1 = (2 * n + 2) // 3
    frontier = [0]
    for idx in range(n1):
        w = ws[idx]
        d = (w << shift) | vs[idx]
        merged = frontier + [x + d for x in frontier if (x >> shift) + w <= W]
        merged.sort()
        mvs = [x & mask for x in merged]
        frontier = [x for x, c in zip(merged, accumulate(mvs, max))
                    if (x & mask) == c]
        if len(frontier) > 20000 and idx + 1 < n1:
            out = frontier
            for k in range(idx + 1, n1):
                w2 = ws[k]
                d2 = (w2 << shift) | vs[k]
                out += [x + d2 for x in out if (x >> shift) + w2 <= W]
            out.sort()
            mvs = [x & mask for x in out]
            frontier = [x for x, c in zip(out, accumulate(mvs, max))
                        if (x & mask) == c]
            break
    rw = [x >> shift for x in frontier]
    rv = [x & mask for x in frontier]
    out = [0]
    for k in range(n1, n):
        w = ws[k]
        d = (w << shift) | vs[k]
        out += [x + d for x in out if (x >> shift) + w <= W]
    out.sort()
    mvs = [x & mask for x in out]
    right = [x for x, c in zip(out, accumulate(mvs, max)) if (x & mask) == c]
    ans = 0
    br = bisect_right
    for x in right:
        cand = (x & mask) + rv[br(rw, W - (x >> shift)) - 1]
        if cand > ans:
            ans = cand
    return ans


def _bnb(ws, vs, pw, pv, W, node_cap, ub, best0=0, mt=False):
    n = len(ws)
    best = best0
    if not best:
        room = W
        for i in range(n):
            wi = ws[i]
            if wi <= room:
                room -= wi
                best += vs[i]
    if best >= ub:
        return best
    nodes = 0
    br = bisect_right
    if not mt:
        # Integer LP bound; the break index j is carried in the
        # stack (take-child keeps pw[i]+room, skip-child only
        # advances j), so nodes need no bisect.
        stack = [(0, W, 0, br(pw, W, 0, n + 1) - 1)]
        pop = stack.pop
        app = stack.append
        while stack:
            i, room, cur, j = pop()
            nodes += 1
            if nodes > node_cap:
                return None
            if cur > best:
                best = cur
                if best >= ub:
                    return best
            if i >= n:
                continue
            if j >= n:
                cand = cur + pv[n] - pv[i]
                if cand > best:
                    best = cand
                    if best >= ub:
                        return best
                continue
            target = pw[i] + room
            bound = cur + pv[j] - pv[i] + (target - pw[j]) * vs[j] // ws[j]
            if bound <= best:
                continue
            wi = ws[i]
            js = j
            t2 = target + wi
            while js < n and pw[js + 1] <= t2:
                js += 1
            app((i + 1, room, cur, js))
            if wi <= room:
                app((i + 1, room - wi, cur + vs[i], j))
        return best
    # Martello-Toth bound with float densities.
    dens = [v / w for w, v in zip(ws, vs)]
    dens_p1 = dens[1:] + [0.0]
    dens_m1 = [0.0] + dens[:-1]
    stack = [(0, W, 0)]
    pop = stack.pop
    app = stack.append
    while stack:
        i, room, cur = pop()
        nodes += 1
        if nodes > node_cap:
            return None
        if cur > best:
            best = cur
            if best >= ub:
                return best
        if i >= n:
            continue
        target = pw[i] + room
        j = br(pw, target, i, n + 1) - 1
        bound = cur + pv[j] - pv[i]
        if j < n:
            rem = target - pw[j]
            a = rem * dens_p1[j]
            if j > i:
                b = vs[j] - (ws[j] - rem) * dens_m1[j]
                if b > a:
                    a = b
            bound += a
        if bound <= best:
            continue
        app((i + 1, room, cur))
        wi = ws[i]
        if wi <= room:
            app((i + 1, room - wi, cur + vs[i]))
    return best


_SWAR_CACHE = {}


def _swar_cap_lists(ws, vs, W, ub):
    bits = ub.bit_length() + 1
    if bits < 8:
        bits = 8
    hm1 = bits - 1
    fields = W + 1
    if fields <= 1024:
        key = (bits << 20) | fields
        cached = _SWAR_CACHE.get(key)
        if cached is None:
            ones = ((1 << (bits * fields)) - 1) // ((1 << bits) - 1)
            full = (1 << (bits * fields)) - 1
            high = ones << hm1
            cached = (ones, full, high)
            if len(_SWAR_CACHE) < 256:
                _SWAR_CACHE[key] = cached
        ones, full, high = cached
    else:
        ones = ((1 << (bits * fields)) - 1) // ((1 << bits) - 1)
        full = (1 << (bits * fields)) - 1
        high = ones << hm1
    # Precompute per-item shifts and value lanes once; the hot loop
    # then does only the packed max update.
    shifts = [w * bits for w in ws]
    lanes = [v * ones for v in vs]
    dp = 0
    for s, lane in zip(shifts, lanes):
        cand = ((dp + lane) << s) & full
        ge = ((dp | high) - cand) & high
        dp = cand ^ ((dp ^ cand) & (ge - (ge >> hm1)))
    return (dp >> (W * bits)) & ((1 << bits) - 1)


def _swar_val_lists(ws, vs, W, total_v):
    bits = (2 * W + 1).bit_length() + 1
    if bits < 8:
        bits = 8
    hm1 = bits - 1
    fields = total_v + 1
    ones = ((1 << (bits * fields)) - 1) // ((1 << bits) - 1)
    full = (1 << (bits * fields)) - 1
    high = ones << hm1
    inf = W + 1
    dp = inf * ones - inf
    field_mask = (1 << bits) - 1
    for w, v in zip(ws, vs):
        if not v:
            continue
        low = inf * (((1 << (v * bits)) - 1) // field_mask)
        cand = (((dp + w * ones) << (v * bits)) & full) | low
        ge = ((dp | high) - cand) & high
        dp ^= (dp ^ cand) & (ge - (ge >> hm1))
    x = total_v
    while x > 0:
        if ((dp >> (x * bits)) & field_mask) <= W:
            return x
        x -= 1
    return 0


def _value_grouped_lists(ws, vs, W, total_v):
    groups = {}
    for w, v in zip(ws, vs):
        if v:
            groups.setdefault(v, []).append(w)
    inf = W + 1
    dp = [inf] * (total_v + 1)
    dp[0] = 0
    size = total_v
    for v, weights in groups.items():
        weights.sort()
        prefix = [0]
        s = 0
        for w in weights:
            s += w
            if s > W:
                break
            prefix.append(s)
        count = len(prefix) - 1
        if count == 0:
            continue
        ndp = dp[:]
        for r in range(v):
            top = (size - r) // v
            if top < 0:
                continue
            stack = [(0, top, 0, top)]
            while stack:
                jlo, jhi, ilo, ihi = stack.pop()
                if jlo > jhi:
                    continue
                jmid = (jlo + jhi) // 2
                istart = jmid - count
                if istart < ilo:
                    istart = ilo
                if istart < 0:
                    istart = 0
                iend = jmid if jmid < ihi else ihi
                best = None
                besti = istart
                for i in range(istart, iend + 1):
                    cand = dp[r + i * v] + prefix[jmid - i]
                    if best is None or cand < best:
                        best = cand
                        besti = i
                ndp[r + jmid * v] = best if best <= W else inf
                stack.append((jlo, jmid - 1, ilo, besti))
                stack.append((jmid + 1, jhi, besti, ihi))
        dp = ndp
    for x in range(total_v, -1, -1):
        if dp[x] <= W:
            return x
    return 0


def _capacity_grouped_lists(ws, vs, W):
    groups = {}
    for w, v in zip(ws, vs):
        groups.setdefault(w, []).append(v)
    dp = [0] * (W + 1)
    for w, vals in groups.items():
        if w == 0:
            add = sum(vals)
            dp = [x + add for x in dp]
            continue
        vals.sort(reverse=True)
        k = W // w
        if len(vals) > k:
            vals = vals[:k]
        prefix = [0]
        s = 0
        for v in vals:
            s += v
            prefix.append(s)
        count = len(vals)
        ndp = dp[:]
        for r in range(w):
            top = (W - r) // w
            dpr = dp[r::w]
            ndpr = ndp[r::w]
            stack = [(0, top, 0, top)]
            while stack:
                jlo, jhi, ilo, ihi = stack.pop()
                if jlo > jhi:
                    continue
                jmid = (jlo + jhi) // 2
                istart = jmid - count
                if istart < ilo:
                    istart = ilo
                if istart < 0:
                    istart = 0
                iend = jmid if jmid < ihi else ihi
                best = -1
                besti = istart
                for i in range(istart, iend + 1):
                    cand = dpr[i] + prefix[jmid - i]
                    if cand > best:
                        best = cand
                        besti = i
                ndpr[jmid] = best
                stack.append((jlo, jmid - 1, ilo, besti))
                stack.append((jmid + 1, jhi, besti, ihi))
            ndp[r::w] = ndpr
        dp = ndp
    return dp[W]


def _pareto_lists(ws, vs, W, total_v, abort_above):
    shift = total_v.bit_length()
    if shift < 1:
        shift = 1
    mask = (1 << shift) - 1
    frontier = [0]
    for w, v in zip(ws, vs):
        d = (w << shift) | v
        merged = frontier + [x + d for x in frontier if (x >> shift) + w <= W]
        merged.sort()
        mvs = [x & mask for x in merged]
        frontier = [x for x, c in zip(merged, accumulate(mvs, max))
                    if (x & mask) == c]
        if len(frontier) > abort_above:
            return None
    return frontier[-1] & mask


def _tiny_solve_lists(ws, vs, W, total_v, prefiltered=False):
    if not prefiltered:
        pairs = [(w, v) for w, v in zip(ws, vs) if v > 0 and w <= W]
        if not pairs:
            return 0
        ws = [w for w, _ in pairs]
        vs = [v for _, v in pairs]
        total_v = sum(vs)
    n = len(ws)
    if n == 1:
        return vs[0]
    if n == 2:
        best = vs[0] if vs[0] > vs[1] else vs[1]
        if ws[0] + ws[1] <= W and vs[0] + vs[1] > best:
            best = vs[0] + vs[1]
        return best
    if n == 3:
        w1, w2, w3 = ws
        v1, v2, v3 = vs
        best = v1
        if v2 > best:
            best = v2
        if v3 > best:
            best = v3
        if w1 + w2 <= W and v1 + v2 > best:
            best = v1 + v2
        if w1 + w3 <= W and v1 + v3 > best:
            best = v1 + v3
        if w2 + w3 <= W and v2 + v3 > best:
            best = v2 + v3
        if w1 + w2 + w3 <= W and v1 + v2 + v3 > best:
            best = v1 + v2 + v3
        return best
    if n <= 5:
        shift = total_v.bit_length()
        if shift < 1:
            shift = 1
        mask = (1 << shift) - 1
        limit = (W << shift) | mask
        frontier = [0]
        for i in range(n):
            d = (ws[i] << shift) | vs[i]
            frontier += [y for x in frontier if (y := x + d) <= limit]
        return max(map(mask.__and__, frontier))
    if W <= 128:
        # At this size a SWAR capacity DP (<= 129 fields) beats
        # meet-in-the-middle scan costs.
        return _swar_cap_lists(ws, vs, W, total_v)
    return _mitm_tiny_lists(ws, vs, W, total_v)


def _core_solve_lists(ws, vs, Wc, core_v, ub, incumbent=0):
    if 0 in ws:
        zv = 0
        pws = []
        pvs = []
        for w, v in zip(ws, vs):
            if w == 0:
                zv += v
            elif w <= Wc:
                pws.append(w)
                pvs.append(v)
        return zv + _core_solve_lists(pws, pvs, Wc, core_v - zv,
                                       ub - zv, incumbent - zv)
    m = len(ws)
    if m == 0 or Wc <= 0:
        return 0
    if incumbent >= ub:
        return incumbent
    if m <= 12:
        if max(ws) > Wc:
            return _tiny_solve_lists(ws, vs, Wc, core_v)
        return _tiny_solve_lists(ws, vs, Wc, core_v, prefiltered=True)
    bits = ub.bit_length() + 1
    if bits < 8:
        bits = 8
    est_cap = m * ((Wc * bits) // 30 + 1) if Wc <= 400000 else None
    est_val = None
    if core_v <= 400000:
        vbits = (2 * Wc + 1).bit_length() + 1
        est_val = m * ((core_v * vbits) // 30 + 1)
    pw = list(accumulate(ws, initial=0))
    pv = list(accumulate(vs, initial=0))
    if est_cap is None and est_val is None and m <= 34:
        ans = _bnb(ws, vs, pw, pv, Wc, 25000, ub, incumbent, mt=True)
        if ans is not None:
            return ans
        return _mitm_lists(ws, vs, Wc, core_v)
    ests = [e for e in (est_cap, est_val) if e is not None]
    if ests:
        est = min(ests)
        if Wc <= 2000:
            cap = est // 200
            if cap < 300:
                cap = 300
            elif cap > 4000:
                cap = 4000
        else:
            cap = est // 350
            if cap < 150:
                cap = 150
            elif cap > 6000:
                cap = 6000
            if m > 50 and cap > 60:
                # Large high-capacity cores essentially never solve
                # by branch-and-bound (correlated regime); burn only
                # a few nodes before the SWAR fallback.
                cap = 60
    elif m <= 34:
        cap = 1500
    else:
        cap = 30000
    ans = _bnb(ws, vs, pw, pv, Wc, cap, ub, incumbent,
               mt=Wc <= 256 or (m <= 40 and core_v > 1000000)
               or (Wc >= 2000 and m <= 120 and core_v > 100000))
    if ans is not None:
        return ans
    if m <= 30 and ests and est > 400000:
        return _mitm_lists(ws, vs, Wc, core_v)
    if est_val is not None and (est_cap is None or est_val < est_cap):
        if len(set(vs)) <= 64:
            return _value_grouped_lists(ws, vs, Wc, core_v)
        return _swar_val_lists(ws, vs, Wc, core_v)
    if est_cap is not None:
        distinct_w = len(set(ws))
        if distinct_w <= 12 and distinct_w * Wc * 140 < est_cap:
            return _capacity_grouped_lists(ws, vs, Wc)
        return _swar_cap_lists(ws, vs, Wc, ub)
    if m <= 34:
        return _mitm_lists(ws, vs, Wc, core_v)
    ans = _pareto_lists(ws, vs, Wc, core_v, 250000)
    if ans is not None:
        return ans
    return _bnb(ws, vs, pw, pv, Wc, 1 << 62, ub, mt=True)


def _improve_incumbent(ws, vs, W, lb, taken, room):
    # Bounded one-for-one swap pass over the greedy solution.
    # Each untaken item may replace one taken item of smaller
    # value when the swap frees enough room; the candidate scan
    # is capped so the pass stays near-linear.
    n = len(ws)
    out_idx = sorted((i for i in range(n) if taken[i]), key=vs.__getitem__)
    out_vs = [vs[i] for i in out_idx]
    br = bisect_right
    for j in range(n):
        if taken[j]:
            continue
        wj = ws[j]
        vj = vs[j]
        if wj <= room:
            room -= wj
            lb += vj
            taken[j] = True
            continue
        need = wj - room
        k = br(out_vs, vj - 1) - 1
        tries = 0
        while k >= 0 and tries < 6:
            i = out_idx[k]
            if taken[i]:
                tries += 1
                if ws[i] >= need:
                    room += ws[i] - wj
                    lb += vj - vs[i]
                    taken[i] = False
                    taken[j] = True
                    break
            k -= 1
    return lb


def _core_route(ws, vs, W, total_v, n):
    pw = list(accumulate(ws, initial=0))
    b = bisect_right(pw, W) - 1
    wb = ws[b]
    vb = vs[b]
    rem = W - pw[b]
    pvb = sum(vs[:b])
    ub = pvb + (rem * vb) // wb
    # The swap pass pays for itself only on larger capacities,
    # where it shrinks the fixed core; on small-capacity cases
    # greedy plus fixing is already tight and the pass is pure
    # overhead.
    do_swap = n <= 400 and W >= 2000
    room = W
    lb = 0
    taken = [False] * n if do_swap else None
    for i in range(n):
        wi = ws[i]
        if wi <= room:
            room -= wi
            lb += vs[i]
            if do_swap:
                taken[i] = True
    if lb >= ub:
        return lb
    if do_swap:
        lb = _improve_incumbent(ws, vs, W, lb, taken, room)
        if lb >= ub:
            return lb
    if W <= 8192 and 100 <= n <= 2000:
        seen = set()
        for wi in ws:
            seen.add(wi)
            if len(seen) > 16:
                break
        if len(seen) <= 16:
            return _core_solve_lists(ws, vs, W, total_v, ub, lb)
    gap_num = (pvb - lb) * wb + rem * vb
    base_v = 0
    base_w = 0
    cws = []
    cvs = []
    cwa = cws.append
    cva = cvs.append
    for i in range(n):
        wi = ws[i]
        vi = vs[i]
        if wi == 0:
            # Zero-weight positive-value items are in every optimum.
            base_v += vi
            continue
        if i < b:
            if vi * wb - vb * wi > gap_num:
                base_v += vi
                base_w += wi
                continue
        elif i > b:
            if vb * wi - vi * wb > gap_num:
                continue
        cwa(wi)
        cva(vi)
    Wc = W - base_w
    greedy_core = 0
    room_c = Wc
    for wi, vi in zip(cws, cvs):
        if wi <= room_c:
            room_c -= wi
            greedy_core += vi
    # lb is a feasible full value, so lb - base_v lower-bounds the
    # core optimum and is safe as a branch-and-bound incumbent.
    incumbent = lb - base_v
    if greedy_core > incumbent:
        incumbent = greedy_core
    core_v = sum(cvs)
    return base_v + _core_solve_lists(cws, cvs, Wc, core_v,
                                      ub - base_v, incumbent)


def _reduce_lists(ws, vs, W):
    buckets = [[] for _ in range(W + 1)]
    appends = [b.append for b in buckets]
    for w, v in zip(ws, vs):
        appends[w](v)
    rws = []
    rvs = []
    rtw = 0
    rtv = 0
    for w, vals in enumerate(buckets):
        if not vals:
            continue
        if w:
            k = W // w
            if len(vals) > k:
                vals = nlargest(k, vals) if k else []
        rtw += w * len(vals)
        rtv += sum(vals)
        rws.extend([w] * len(vals))
        rvs.extend(vals)
    return rws, rvs, rtw, rtv


def _solve_usable_lists(ws, vs, W, total_w, total_v):
    n = len(ws)
    if n <= 13:
        return _tiny_solve_lists(ws, vs, W, total_v, prefiltered=True)
    if total_v <= 4000:
        vbits = (2 * W + 1).bit_length() + 1
        if vbits < 8:
            vbits = 8
        est_val = n * ((total_v * vbits) // 30 + 1)
        if est_val <= _VALUE_DIRECT_EST:
            bits_cap = total_v.bit_length() + 1
            if bits_cap < 8:
                bits_cap = 8
            est_cap = n * ((W * bits_cap) // 30 + 1) if W <= 400000 else None
            if est_cap is None or est_val < est_cap:
                if len(set(vs)) <= 64:
                    return _value_grouped_lists(ws, vs, W, total_v)
                return _swar_val_lists(ws, vs, W, total_v)
    if W <= 8192 and n >= _REDUCE_MIN_N and (n > 4000 or n > 4 * len(set(ws))):
        ws, vs, total_w, total_v = _reduce_lists(ws, vs, W)
        n = len(ws)
        if total_w <= W:
            return total_v
        if n <= 13:
            return _tiny_solve_lists(ws, vs, W, total_v, prefiltered=True)
    dens = [v / w if w else _INF for w, v in zip(ws, vs)]
    idx = sorted(range(n), key=dens.__getitem__, reverse=True)
    ws = [ws[i] for i in idx]
    vs = [vs[i] for i in idx]
    # Repair float-order inversions to exact density order.
    i = 1
    while i < n:
        wi = ws[i]
        vi = vs[i]
        j = i
        while j > 0 and vi * ws[j - 1] > vs[j - 1] * wi:
            ws[j] = ws[j - 1]
            vs[j] = vs[j - 1]
            ws[j - 1] = wi
            vs[j - 1] = vi
            j -= 1
        i += 1
    return _core_route(ws, vs, W, total_v, n)


def _dup_solve_pairs(pairs, W):
    # Duplicate-heavy path on raw (weight, value) pairs: bucket by
    # weight, keep only the top-k values per weight, then solve
    # the reduced lists.
    buckets = [[] for _ in range(W + 1)]
    appends = [b.append for b in buckets]
    total_w = 0
    total_v = 0
    for w, v in pairs:
        if v > 0 and w <= W:
            appends[w](v)
            total_w += w
            total_v += v
    if total_v == 0:
        return 0
    if total_w <= W:
        return total_v
    rws = []
    rvs = []
    rtw = 0
    rtv = 0
    for w, vals in enumerate(buckets):
        if not vals:
            continue
        if w:
            k = W // w
            if len(vals) > k:
                vals = nlargest(k, vals) if k else []
        rtw += w * len(vals)
        rtv += sum(vals)
        rws.extend([w] * len(vals))
        rvs.extend(vals)
    if rtw <= W:
        return rtv
    return _solve_usable_lists(rws, rvs, W, rtw, rtv)


def solve_case(items, W):
    ni = len(items)
    if W <= 2048 and ni > W and ni >= 500:
        return _dup_solve_pairs(items, W)
    pairs = [(w, v) for w, v in items if v > 0 and w <= W]
    if not pairs:
        return 0
    ws = [w for w, _ in pairs]
    vs = [v for _, v in pairs]
    total_w = sum(ws)
    total_v = sum(vs)
    if total_w <= W:
        return total_v
    if len(ws) <= 13:
        return _tiny_solve_lists(ws, vs, W, total_v, prefiltered=True)
    return _solve_usable_lists(ws, vs, W, total_w, total_v)


def _solve_bytes(data):
    nums = list(map(int, data.split()))
    if not nums:
        return ""
    pos = 0
    t = nums[pos]
    pos += 1
    out = []
    ap = out.append
    for _ in range(t):
        n = nums[pos]
        W = nums[pos + 1]
        pos += 2
        raw_w = nums[pos:pos + 2 * n:2]
        raw_v = nums[pos + 1:pos + 2 * n:2]
        pos += 2 * n
        if n > 13 and sum(raw_w) <= W:
            # Everything fits (weights are nonnegative).
            ap(str(sum(v for v in raw_v if v > 0)))
            continue
        if W <= 2048 and n > W and n >= 500:
            ap(str(_dup_solve_pairs(zip(raw_w, raw_v), W)))
            continue
        ws = []
        vs = []
        wa = ws.append
        va = vs.append
        total_w = 0
        total_v = 0
        for w, v in zip(raw_w, raw_v):
            if v > 0 and w <= W:
                wa(w)
                va(v)
                total_w += w
                total_v += v
        if not ws:
            ap("0")
        elif total_w <= W:
            ap(str(total_v))
        elif len(ws) <= 13:
            ap(str(_tiny_solve_lists(ws, vs, W, total_v, prefiltered=True)))
        else:
            ap(str(_solve_usable_lists(ws, vs, W, total_w, total_v)))
    return "\n".join(out) + ("\n" if out else "")


def main():
    try:
        names = [f for f in os.listdir("/input") if f.endswith(".in")]
    except OSError:
        names = []
    if names:
        name = sorted(names)[0]
        with open(os.path.join("/input", name), "rb") as fh:
            data = fh.read()
        result = _solve_bytes(data)
        os.makedirs("/output", exist_ok=True)
        with open(os.path.join("/output", name[:-3] + ".out"), "w") as fh:
            fh.write(result)
    else:
        data = sys.stdin.buffer.read()
        sys.stdout.write(_solve_bytes(data))


if __name__ == "__main__":
    main()
