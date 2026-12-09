import json
import os
import sys
from bisect import bisect_right
from fractions import Fraction
from operator import itemgetter

_FIRST = itemgetter(0)
_SECOND = itemgetter(1)

_PARAMS = {}


def _params(lanes, width):
    key = (lanes, width)
    got = _PARAMS.get(key)
    if got is None:
        full = (1 << (lanes * width)) - 1
        rep = full // ((1 << width) - 1)
        guard = rep << (width - 1)
        got = (full, rep, guard)
        _PARAMS[key] = got
    return got


def _dp_capacity(pairs, cap, total_value):
    width = total_value.bit_length() + 1
    if width < 8:
        width = 8
    lanes = cap + 1
    full, rep, guard = _params(lanes, width)
    shift_down = width - 1
    dp = 0
    keep_cache = {}
    for w, v in pairs:
        if w > cap:
            continue
        cached = keep_cache.get(w)
        if cached is None:
            shift = w * width
            cached = (shift, full ^ ((1 << shift) - 1))
            keep_cache[w] = cached
        shift, keep = cached
        cand = ((dp << shift) + v * rep) & keep
        diff = (cand | guard) - dp
        top = diff & guard
        mask = top - (top >> shift_down)
        dp += (diff ^ guard) & mask
    return (dp >> (cap * width)) & ((1 << width) - 1)


def _dp_value(pairs, cap, total_value, max_w):
    inf = cap + 1
    width = ((inf + max_w).bit_length() + 8) // 8 * 8
    if width < 16:
        width = 16
    lanes = total_value + 1
    full, rep, guard = _params(lanes, width)
    shift_down = width - 1
    inf_rep = inf * rep
    dp = inf_rep - inf
    mask_cache = {}
    for w, v in pairs:
        cached = mask_cache.get(v)
        if cached is None:
            low = (1 << (v * width)) - 1
            cached = (full ^ low, inf_rep & low)
            mask_cache[v] = cached
        keep, inf_low = cached
        cand = (((dp << (v * width)) + w * rep) & keep) | inf_low
        diff = (dp | guard) - cand
        top = diff & guard
        mask = top - (top >> shift_down)
        dp -= (diff ^ guard) & mask
    lane_bytes = width // 8
    raw = dp.to_bytes(lanes * lane_bytes, "little")
    for value in range(total_value, -1, -1):
        start = value * lane_bytes
        if int.from_bytes(raw[start:start + lane_bytes], "little") <= cap:
            return value
    return 0


def _prune_frontier(subsets):
    subsets.sort()
    kept = []
    best = 1
    for w, neg_v in subsets:
        if neg_v < best:
            kept.append((w, neg_v))
            best = neg_v
    return kept


def _enumerate_frontier(items, cap):
    subsets = [(0, 0)]
    for w, v in items:
        subsets += [(pw + w, pv - v) for pw, pv in subsets if pw + w <= cap]
        if len(subsets) > 1024:
            subsets = _prune_frontier(subsets)
    return _prune_frontier(subsets)


def _meet_in_middle(pairs, cap):
    half = len(pairs) // 2
    right = _enumerate_frontier(pairs[half:], cap)
    r_weights = [p[0] for p in right]
    r_values = [-p[1] for p in right]
    left = _enumerate_frontier(pairs[:half], cap)
    answer = 0
    for w, neg_v in left:
        idx = bisect_right(r_weights, cap - w) - 1
        cand = r_values[idx] - neg_v
        if cand > answer:
            answer = cand
    return answer


class _BudgetExceeded(Exception):
    pass


def _density_sorted(pairs):
    items = sorted(pairs, key=lambda p: p[1] / p[0], reverse=True)
    for i in range(len(items) - 1):
        if items[i][1] * items[i + 1][0] < items[i + 1][1] * items[i][0]:
            return sorted(pairs, key=lambda p: Fraction(p[1], p[0]), reverse=True)
    return items


def _branch_and_bound(pairs, cap, node_limit=60000):
    items = _density_sorted(pairs)
    n = len(items)
    ws = [p[0] for p in items]
    vs = [p[1] for p in items]
    pref_w = [0] * (n + 1)
    pref_v = [0] * (n + 1)
    for i in range(n):
        pref_w[i + 1] = pref_w[i] + ws[i]
        pref_v[i + 1] = pref_v[i] + vs[i]
    best = 0
    used = 0
    for i in range(n):
        if used + ws[i] <= cap:
            used += ws[i]
            best += vs[i]
    nodes = 0
    stack = [(0, 0, 0)]
    while stack:
        i, used_w, cur_v = stack.pop()
        nodes += 1
        if nodes > node_limit:
            raise _BudgetExceeded()
        if cur_v > best:
            best = cur_v
        if i >= n:
            continue
        room = cap - used_w
        m = bisect_right(pref_w, pref_w[i] + room, i, n + 1) - 1
        bound_v = cur_v + (pref_v[m] - pref_v[i])
        if m < n:
            room_left = room - (pref_w[m] - pref_w[i])
            if bound_v * ws[m] + room_left * vs[m] <= best * ws[m]:
                continue
        elif bound_v <= best:
            continue
        stack.append((i + 1, used_w, cur_v))
        if used_w + ws[i] <= cap:
            stack.append((i + 1, used_w + ws[i], cur_v + vs[i]))
    return best


def _core_solve(pairs, cap):
    items = _density_sorted(pairs)
    n = len(items)
    pref_w = [0] * (n + 1)
    pref_v = [0] * (n + 1)
    for i in range(n):
        pref_w[i + 1] = pref_w[i] + items[i][0]
        pref_v[i + 1] = pref_v[i] + items[i][1]
    brk = 0
    while brk < n and pref_w[brk + 1] <= cap:
        brk += 1
    if brk >= n:
        return pref_v[n]
    bw, bv = items[brk]
    upper_num = pref_v[brk] * bw + (cap - pref_w[brk]) * bv
    lower = 0
    used = 0
    for w, v in items:
        if used + w <= cap:
            used += w
            lower += v
    if upper_num < (lower + 1) * bw:
        return lower
    lower_num = lower * bw
    fixed_w = 0
    fixed_v = 0
    core = []
    for i in range(n):
        w, v = items[i]
        if i == brk:
            core.append((w, v))
            continue
        penalty_num = v * bw - bv * w
        if penalty_num < 0:
            penalty_num = -penalty_num
        if upper_num - penalty_num <= lower_num:
            if i < brk:
                fixed_w += w
                fixed_v += v
        else:
            core.append((w, v))
    room = cap - fixed_w
    if not core:
        return lower if lower > fixed_v else fixed_v
    core_n = len(core)
    core_value = 0
    core_weight = 0
    core_max_w = 0
    for w, v in core:
        core_weight += w
        core_value += v
        if w > core_max_w:
            core_max_w = w
    if core_weight <= room:
        core_answer = core_value
    elif core_n <= 32:
        core_answer = _meet_in_middle(core, room)
    elif core_n * (core_value + 1) <= 2000000 and core_value <= 4000000 and (
        core_n * (core_value + 1) <= core_n * min(room, core_weight)
    ):
        core_answer = _dp_value(core, room, core_value, core_max_w)
    elif core_n * min(room, core_weight) <= 600000:
        core_answer = _dp_capacity(core, min(room, core_weight), core_value)
    elif core_n <= 120:
        try:
            core_answer = _branch_and_bound(core, room)
        except _BudgetExceeded:
            return None
    else:
        return None
    total = fixed_v + core_answer
    return total if total > lower else lower


def _aggregate(pairs, cap):
    kept = []
    if cap <= 4096:
        buckets = [[] for _ in range(cap + 1)]
        for w, v in pairs:
            buckets[w].append(v)
        for w in range(1, cap + 1):
            values = buckets[w]
            if not values:
                continue
            limit = cap // w
            if len(values) > limit:
                values.sort(reverse=True)
                del values[limit:]
            kept += [(w, v) for v in values]
    else:
        groups = {}
        for w, v in pairs:
            bucket = groups.get(w)
            if bucket is None:
                groups[w] = [v]
            else:
                bucket.append(v)
        for w, values in groups.items():
            limit = cap // w
            if len(values) > limit:
                values.sort(reverse=True)
                values = values[:limit]
            for v in values:
                kept.append((w, v))
    counts = {}
    for pair in kept:
        counts[pair] = counts.get(pair, 0) + 1
    if len(counts) == len(kept):
        return kept
    merged = []
    for (w, v), count in counts.items():
        max_count = cap // w
        if count > max_count:
            count = max_count
        step = 1
        while count:
            take = step if step < count else count
            merged.append((w * take, v * take))
            count -= take
            step <<= 1
    return merged


def _solve_case(weights, values, cap):
    if not weights or cap == 0:
        return 0
    if sum(weights) <= cap:
        return sum(values)
    pairs = [(w, v) for w, v in zip(weights, values) if v and w <= cap]
    if not pairs:
        return 0
    n = len(pairs)
    if n < 64:
        total_w = 0
        total_v = 0
        max_w = 0
        for w, v in pairs:
            total_w += w
            total_v += v
            if w > max_w:
                max_w = w
        if total_w <= cap:
            return total_v
        if n == 1:
            return pairs[0][1]
    else:
        total_w = sum(map(_FIRST, pairs))
        if total_w <= cap:
            return sum(map(_SECOND, pairs))
        if n > 250:
            pairs = _aggregate(pairs, cap)
            n = len(pairs)
            total_w = sum(map(_FIRST, pairs))
            if total_w <= cap:
                return sum(map(_SECOND, pairs))
            if n == 1:
                return pairs[0][1]
        total_v = sum(map(_SECOND, pairs))
        max_w = max(map(_FIRST, pairs))
    eff_cap = cap if cap < total_w else total_w
    cap_cost = n * (eff_cap + 1)
    val_cost = n * (total_v + 1)
    if n <= 34:
        if eff_cap <= 3000 and cap_cost <= 200000:
            return _dp_capacity(pairs, eff_cap, total_v)
        if total_v <= 3000 and val_cost <= 200000:
            return _dp_value(pairs, cap, total_v, max_w)
        return _meet_in_middle(pairs, cap)
    if cap_cost > 30000 and val_cost > 30000 and n <= 3000:
        core_answer = _core_solve(pairs, cap)
        if core_answer is not None:
            return core_answer
    cap_width = total_v.bit_length() + 1
    if cap_width < 8:
        cap_width = 8
    val_width = ((cap + 1 + max_w).bit_length() + 8) // 8 * 8
    if val_width < 16:
        val_width = 16
    if total_v <= 4000000 and val_cost <= 4000000 and val_cost * val_width < cap_cost * cap_width:
        return _dp_value(pairs, cap, total_v, max_w)
    if eff_cap <= 4000000:
        return _dp_capacity(pairs, eff_cap, total_v)
    if total_v <= 4000000 and val_cost <= 4000000:
        return _dp_value(pairs, cap, total_v, max_w)
    try:
        return _branch_and_bound(pairs, cap, node_limit=200000)
    except _BudgetExceeded:
        return _dp_capacity(pairs, eff_cap, total_v)


def _parse_ints(data):
    if not data:
        return []
    try:
        raw = data.replace(b"\n", b",").replace(b" ", b",")
        if raw[-1:] == b",":
            return json.loads(b"[" + raw + b"0]")
        return json.loads(b"[" + raw + b",0]")
    except Exception:
        return list(map(int, data.split()))


def solve_bytes(data):
    nums = _parse_ints(data)
    if not nums:
        return b""
    total_cases = nums[0]
    idx = 1
    size = len(nums)
    out = []
    for _ in range(total_cases):
        if idx >= size:
            out.append("0")
            continue
        count = nums[idx]
        cap = nums[idx + 1] if idx + 1 < size else 0
        idx += 2
        end = idx + 2 * count
        weights = nums[idx:end:2]
        values = nums[idx + 1:end:2]
        idx = end
        out.append(str(_solve_case(weights, values, cap)))
    return ("\n".join(out) + "\n").encode()


def main():
    argv = sys.argv
    if len(argv) >= 3:
        with open(argv[1], "rb") as handle:
            data = handle.read()
        result = solve_bytes(data)
        with open(argv[2], "wb") as handle:
            handle.write(result)
        return
    if os.path.isdir("/input"):
        names = [name for name in os.listdir("/input") if name.endswith(".in")]
        if names:
            os.makedirs("/output", exist_ok=True)
            for name in names:
                with open(os.path.join("/input", name), "rb") as handle:
                    data = handle.read()
                result = solve_bytes(data)
                with open(os.path.join("/output", name[:-3] + ".out"), "wb") as handle:
                    handle.write(result)
            return
    data = sys.stdin.buffer.read()
    sys.stdout.buffer.write(solve_bytes(data))


if __name__ == "__main__":
    main()
