# 0/1 Knapsack Blitz — Fastest Solver Wins

[![make.fun bounty](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)
[![rank](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313/ifulchina-ops/knapsack-blitz-v6/rank.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)
[![reward](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313/ifulchina-ops/knapsack-blitz-v6/reward.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)

Exact 0/1 knapsack solver in pure Python 3.13 (standard library only),
built for the make.fun bounty
[u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313).

## How it works

`main.py` reads the batch in `/input/<id>.in` and writes answers to
`/output/<id>.out`. Every case is solved exactly, with the per-case
overhead cut down where a batch of many small cases spends its time:

- If everything fits, the answer is the value sum; unusable items
  (value 0 or heavier than capacity) are dropped first.
- Tiny cases (n ≤ 13) are solved inline: analytic answers for
  n ≤ 3, packed-integer subset expansion for n ≤ 5, a SWAR
  packed-field capacity DP for small capacities, and packed
  meet-in-the-middle otherwise — no sort or tuple rebuilds.
- Duplicate-heavy cases are reduced per weight (bounded top-k
  values) before any DP runs, so grouped and tiny-capacity cases
  collapse to a few hundred items.
- Everything else uses LP core reduction: items are density-sorted
  (a float sort repaired to exact density order), the fractional
  knapsack bound and a greedy incumbent give a gap, a bounded
  one-for-one swap pass strengthens the incumbent, and reduced-cost
  fixing pins every item whose reduced cost beats the gap. Only the
  small unfixed core around the break item is solved exactly, by
  branch-and-bound (integer LP bound with a carried break index, or
  the Martello–Toth bound where it pays), falling back to a SWAR
  capacity/value DP, a grouped monotone-queue DP, a Pareto
  frontier, or packed meet-in-the-middle, whichever the limb-cost
  estimates favour.

Verified against brute-force and DP oracles on thousands of random
cases across all regimes (small, practice-shaped, strongly
correlated, tiny-capacity, meet-in-the-middle, value-DP, grouped
duplicates, all-fit) and against the kit's public examples.

## License

MIT — see [LICENSE](LICENSE).
