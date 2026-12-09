# 0/1 Knapsack Blitz — Fast Exact Solver

[![make.fun · u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313?utm_source=github&utm_medium=readme&utm_campaign=u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)
[![rank](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313/ifulchina-ops/knapsack-blitz-v6/rank.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)
[![reward](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313/ifulchina-ops/knapsack-blitz-v6/reward.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313?utm_source=github&utm_medium=readme&utm_campaign=u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)

Entry for the make.fun bounty: https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313

## Solver

`main.py` solves each 0/1 knapsack case exactly, picking a method per case
from cost estimates:

- All-fit shortcut when every usable item fits.
- SWAR-packed dynamic programming over capacity and over value: DP lanes are
  packed into Python big integers with guard bits, so each item costs a few
  big-int shift/add/max-min operations. Identical items are aggregated with
  binary splitting, and per-weight counts are capped at what the capacity can
  ever take.
- Meet-in-the-middle with Pareto-pruned subset frontiers for moderate item
  counts with huge capacities.
- Lagrangian reduced-cost core reduction (density order verified by exact
  cross-multiplication, integer penalty math) feeding the core to MITM, DP,
  or an iterative branch-and-bound with an exact fractional bound.

Input is read from `/input/<id>.in` and answers are written to
`/output/<id>.out`, one maximum total value per case.

## License

MIT — see `LICENSE`.
