-- Prove2me | Definitions.hex_f9.hex_a9.Def_V2I5b_Grid2
-- name    : V2I5b_Grid2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T14:51:42.909404+00:00
-- url     : https://prove2.me/theorems/f9a9c7c3-891c-5800-9e40-45c8debe0911
-- title:
--   V2I5b_Grid2
-- statement:
--   [H] v2 chain, c0 = 31.521: V2I5b_Grid2

import Definitions.hex_ca.hex_c7.Def_V2I3_SmallLi2
import Mathlib

/-!
# `|∑_{n ≤ k} λ(n)/n| log(k + 1) ≤ 0.99` for `1 ≤ k ≤ 10⁵`, checked by the kernel

`λ(n) = (−1)^{Ω(n)}`, with `Ω(n)` computed by trial division (`omTD`, proved correct). The kernel walks
`n = 1, …, 10⁵` keeping `P(k) = ∑_{n ≤ k, λ(n) = 1} ⌊10¹²/n⌋` and `Q(k)` (the same for `λ(n) = −1`),
so that `|10¹² ∑_{n ≤ k} λ(n)/n − (P(k) − Q(k))| ≤ k`, and checks
`100 (|P(k) − Q(k)| + k) u ≤ 99·10¹⁸` at every `k`, where `log(k + 1) < u/10⁶` on the chunk (`chkStep`).
The state `(P, Q)` is certified at the 105 chunk boundaries.
-/

open Finset ArithmeticFunction

namespace TernaryGoldbach.Prelim.SmallLiou

open TernaryGoldbach.Prelim (lam)
open TernaryGoldbach.Prelim.Small (chkStep log_lt_of_chk)

/-! ### `Ω` by trial division -/

/-- `Ω(m)` by trial division from `d` (`d = 2` or odd), or `none` when out of fuel. -/

theorem w_84 : walk 11303131 80074 5935521257715 5932407098070 1000 = some (5941640684728, 5938698704270) := by decide +kernel

theorem u_84 : chkStep 11303131 (10 ^ 6) 1 81075 = true := by decide +kernel

theorem w_85 : walk 11315390 81074 5941640684728 5938698704270 1000 = some (5947659991327, 5944938283513) := by decide +kernel

theorem u_85 : chkStep 11315390 (10 ^ 6) 1 82075 = true := by decide +kernel

theorem w_86 : walk 11327500 82074 5947659991327 5944938283513 1000 = some (5953581754962, 5951126943574) := by decide +kernel

theorem u_86 : chkStep 11327500 (10 ^ 6) 1 83075 = true := by decide +kernel

theorem w_87 : walk 11339466 83074 5953581754962 5951126943574 1000 = some (5959815687487, 5956858525534) := by decide +kernel

theorem u_87 : chkStep 11339466 (10 ^ 6) 1 84075 = true := by decide +kernel

theorem w_88 : walk 11351289 84074 5959815687487 5956858525534 1000 = some (5965869140879, 5962629104324) := by decide +kernel

theorem u_88 : chkStep 11351289 (10 ^ 6) 1 85075 = true := by decide +kernel

theorem w_89 : walk 11362975 85074 5965869140879 5962629104324 1000 = some (5971746416184, 5968437685630) := by decide +kernel

theorem u_89 : chkStep 11362975 (10 ^ 6) 1 86075 = true := by decide +kernel


