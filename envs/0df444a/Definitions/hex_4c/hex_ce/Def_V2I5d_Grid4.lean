-- Prove2me | Definitions.hex_4c.hex_ce.Def_V2I5d_Grid4
-- name    : V2I5d_Grid4
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T15:07:21.776226+00:00
-- url     : https://prove2.me/theorems/4cce55f5-1b7d-5705-a14d-4ef0df3ed318
-- title:
--   V2I5d_Grid4
-- statement:
--   [H] v2 chain, c0=31.521: Grid4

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

theorem w_97 : walk 11451849 93074 6009877385589 6008493760183 1000 = some (6015060107078, 6013997812007) := by decide +kernel

theorem u_97 : chkStep 11451849 (10 ^ 6) 1 94075 = true := by decide +kernel

theorem w_98 : walk 11462422 94074 6015060107078 6013997812007 1000 = some (6020219702028, 6019411989793) := by decide +kernel

theorem u_98 : chkStep 11462422 (10 ^ 6) 1 95075 = true := by decide +kernel

theorem w_99 : walk 11472885 95074 6020219702028 6019411989793 1000 = some (6025273064415, 6024821764304) := by decide +kernel

theorem u_99 : chkStep 11472885 (10 ^ 6) 1 96075 = true := by decide +kernel

theorem w_100 : walk 11483240 96074 6025273064415 6024821764304 1000 = some (6030377601779, 6030072019208) := by decide +kernel

theorem u_100 : chkStep 11483240 (10 ^ 6) 1 97075 = true := by decide +kernel

theorem w_101 : walk 11493489 97074 6030377601779 6030072019208 1000 = some (6035748635692, 6034949653808) := by decide +kernel

theorem u_101 : chkStep 11493489 (10 ^ 6) 1 98075 = true := by decide +kernel

theorem w_102 : walk 11503633 98074 6035748635692 6034949653808 1000 = some (6040992946174, 6039850041265) := by decide +kernel

theorem u_102 : chkStep 11503633 (10 ^ 6) 1 99075 = true := by decide +kernel

theorem w_103 : walk 11512936 99074 6040992946174 6039850041265 926 = some (6045774596579, 6044371484002) := by decide +kernel

theorem u_103 : chkStep 11512936 (10 ^ 6) 1 100001 = true := by decide +kernel


