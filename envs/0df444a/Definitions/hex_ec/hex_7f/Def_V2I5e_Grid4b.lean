-- Prove2me | Definitions.hex_ec.hex_7f.Def_V2I5e_Grid4b
-- name    : V2I5e_Grid4b
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T15:03:33.661265+00:00
-- url     : https://prove2.me/theorems/ec7f8ba7-d169-5463-bbc4-a6fd3a954275
-- title:
--   V2I5e_Grid4b
-- statement:
--   [H] v2 chain, c0 = 31.521: V2I5e_Grid4b

import Definitions.hex_ca.hex_c7.Def_V2I3_SmallLi2
import Mathlib

/-!
# `|∑_{n ≤ k} λ(n)/n| log(k + 1) ≤ 0.99` for `1 ≤ k ≤ 10⁵ (part 2)`, checked by the kernel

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

theorem w_101 : walk 11493489 97074 6030377601779 6030072019208 1000 = some (6035748635692, 6034949653808) := by decide +kernel

theorem u_101 : chkStep 11493489 (10 ^ 6) 1 98075 = true := by decide +kernel

theorem w_102 : walk 11503633 98074 6035748635692 6034949653808 1000 = some (6040992946174, 6039850041265) := by decide +kernel

theorem u_102 : chkStep 11503633 (10 ^ 6) 1 99075 = true := by decide +kernel

theorem w_103 : walk 11512936 99074 6040992946174 6039850041265 926 = some (6045774596579, 6044371484002) := by decide +kernel

theorem u_103 : chkStep 11512936 (10 ^ 6) 1 100001 = true := by decide +kernel


