-- Prove2me | Definitions.hex_ea.hex_98.Def_V2G100
-- name    : V2G100
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T15:08:37.014382+00:00
-- url     : https://prove2.me/theorems/ea989ccb-875d-5b5d-8a1d-ea40f2c9051b
-- title:
--   V2G100
-- statement:
--   [H] Lambda grid chunk V2G100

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

theorem w_100 : walk 11483240 96074 6025273064415 6024821764304 1000 = some (6030377601779, 6030072019208) := by decide +kernel

theorem u_100 : chkStep 11483240 (10 ^ 6) 1 97075 = true := by decide +kernel


