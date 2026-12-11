-- Prove2me | Definitions.hex_a2.hex_1f.Def_V2G97
-- name    : V2G97
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T15:08:34.598859+00:00
-- url     : https://prove2.me/theorems/a21ffbbb-80a4-5e6e-ac3d-4c8e724987a6
-- title:
--   V2G97
-- statement:
--   [H] Lambda grid chunk V2G97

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


