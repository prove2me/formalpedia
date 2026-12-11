-- Prove2me | Definitions.hex_2d.hex_d4.Def_V2G99
-- name    : V2G99
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T15:11:33.730019+00:00
-- url     : https://prove2.me/theorems/2dd49456-d5c5-5b6a-a374-05c04b71350e
-- title:
--   V2G99
-- statement:
--   [H] Lambda grid chunk V2G99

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

theorem w_99 : walk 11472885 95074 6020219702028 6019411989793 1000 = some (6025273064415, 6024821764304) := by decide +kernel

theorem u_99 : chkStep 11472885 (10 ^ 6) 1 96075 = true := by decide +kernel


