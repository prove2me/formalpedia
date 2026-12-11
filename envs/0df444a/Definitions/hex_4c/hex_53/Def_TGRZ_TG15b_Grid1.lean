-- Prove2me | Definitions.hex_4c.hex_53.Def_TGRZ_TG15b_Grid1
-- name    : TGRZ_TG15b_Grid1
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T09:26:39.829726+00:00
-- url     : https://prove2.me/theorems/4c53a522-82f9-5b32-9f6d-2c521e1207c7
-- title:
--   SmallLiouville grid 78-83
-- statement:
--   Kernel-certified walk/chkStep grid certificates w_78..w_83, u_78..u_83.

import Definitions.hex_02.hex_4a.Def_TGRZ_TG15b_SmallLi2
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

theorem w_78 : walk 11226244 74074 5896615747444 5893426503484 1000 = some (5903186204361, 5900265656405) := by decide +kernel

theorem u_78 : chkStep 11226244 (10 ^ 6) 1 75075 = true := by decide +kernel

theorem w_79 : walk 11239476 75074 5903186204361 5900265656405 1000 = some (5909962036890, 5906721992846) := by decide +kernel

theorem u_79 : chkStep 11239476 (10 ^ 6) 1 76075 = true := by decide +kernel

theorem w_80 : walk 11252535 76074 5909962036890 5906721992846 1000 = some (5916779829389, 5912963563115) := by decide +kernel

theorem u_80 : chkStep 11252535 (10 ^ 6) 1 77075 = true := by decide +kernel

theorem w_81 : walk 11265426 77074 5916779829389 5912963563115 1000 = some (5923084697016, 5919549707470) := by decide +kernel

theorem u_81 : chkStep 11265426 (10 ^ 6) 1 78075 = true := by decide +kernel

theorem w_82 : walk 11278153 78074 5923084697016 5919549707470 1000 = some (5929677576686, 5925683774319) := by decide +kernel

theorem u_82 : chkStep 11278153 (10 ^ 6) 1 79075 = true := by decide +kernel

theorem w_83 : walk 11290720 79074 5929677576686 5925683774319 1000 = some (5935521257715, 5932407098070) := by decide +kernel

theorem u_83 : chkStep 11290720 (10 ^ 6) 1 80075 = true := by decide +kernel


