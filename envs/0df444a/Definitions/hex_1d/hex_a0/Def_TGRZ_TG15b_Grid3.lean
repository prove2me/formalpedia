-- Prove2me | Definitions.hex_1d.hex_a0.Def_TGRZ_TG15b_Grid3
-- name    : TGRZ_TG15b_Grid3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T09:34:40.46908+00:00
-- url     : https://prove2.me/theorems/1da0d8f6-4a27-5552-b50c-0dfc2280535d
-- title:
--   SmallLiouville grid 90-96
-- statement:
--   Kernel-certified grid certificates w_90..w_96, u_90..u_96.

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

theorem w_90 : walk 11374526 86074 5971746416184 5968437685630 1000 = some (5977255519983, 5974479455076) := by decide +kernel

theorem u_90 : chkStep 11374526 (10 ^ 6) 1 87075 = true := by decide +kernel

theorem w_91 : walk 11385945 87074 5977255519983 5974479455076 1000 = some (5982827797396, 5980326150329) := by decide +kernel

theorem u_91 : chkStep 11385945 (10 ^ 6) 1 88075 = true := by decide +kernel

theorem w_92 : walk 11397235 88074 5982827797396 5980326150329 1000 = some (5988314702858, 5986129295383) := by decide +kernel

theorem u_92 : chkStep 11397235 (10 ^ 6) 1 89075 = true := by decide +kernel

theorem w_93 : walk 11408399 89074 5988314702858 5986129295383 1000 = some (5993941043243, 5991666961955) := by decide +kernel

theorem u_93 : chkStep 11408399 (10 ^ 6) 1 90075 = true := by decide +kernel

theorem w_94 : walk 11419440 90074 5993941043243 5991666961955 1000 = some (5999527634157, 5997121117787) := by decide +kernel

theorem u_94 : chkStep 11419440 (10 ^ 6) 1 91075 = true := by decide +kernel

theorem w_95 : walk 11430360 91074 5999527634157 5997121117787 1000 = some (6004638452077, 6002930478434) := by decide +kernel

theorem u_95 : chkStep 11430360 (10 ^ 6) 1 92075 = true := by decide +kernel

theorem w_96 : walk 11441162 92074 6004638452077 6002930478434 1000 = some (6009877385589, 6008493760183) := by decide +kernel

theorem u_96 : chkStep 11441162 (10 ^ 6) 1 93075 = true := by decide +kernel


