-- Prove2me | Definitions.hex_8c.hex_45.Def_P06MomentThresholdResult
-- name    : P06MomentThresholdResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:24:26.505734+00:00
-- url     : https://prove2.me/theorems/8c45e8e6-61fb-57fa-95bf-019c4f5aec51
-- title:
--   Chebyshev threshold sets for a continuous-moment model
-- statement:
--   The set consists of points x in [-1,1] where the absolute value of U_m(x) - k² U_(m-2)(x) exceeds 2k. Here U denotes the Chebyshev polynomial of the second kind and k is the complementary budget.
-- source:
--   P06-11 continuous moment model, 2026-12-12 21:08 UTC, GitLab event P06-11:20261212T210818Z:01.

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

namespace MomentThreshold

/-- The strict threshold set in the normalized interval. The parameter `k`
is the complementary budget; larger budgets correspond to smaller `k`. -/
def active (m : ℤ) (k : ℝ) : Set ℝ :=
  {x | |x| ≤ 1 ∧
    2*k < |(Polynomial.Chebyshev.U ℝ m).eval x -
      k^2 * (Polynomial.Chebyshev.U ℝ (m-2)).eval x|}

end MomentThreshold


