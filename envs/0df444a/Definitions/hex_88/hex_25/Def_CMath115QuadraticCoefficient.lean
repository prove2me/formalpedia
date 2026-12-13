-- Prove2me | Definitions.hex_88.hex_25.Def_CMath115QuadraticCoefficient
-- name    : CMath115QuadraticCoefficient
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T05:17:16.711378+00:00
-- url     : https://prove2.me/theorems/8825fd70-4296-566c-a8ce-5b5c47678c58
-- title:
--   Contingency CMath115QuadraticCoefficient
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Mathlib.Tactic

/-! The elementary sharp coefficient used by the transport refinement. -/

namespace Math115

lemma pair_product_le_quarter_square (a M : ℝ) :
    a * (M - a) ≤ M ^ 2 / 4 := by
  nlinarith [sq_nonneg (M - 2 * a)]

lemma pair_product_eq_quarter_square_iff (a M : ℝ) :
    a * (M - a) = M ^ 2 / 4 ↔ a = M / 2 := by
  constructor
  · intro h
    nlinarith [sq_nonneg (M - 2 * a)]
  · rintro rfl
    ring

end Math115


