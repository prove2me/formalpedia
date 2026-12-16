-- Prove2me | Definitions.hex_77.hex_dc.Def_Chemotaxis_Paper1_Theorem12TentWeightFiniteness
-- name    : Chemotaxis_Paper1_Theorem12TentWeightFiniteness
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:56.898835+00:00
-- url     : https://prove2.me/theorems/77dc82d1-65f7-5d2e-b1e4-0c0d8266ccb4
-- title:
--   Logistic truncation of an exponential weight
-- statement:
--   For real $\eta,R,z$, the truncated exponential weight is
--   $$
--   w_R(z)=\frac{e^{2\eta z}}{1+e^{2\eta(z-R)}}.
--   $$
--   The auxiliary facts give $0<w_R(z)\le e^{2\eta R}$ and the derivative identity $w_R'(z)=2\eta w_R(z)/(1+e^{2\eta(z-R)})$ for every real $\eta,R,z$.
--
--   The weight supplies a bounded positive truncation of the whole-line exponential energy density with an explicit spatial derivative.
-- source:
--   Chemotaxis/Paper1/Theorem12TentWeightFiniteness.lean, lines 17-108, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The elementary logistic exhaustion of `exp (2 * eta * z)`. -/
def capWeight (eta R z : ℝ) : ℝ :=
  Real.exp (2 * eta * z) / (1 + Real.exp (2 * eta * (z - R)))
theorem capWeight_pos (eta R z : ℝ) :
    0 < capWeight eta R z := by
  unfold capWeight
  positivity
theorem capWeight_le_plateau (eta R z : ℝ) :
    capWeight eta R z ≤ Real.exp (2 * eta * R) := by
  unfold capWeight
  rw [div_le_iff₀ (by positivity : 0 < 1 + Real.exp (2 * eta * (z - R)))]
  rw [show Real.exp (2 * eta * z) =
      Real.exp (2 * eta * R) * Real.exp (2 * eta * (z - R)) by
    rw [← Real.exp_add]
    congr 1
    ring]
  nlinarith [Real.exp_pos (2 * eta * R),
    Real.exp_pos (2 * eta * (z - R))]
theorem capWeight_hasDerivAt (eta R z : ℝ) :
    HasDerivAt (capWeight eta R)
      (2 * eta * capWeight eta R z /
        (1 + Real.exp (2 * eta * (z - R)))) z := by
  have hnum : HasDerivAt (fun y : ℝ => Real.exp (2 * eta * y))
      (2 * eta * Real.exp (2 * eta * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 * eta)).exp
  have hinner : HasDerivAt (fun y : ℝ => 2 * eta * (y - R))
      (2 * eta) z := by
    refine (((hasDerivAt_id z).sub_const R).const_mul (2 * eta)).congr_deriv ?_
    ring
  have hden : HasDerivAt
      (fun y : ℝ => 1 + Real.exp (2 * eta * (y - R)))
      (2 * eta * Real.exp (2 * eta * (z - R))) z := by
    refine (hinner.exp.const_add 1).congr_deriv ?_
    ring
  have hquot := hnum.div hden (by positivity :
    1 + Real.exp (2 * eta * (z - R)) ≠ 0)
  refine hquot.congr_deriv ?_
  unfold capWeight
  field_simp
  ring
end Chemotaxis.Paper1
end
end


