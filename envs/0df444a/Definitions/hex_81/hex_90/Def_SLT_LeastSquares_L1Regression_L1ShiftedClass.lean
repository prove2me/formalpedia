-- Prove2me | Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
-- name    : SLT_LeastSquares_L1Regression_L1ShiftedClass
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:41:03.00086+00:00
-- url     : https://prove2.me/theorems/81900d5c-188d-5273-a0d0-4f0c97b6593e
-- title:
--   L1 Shifted Class
-- statement:
--   Definitions and structural lemmas for L1 Shifted Class, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
def l1ShiftedClass (d : ℕ) (R : ℝ) (θ_star : EuclideanSpace ℝ (Fin d)) :
    Set ((EuclideanSpace ℝ (Fin d)) → ℝ) :=
  {h | ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
       h = fun x => @inner ℝ _ _ (θ - θ_star) x}
end LeastSquares


