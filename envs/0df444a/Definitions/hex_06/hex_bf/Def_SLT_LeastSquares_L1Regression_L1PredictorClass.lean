-- Prove2me | Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
-- name    : SLT_LeastSquares_L1Regression_L1PredictorClass
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:38:36.432155+00:00
-- url     : https://prove2.me/theorems/06bfe263-674c-5ff2-877f-41345f264d22
-- title:
--   L1 Predictor Class
-- statement:
--   Definitions and structural lemmas for L1 Predictor Class, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
def l1PredictorClass (d : ℕ) (R : ℝ) : Set ((EuclideanSpace ℝ (Fin d)) → ℝ) :=
  {f | ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧ f = fun x => @inner ℝ _ _ θ x}
end LeastSquares


