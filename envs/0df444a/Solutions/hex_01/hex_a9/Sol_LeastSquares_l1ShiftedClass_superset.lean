-- Prove2me | solution 1 for LeastSquares.l1ShiftedClass_superset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:52.353404+00:00
-- url     : https://prove2.me/submissions/9ceb16e0-016f-46ec-adfb-cb53dfa5ddca

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Theorems.hex_89.hex_03.Thm_LeastSquares_l1ShiftedClass_param_bound

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) :
    l1ShiftedClass d R θ_star ⊆
    {h | ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
         h = fun x => @inner ℝ _ _ Δ x} := by
  intro h hh
  exact l1ShiftedClass_param_bound hθ_star hh
end LeastSquares
