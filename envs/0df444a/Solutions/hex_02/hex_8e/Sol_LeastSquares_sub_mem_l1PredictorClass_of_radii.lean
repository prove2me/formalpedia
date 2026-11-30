-- Prove2me | solution 1 for LeastSquares.sub_mem_l1PredictorClass_of_radii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:13.60947+00:00
-- url     : https://prove2.me/submissions/f24c9212-fbae-4ce1-8655-900f27c07aea

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Theorems.hex_f9.hex_72.Thm_LeastSquares_add_mem_l1PredictorClass_of_radii
import Theorems.hex_45.hex_c8.Thm_LeastSquares_neg_mem_l1PredictorClass

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {R₁ R₂ : ℝ}
    (hf : f ∈ l1PredictorClass d R₁) (hg : g ∈ l1PredictorClass d R₂) :
    f - g ∈ l1PredictorClass d (R₁ + R₂) := by
  have hsub : f - g = f + (-g) := sub_eq_add_neg f g
  rw [hsub]
  exact add_mem_l1PredictorClass_of_radii hf (neg_mem_l1PredictorClass hg)
end LeastSquares
