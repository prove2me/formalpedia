-- Prove2me | solution 1 for LeastSquares.smul_mem_l1PredictorClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:17:44.388716+00:00
-- url     : https://prove2.me/submissions/46c33c12-58b9-4057-90be-b3e396fd79fc

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Theorems.hex_df.hex_1c.Thm_LeastSquares_l1norm_nonneg
import Theorems.hex_13.hex_3f.Thm_LeastSquares_l1norm_smul
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ} {α : ℝ}
    (hf : f ∈ l1PredictorClass d R) (hα_pos : 0 ≤ α) (hα_le : α ≤ 1) :
    α • f ∈ l1PredictorClass d R := by
  obtain ⟨θ, hθ_norm, hθ_eq⟩ := hf
  use α • θ
  constructor
  · -- ‖α • θ‖₁ ≤ R
    calc l1norm (α • θ) = |α| * l1norm θ := l1norm_smul α θ
      _ = α * l1norm θ := by rw [abs_of_nonneg hα_pos]
      _ ≤ 1 * l1norm θ := by apply mul_le_mul_of_nonneg_right hα_le (l1norm_nonneg θ)
      _ = l1norm θ := one_mul _
      _ ≤ R := hθ_norm
  · ext x
    simp only [Pi.smul_apply, smul_eq_mul, hθ_eq, inner_smul_left, RCLike.conj_to_real]
end LeastSquares
