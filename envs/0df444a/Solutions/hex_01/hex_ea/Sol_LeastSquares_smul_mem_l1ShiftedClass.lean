-- Prove2me | solution 1 for LeastSquares.smul_mem_l1ShiftedClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:17:39.876163+00:00
-- url     : https://prove2.me/submissions/9e2a835a-6a0f-488f-bddc-842286153731

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_21.hex_6d.Thm_LeastSquares_l1norm_add_le
import Theorems.hex_13.hex_3f.Thm_LeastSquares_l1norm_smul
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {h : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d)} {α : ℝ}
    (hθ_star : l1norm θ_star ≤ R) (hh : h ∈ l1ShiftedClass d R θ_star)
    (hα_pos : 0 ≤ α) (hα_le : α ≤ 1) :
    α • h ∈ l1ShiftedClass d R θ_star := by
  obtain ⟨θ, hθ_norm, hθ_eq⟩ := hh
  -- Use convex combination: α • θ + (1-α) • θ* is in B₁^d(R)
  use α • θ + (1 - α) • θ_star
  have h1mα : 0 ≤ 1 - α := by linarith
  constructor
  · -- Show ‖α • θ + (1-α) • θ*‖₁ ≤ R
    calc l1norm (α • θ + (1 - α) • θ_star)
        ≤ l1norm (α • θ) + l1norm ((1 - α) • θ_star) := l1norm_add_le _ _
      _ = |α| * l1norm θ + |1 - α| * l1norm θ_star := by rw [l1norm_smul, l1norm_smul]
      _ = α * l1norm θ + (1 - α) * l1norm θ_star := by
          rw [abs_of_nonneg hα_pos, abs_of_nonneg h1mα]
      _ ≤ α * R + (1 - α) * R := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hθ_norm hα_pos
          · exact mul_le_mul_of_nonneg_left hθ_star h1mα
      _ = R := by ring
  · -- Show the function equals α • h
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, hθ_eq, inner_sub_left, inner_add_left,
               inner_smul_left, RCLike.conj_to_real]
    ring
end LeastSquares
