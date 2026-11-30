-- Prove2me | solution 1 for LeastSquares.empiricalNorm_le_l1norm_of_columnNormBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:25:14.450797+00:00
-- url     : https://prove2.me/submissions/ce7c3777-89de-426d-8086-cb70499431c8

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Theorems.hex_39.hex_25.Thm_LeastSquares_designMatrixMul_norm_le_sum
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_9b.hex_03.Thm_LeastSquares_empiricalNorm_linear
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (hcol : columnNormBound x) (hn : 0 < n) :
    empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) ≤ l1norm θ := by
  rw [empiricalNorm_linear]
  have hn_sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_inv_sqrt : (n : ℝ)⁻¹.sqrt = 1 / Real.sqrt n := by
    rw [Real.sqrt_inv n, one_div]
  rw [hn_inv_sqrt, one_div, mul_comm, ← div_eq_mul_inv]
  -- Now we need: ‖Xθ‖ / √n ≤ ‖θ‖₁
  calc ‖designMatrixMul x θ‖ / Real.sqrt n
      ≤ (∑ j, ‖θ j‖ * ‖designMatrixColumn x j‖) / Real.sqrt n := by
        apply div_le_div_of_nonneg_right (designMatrixMul_norm_le_sum x θ)
        exact le_of_lt hn_sqrt_pos
    _ = ∑ j, ‖θ j‖ * (‖designMatrixColumn x j‖ / Real.sqrt n) := by
        rw [Finset.sum_div]
        congr 1
        ext j
        ring
    _ ≤ ∑ j, ‖θ j‖ * 1 := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left
        · rw [div_le_one hn_sqrt_pos]
          exact hcol j
        · exact norm_nonneg _
    _ = l1norm θ := by simp only [mul_one, l1norm]
end LeastSquares
