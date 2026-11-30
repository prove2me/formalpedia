-- Prove2me | solution 1 for LeastSquares.mem_linearLocalizedBall_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:20:25.867852+00:00
-- url     : https://prove2.me/submissions/6af97ea6-f756-44ac-b62d-df7a99d6578b

import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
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
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (fun z => @inner ℝ _ _ θ z) ∈ linearLocalizedBall n d δ x ↔
    ‖designMatrixMul x θ‖ ≤ δ * Real.sqrt n := by
  unfold linearLocalizedBall localizedBall
  simp only [Set.mem_sep_iff]
  constructor
  · intro ⟨hmem, hnorm⟩
    -- From empiricalNorm ≤ δ, derive ‖Xθ‖ ≤ δ√n
    rw [empiricalNorm_linear x θ] at hnorm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsqrt_inv_pos : 0 < (n : ℝ)⁻¹.sqrt := by
      rw [Real.sqrt_inv n]
      exact inv_pos.mpr hsqrt_pos
    -- (n⁻¹).sqrt * ‖Xθ‖ ≤ δ implies ‖Xθ‖ ≤ δ / (n⁻¹).sqrt = δ * √n
    have h1 : ‖designMatrixMul x θ‖ ≤ δ / (n : ℝ)⁻¹.sqrt := by
      rw [le_div_iff₀ hsqrt_inv_pos, mul_comm]
      exact hnorm
    rw [Real.sqrt_inv n] at h1
    rw [div_inv_eq_mul] at h1
    exact h1
  · intro hnorm
    constructor
    · -- ⟨θ, ·⟩ ∈ linearPredictorClass d
      exact ⟨θ, rfl⟩
    · -- empiricalNorm ≤ δ
      rw [empiricalNorm_linear x θ]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      rw [Real.sqrt_inv n]
      rw [mul_comm, ← div_eq_mul_inv]
      rw [div_le_iff₀' hsqrt_pos]
      rw [mul_comm]
      exact hnorm
end LeastSquares
