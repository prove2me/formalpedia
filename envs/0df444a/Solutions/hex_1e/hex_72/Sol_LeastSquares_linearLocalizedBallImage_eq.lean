-- Prove2me | solution 1 for LeastSquares.linearLocalizedBallImage_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:21:46.132914+00:00
-- url     : https://prove2.me/submissions/edefc16b-ab8d-4929-a222-43df9e238fca

import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Theorems.hex_0a.hex_0b.Thm_LeastSquares_mem_linearLocalizedBall_iff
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
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    linearLocalizedBallImage n d δ x =
    {v : EmpiricalSpace n | ∃ θ : EuclideanSpace ℝ (Fin d),
      ‖designMatrixMul x θ‖ ≤ δ * Real.sqrt n ∧
      v = fun i => @inner ℝ _ _ θ (x i)} := by
  unfold linearLocalizedBallImage
  ext v
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    unfold linearLocalizedBall localizedBall at hg
    obtain ⟨⟨θ, rfl⟩, hnorm⟩ := hg
    use θ
    constructor
    · rw [empiricalNorm_linear x θ] at hnorm
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      rw [Real.sqrt_inv n] at hnorm
      rw [mul_comm, ← div_eq_mul_inv] at hnorm
      rw [mul_comm]
      exact (div_le_iff₀' hsqrt_pos).mp hnorm
    · rfl
  · rintro ⟨θ, hnorm, rfl⟩
    use fun z => @inner ℝ _ _ θ z
    constructor
    · rw [mem_linearLocalizedBall_iff hn x δ θ]
      exact hnorm
    · rfl
end LeastSquares
