-- Prove2me | solution 1 for LeastSquares.linear_minimax_rate_rank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:02.204091+00:00
-- url     : https://prove2.me/submissions/c2b79b40-2dd7-4cd0-baba-cf3c84b6113f

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
import Theorems.hex_5b.hex_ba.Thm_LeastSquares_linear_shiftedClass_isStarShaped
import Theorems.hex_b0.hex_2d.Thm_LeastSquares_linear_integrable_at_radius
import Theorems.hex_62.hex_6c.Thm_LeastSquares_linear_bddAbove_at_radius
import Theorems.hex_70.hex_dd.Thm_P2M_LeastSquares_linear___star_rank_eq_ff1e5e4a4562
import Theorems.hex_06.hex_65.Thm_P2M_LeastSquares_linear___star_rank_pos_063bd96effd0
import Theorems.hex_03.hex_19.Thm_LeastSquares_linear_critical_inequality_rank
import Theorems.hex_64.hex_0a.Thm_LeastSquares_linear_empiricalSphere_nonempty_rank
import Theorems.hex_59.hex_bb.Thm_P2M_LeastSquares_linear_C__rank_pos_bee0493452b5
import Theorems.hex_86.hex_f5.Thm_P2M_LeastSquares_linear_C__rank_pos_7ace72593b62
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_7f.hex_6c.Thm_LeastSquares_master_error_bound
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical
attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (M : RegressionModel n (EuclideanSpace ℝ (Fin d)))
    (hf_star : M.f_star ∈ linearPredictorClass d)
    (hr : 0 < designMatrixRank M.x)
    (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) :
    ∃ C₁ C₂ : ℝ, C₁ > 0 ∧ C₂ > 0 ∧
      (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          C₁ * M.σ^2 * (designMatrixRank M.x) / n}).toReal ≥
        1 - exp (-C₂ * (designMatrixRank M.x)) := by
  refine ⟨linear_C₁_rank, linear_C₂_rank, linear_C₁_rank_pos, linear_C₂_rank_pos, ?_⟩
  -- Define δ_star using rank
  set r := designMatrixRank M.x
  set δ_star := linear_δ_star_rank M.σ r n with hδ_star_def
  have hδ_star_pos := linear_δ_star_rank_pos M.hσ_pos hr hn
  -- Step 1: Verify all hypotheses of master_error_bound
  have hCI := linear_critical_inequality_rank hn M.x M.σ M.hσ_pos hr hf_star
  have hH_star := linear_shiftedClass_isStarShaped hf_star
  -- For t = δ_star, √(t·δ_star) = √(δ_star²) = δ_star
  have h_sqrt_eq : Real.sqrt (δ_star * δ_star) = δ_star := by
    rw [← sq]
    exact Real.sqrt_sq (le_of_lt hδ_star_pos)
  -- Nonemptiness of empirical sphere at √(δ_star²) = δ_star
  have hne : (empiricalSphere n (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x).Nonempty := by
    rw [h_sqrt_eq]
    exact linear_empiricalSphere_nonempty_rank hn M.x hδ_star_pos hr hf_star
  -- Integrability at √(t·δ_star) = δ_star
  have hint_u : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n) := by
    rw [h_sqrt_eq]
    exact linear_integrable_at_radius M.x hδ_star_pos hf_star
  -- Integrability at δ_star
  have hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      δ_star M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n) :=
    linear_integrable_at_radius M.x hδ_star_pos hf_star
  -- Boundedness at √(t·δ_star) = δ_star
  have hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|} := by
    rw [h_sqrt_eq]
    exact linear_bddAbove_at_radius hn M.x hδ_star_pos hf_star
  -- Step 2: Apply master_error_bound with t = δ_star
  have h_master := master_error_bound hn M (linearPredictorClass d) hf_star δ_star hδ_star_pos
    hCI hH_star δ_star (le_refl δ_star) f_hat hf_hat hne hint_u hint_δ hbdd
  -- Step 3: Show the bound 16·δ_star² = linear_C₁_rank · σ² · r / n
  have h_bound_eq : 16 * δ_star * δ_star = linear_C₁_rank * M.σ^2 * r / n := by
    rw [hδ_star_def, linear_δ_star_rank_eq]
    unfold linear_C₁_rank
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_n_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsqrt_r_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hsqrt_n_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    field_simp
    rw [hsqrt_r_sq, hsqrt_n_sq]
    ring
  -- Step 4: Show the exponent n·δ_star²/(2σ²) = linear_C₂_rank · r
  have h_exp_eq : -n * δ_star * δ_star / (2 * M.σ^2) = -linear_C₂_rank * r := by
    rw [hδ_star_def, linear_δ_star_rank_eq]
    unfold linear_C₂_rank
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_n_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsqrt_r_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
    have hsqrt_n_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hσ_ne : M.σ ≠ 0 := ne_of_gt M.hσ_pos
    field_simp
    rw [hsqrt_r_sq, hsqrt_n_sq]
  -- Step 5: Apply the result
  calc (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          linear_C₁_rank * M.σ^2 * r / n}).toReal
      ≥ (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          16 * δ_star * δ_star}).toReal := by
        apply ENNReal.toReal_mono
        · apply ne_of_lt
          exact measure_lt_top _ _
        · apply MeasureTheory.measure_mono
          intro w hw
          simp only [Set.mem_setOf_eq] at hw ⊢
          calc (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2
              ≤ 16 * δ_star * δ_star := hw
            _ = linear_C₁_rank * M.σ^2 * r / n := h_bound_eq
    _ ≥ 1 - exp (-n * δ_star * δ_star / (2 * M.σ^2)) := h_master
    _ = 1 - exp (-linear_C₂_rank * r) := by rw [h_exp_eq]
end LeastSquares
