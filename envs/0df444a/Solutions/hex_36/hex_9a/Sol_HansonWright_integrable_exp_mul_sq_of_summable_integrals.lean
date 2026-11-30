-- Prove2me | solution 1 for HansonWright.integrable_exp_mul_sq_of_summable_integrals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:40:40.373933+00:00
-- url     : https://prove2.me/submissions/d2ce3d87-1598-4e59-8ccf-c8c47bb9f249

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_5b.hex_f9.Thm_HansonWright_exp_mul_sq_eq_tsum
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsum : Summable fun m : ℕ =>
      ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ) :
    Integrable (fun ω => exp (θ * X ω ^ 2)) μ := by
  let F : ℕ → Ω → ℝ :=
    fun m ω => θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ)
  have hF_nonneg : ∀ m : ℕ, 0 ≤ᵐ[μ] F m := by
    intro m
    exact ae_of_all _ fun ω => by
      dsimp [F]
      exact div_nonneg
        (mul_nonneg (pow_nonneg hθ m) (Even.pow_nonneg (even_two.mul_right m) (X ω)))
        (Nat.cast_nonneg (Nat.factorial m))
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := by
    intro m
    have hpow : Integrable (fun ω => X ω ^ (2 * m)) μ := by
      exact integrable_pow_of_integrable_exp_mul
        (X := X) (t := 1) one_ne_zero
        (by simpa using h.integrable_exp_mul 1)
        (by simpa using h.integrable_exp_mul (-1))
        (2 * m)
    dsimp [F]
    exact (hpow.const_mul (θ ^ m)).div_const _
  have hF_integral_nonneg : ∀ m : ℕ, 0 ≤ ∫ ω, F m ω ∂μ := by
    intro m
    exact integral_nonneg_of_ae (hF_nonneg m)
  have hF_lintegral_eq :
      (∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (F m ω) ∂μ) =
        ENNReal.ofReal (∑' m : ℕ, ∫ ω, F m ω ∂μ) := by
    calc (∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (F m ω) ∂μ)
        = ∑' m : ℕ, ENNReal.ofReal (∫ ω, F m ω ∂μ) := by
          congr with m
          exact (ofReal_integral_eq_lintegral_ofReal (hF_int m) (hF_nonneg m)).symm
      _ = ENNReal.ofReal (∑' m : ℕ, ∫ ω, F m ω ∂μ) := by
          exact (ENNReal.ofReal_tsum_of_nonneg hF_integral_nonneg hsum).symm
  have h_exp_lintegral_eq :
      ∫⁻ ω, ENNReal.ofReal (exp (θ * X ω ^ 2)) ∂μ =
        ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (F m ω) ∂μ := by
    calc ∫⁻ ω, ENNReal.ofReal (exp (θ * X ω ^ 2)) ∂μ
        = ∫⁻ ω, ∑' m : ℕ, ENNReal.ofReal (F m ω) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards with ω
          have hsummable :
              Summable fun m : ℕ => F m ω := by
            convert Real.summable_pow_div_factorial (θ * X ω ^ 2) using 1
            ext m
            dsimp [F]
            rw [mul_pow, ← pow_mul]
          rw [exp_mul_sq_eq_tsum θ (X ω)]
          exact ENNReal.ofReal_tsum_of_nonneg
            (fun m => by
              show 0 ≤ θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ)
              exact div_nonneg
                (mul_nonneg (pow_nonneg hθ m)
                  (Even.pow_nonneg (even_two.mul_right m) (X ω)))
                (Nat.cast_nonneg (Nat.factorial m))) hsummable
      _ = ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (F m ω) ∂μ := by
          rw [lintegral_tsum]
          intro m
          exact (hF_int m).aemeasurable.ennreal_ofReal
  have h_exp_lintegral_ne_top :
      ∫⁻ ω, ENNReal.ofReal (exp (θ * X ω ^ 2)) ∂μ ≠ ⊤ := by
    rw [h_exp_lintegral_eq, hF_lintegral_eq]
    exact ENNReal.ofReal_ne_top
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((h.aemeasurable.pow_const 2).const_mul θ).exp.aestronglyMeasurable
    (ae_of_all _ fun ω => (exp_pos _).le)).mp h_exp_lintegral_ne_top
end HansonWright
