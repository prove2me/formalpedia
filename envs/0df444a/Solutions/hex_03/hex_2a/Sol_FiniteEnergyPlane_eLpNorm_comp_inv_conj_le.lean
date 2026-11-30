-- Prove2me | solution 1 for FiniteEnergyPlane.eLpNorm_comp_inv_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T17:10:38.877885+00:00
-- url     : https://prove2.me/submissions/d410449f-4265-4897-9eb5-144321ad9d73

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.RingTheory.Complex



namespace FiniteEnergyPlane

open MeasureTheory Metric Complex
open scoped ENNReal NNReal

/-- The composition with `z ↦ (conj z)⁻¹` maps `L^p(ball 0 1)` boundedly into `L^p` of the annulus
`1 < ‖z‖ < 2`: `‖g ∘ σ‖_{L^p(1<|z|<2)} ≤ 16 ‖g‖_{L^p(|z|<1)}` for every `g` and `1 ≤ p < ∞`. -/
theorem eLpNorm_comp_inv_conj_le_aux {F : Type*} [NormedAddCommGroup F] (g : ℂ → F) (p : ℝ)
    (hp : 1 ≤ p) :
    eLpNorm (fun z => g (starRingEnd ℂ z)⁻¹) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}) ≤
      16 * eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  set A : Set ℂ := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}
  have hA : MeasurableSet A :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  set σ : ℂ → ℂ := fun z => (starRingEnd ℂ z)⁻¹
  set f' : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-((starRingEnd ℂ z) ^ 2)⁻¹)).restrictScalars ℝ).comp
      conjCLE.toContinuousLinearMap
  have hderiv : ∀ z ∈ A, HasFDerivWithinAt σ (f' z) A z := by
    intro z hz
    have hz0 : starRingEnd ℂ z ≠ 0 := by
      intro h
      have h0 : z = 0 := by simpa using h
      have h1 := hz.1
      rw [h0, norm_zero] at h1
      linarith
    exact (((hasDerivAt_inv hz0).hasFDerivAt.restrictScalars ℝ).comp z
      conjCLE.toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt
  have hinj : Set.InjOn σ A := by
    intro a _ b _ h
    have := congrArg (fun x => (starRingEnd ℂ x)⁻¹) h
    simpa [σ, map_inv₀] using this
  have hdet : ∀ z ∈ A, (1 / 16 : ℝ) ≤ |(f' z).det| := by
    intro z hz
    set c : ℂ := -((starRingEnd ℂ z) ^ 2)⁻¹
    have hlin : ((f' z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        (Algebra.lmul ℝ ℂ c).comp conjAe.toLinearEquiv.toLinearMap := by
      ext h <;> simp [f', c, mul_comm]
    have : (f' z).det = Complex.normSq c * (-1) := by
      rw [ContinuousLinearMap.det, hlin, LinearMap.det_comp, det_conjAe, ← Algebra.norm_apply,
        Algebra.norm_complex_apply]
    rw [this]
    have hn : Complex.normSq c = (‖z‖ ^ 4)⁻¹ := by
      simp [c, Complex.normSq_eq_norm_sq, norm_inv, norm_pow]
      ring
    rw [hn, abs_mul, abs_neg, abs_one, mul_one, abs_inv, abs_pow, abs_norm]
    have h1 : ‖z‖ ^ 4 ≤ 16 := by
      have : ‖z‖ ≤ 2 := hz.2.le
      have h0 : 0 ≤ ‖z‖ := norm_nonneg _
      nlinarith [pow_le_pow_left₀ h0 this 4]
    have h2 : 0 < ‖z‖ ^ 4 := by have := hz.1; positivity
    rw [one_div]
    exact inv_anti₀ h2 h1
  have himage : σ '' A ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [σ, mem_ball, dist_zero_right, norm_inv, Complex.norm_conj]
    exact inv_lt_one_of_one_lt₀ hz.1
  -- the lintegral inequality
  have hp0 : (0 : ℝ) < p := by linarith
  set G : ℂ → ℝ≥0∞ := fun x => ‖g x‖ₑ ^ p
  have hlint : ∫⁻ z in A, G (σ z) ≤ 16 * ∫⁻ z in ball 0 1, G z := by
    have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hderiv hinj G
    calc ∫⁻ z in A, G (σ z)
        ≤ ∫⁻ z in A, 16 * (ENNReal.ofReal |(f' z).det| * G (σ z)) := by
          refine setLIntegral_mono' hA fun z hz => ?_
          rw [← mul_assoc]
          conv_lhs => rw [← one_mul (G (σ z))]
          gcongr
          rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num)]
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have := hdet z hz
          linarith
      _ = 16 * ∫⁻ z in σ '' A, G z := by rw [lintegral_const_mul' _ _ (by simp), hcv]
      _ ≤ 16 * ∫⁻ z in ball 0 1, G z := by gcongr
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  rw [eLpNorm_eq_lintegral_rpow_enorm hpne ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm hpne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  have hq : 0 < 1 / p := by positivity
  calc (∫⁻ z in A, ‖g (σ z)‖ₑ ^ p) ^ (1 / p)
      ≤ (16 * ∫⁻ z in ball 0 1, G z) ^ (1 / p) := by gcongr
    _ = (16 : ℝ≥0∞) ^ (1 / p) * (∫⁻ z in ball 0 1, ‖g z‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    _ ≤ 16 * (∫⁻ z in ball 0 1, ‖g z‖ₑ ^ p) ^ (1 / p) := by
        gcongr
        conv_rhs => rw [← ENNReal.rpow_one 16]
        exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
          (by rw [div_le_one hp0]; exact hp)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

theorem solution {F : Type*} [NormedAddCommGroup F] (g : ℂ → F) (p : ℝ)
    (hp : 1 ≤ p) :
    eLpNorm (fun z => g (starRingEnd ℂ z)⁻¹) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}) ≤
      16 * eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) :=
  eLpNorm_comp_inv_conj_le_aux g p hp
