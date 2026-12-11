-- Prove2me | Definitions.hex_fb.hex_e7.Def_EulerChunk3641_011fb2
-- name    : EulerChunk3641_011fb2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:25:34.341301+00:00
-- url     : https://prove2.me/theorems/fbe7462b-9710-56c0-ba68-659dfc709005
-- title:
--   EulerChunk3641_011fb2
-- statement:
--   EulerChunk3641_011fb2 following restaged handoff handoffs/euler/011fb2/chunk_011fb2.lean. Euler chunk 011fb restaged with L1 import Definitions.Def_EulerChunk3641_011fa2 (predecessor published as 011fa2, job f7487750 PUBLISHED tid d3402dbd-1ccd-551b-8f6e-e0ac5ff386bb); body byte-identical to staged 011fb after the import block, replacing the never-published Def_EulerChunk3641_011fa import. Remaining 18 Mathlib imports verbatim. Verified by gate rebuild EXIT0 against the 011fa2 olean in sandbox.
-- source:
--   Local v4.33.1 port; see handoffs/euler/011fb2/chunk_011fb2.lean (gate run143b restage).

import Definitions.hex_d3.hex_40.Def_EulerChunk3641_011fa2
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

section EulerChunkUnit

/-! Actual dilation identities for L² fields and weak harmonic scalar functions. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit
open scoped ContDiff

theorem memLp_dilation {V : Type*} [NormedAddCommGroup V]
    (f : Space → V) (hf : MemLp f 2 volume) (a : ℝ) (ha : a ≠ 0) :
    MemLp (fun x => f (a • x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => f (a • x)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume ha)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).comp_smul ha

theorem lpNorm_dilation_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : Space → V) (hf : MemLp f 2 volume) (a : ℝ) (ha : 0 < a) :
    lpNorm (fun x => f (a • x)) 2 volume ^ 2 = (a^3)⁻¹ * lpNorm f 2 volume ^ 2 := by
  rw [lpNorm_sq_eq_integral_norm_sq _ (memLp_dilation f hf a ha.ne'),
    lpNorm_sq_eq_integral_norm_sq f hf]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => ‖f x‖^2) a (hR := ha.le)]
  simp [Space, smul_eq_mul]

/-- The distributional harmonic test identity is preserved by spatial dilation. -/
theorem scalarWeakHarmonicOn_dilation (f : Space → ℝ) (R : ℝ) (hR : 0 < R)
    (hf : ScalarWeakHarmonicOn (Metric.ball (0 : Space) R) f) :
    ScalarWeakHarmonicOn (Metric.ball (0 : Space) 1) (fun x => f (R • x)) := by
  intro φ hc hs ht
  let ψ : Space → ℝ := fun y => φ (R⁻¹ • y)
  have hcψ : HasCompactSupport ψ := hc.comp_smul (inv_ne_zero hR.ne')
  have hsψ : ContDiff ℝ ∞ ψ := hs.comp (contDiff_id.const_smul R⁻¹)
  have htψ : tsupport ψ ⊆ Metric.ball (0 : Space) R := by
    intro x hx
    have hx' : R⁻¹ • x ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (continuous_const_smul R⁻¹) hx
    have hn : ‖R⁻¹ • x‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using ht hx'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hn
    simp only [Metric.mem_ball, dist_zero_right]
    calc
      ‖x‖ = R * (R⁻¹ * ‖x‖) := by field_simp
      _ < R * 1 := mul_lt_mul_of_pos_left hn hR
      _ = R := mul_one _
  have H := hf ψ hcψ hsψ htψ
  have hΔ (x : Space) : Δ ψ x = R⁻¹ ^ 2 * Δ φ (R⁻¹ • x) :=
    laplacian_comp_const_smul φ hs R⁻¹ x
  simp_rw [hΔ] at H
  have H' : (R⁻¹)^2 * (∫ x, f x * Δ φ (R⁻¹ • x)) = 0 := by
    rw [← integral_const_mul]
    convert H using 1
    congr 1
    funext x
    ring
  have hz : (∫ x, f x * Δ φ (R⁻¹ • x)) = 0 :=
    (mul_eq_zero.mp H').resolve_left (pow_ne_zero 2 (inv_ne_zero hR.ne'))
  have hi := Measure.integral_comp_smul volume
    (fun x => f x * Δ φ (R⁻¹ • x)) R
  have heval (x : Space) : R⁻¹ • (R • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  simp_rw [heval] at hi
  rw [hz, smul_zero] at hi
  exact hi

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Scale-independent local L² control of weak harmonic fields on ordinary R³. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal

theorem weakScalarHarmonic_pointwise_scaled (f : Space → ℝ) (hf : MemLp f 2 volume)
    (R : ℝ) (hR : 0 < R) (hh : ScalarWeakHarmonicOn (Metric.ball (0 : Space) R) f) :
    ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : Space) (R/4) →
      f x ^ 2 ≤ (harmonicQuarterBallConstant * (R^3)⁻¹) * lpNorm f 2 volume ^ 2 := by
  have hs := weakScalarHarmonic_pointwise (fun x => f (R • x))
    (memLp_dilation f hf R hR.ne') (scalarWeakHarmonicOn_dilation f R hR hh)
  have ht := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hR.ne')).ae hs
  filter_upwards [ht] with x hx
  intro hxball
  have hxsmall : R⁻¹ • x ∈ Metric.closedBall (0 : Space) (1/4 : ℝ) := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hxball ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc
      R⁻¹ * ‖x‖ ≤ R⁻¹ * (R/4) := mul_le_mul_of_nonneg_left hxball (inv_nonneg.mpr hR.le)
      _ = 1/4 := by field_simp
  have H := hx hxsmall
  have heval : R • (R⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [heval, lpNorm_dilation_sq f hf R hR] at H
  simpa only [mul_assoc] using H

theorem weakHarmonic_pointwise_scaled (u : L2) (R : ℝ) (hR : 0 < R)
    (hu : WeakHarmonicOn (Metric.ball (0 : Space) R) u) :
    ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : Space) (R/4) →
      ‖u x‖^2 ≤ (harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2 := by
  have H := ae_vector_bound_of_component_bounds (u : Space → Space) (Lp.memLp u)
    (Metric.closedBall (0 : Space) (R/4)) (harmonicQuarterBallConstant * (R^3)⁻¹)
    (fun i => weakScalarHarmonic_pointwise_scaled (fun x => u x i)
      (scalar_component_memLp u (Lp.memLp u) i) R hR
      (scalarWeakHarmonicOn_of_vector_tests _ u hu i))
  simpa only [lpNorm_coe_L2] using H

/-- The radius R of the ambient harmonic ball cancels exactly from the local-energy estimate. -/
theorem weakHarmonic_scaled_smallBall_energy (u : L2) (R : ℝ) (hR : 0 < R)
    (hu : WeakHarmonicOn (Metric.ball (0 : Space) R) u)
    (r : ℝ) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4) :
    localL2Energy (Metric.ball (0 : Space) (R*r)) u ≤
      weakHarmonicSmallBallConstant * r^3 * ‖u‖^2 := by
  have hrr : R*r ≤ R/4 := by nlinarith
  have hb : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Space) (R*r) →
      ‖u x‖^2 ≤ (harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2 := by
    filter_upwards [weakHarmonic_pointwise_scaled u R hR hu] with x hx
    intro hxball
    exact hx ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hrr)) hxball)
  have H := localL2Energy_ball_le_of_ae_bound u
    ((harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2) (R*r) (mul_nonneg hR.le hr) hb
  have heq : (Real.pi * 4 / 3) * (R*r)^3 *
      ((harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2) =
      weakHarmonicSmallBallConstant * r^3 * ‖u‖^2 := by
    unfold weakHarmonicSmallBallConstant
    field_simp
  exact H.trans_eq heq

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! The source localization estimate for the constructed nonlocal boundary operator. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanBoundary
  EulerMeanCurlTensor

def boundaryLocalizationC1 : ℝ := 36 * (2 + 4 * weakHarmonicSmallBallConstant)
def boundaryLocalizationC2 : ℝ := 4 * weakHarmonicSmallBallConstant

theorem boundaryLocalizationC1_nonneg : 0 ≤ boundaryLocalizationC1 := by
  unfold boundaryLocalizationC1
  have hc := weakHarmonicSmallBallConstant_nonneg
  positivity

theorem boundaryLocalizationC2_nonneg : 0 ≤ boundaryLocalizationC2 := by
  unfold boundaryLocalizationC2
  exact mul_nonneg (by norm_num) weakHarmonicSmallBallConstant_nonneg

theorem norm_sub_sq_le_twice_L2 (z w : L2) :
    ‖z-w‖^2 ≤ 2*‖z‖^2 + 2*‖w‖^2 := by
  have h := norm_sub_le z w
  have hz := norm_nonneg z
  have hw := norm_nonneg w
  have hzw := norm_nonneg (z-w)
  nlinarith [sq_nonneg (‖z‖-‖w‖)]

/-- The literal local mass estimate (8), with fixed dimensional constants. -/
theorem boundary_localization (χ : Cutoff) (R : ℝ) (hR : 0 < R) (z : L2)
    (hz : z ∈ solenoidalSpace)
    (hχ : ∀ x ∈ Metric.ball (0 : Space) R, χ.field x = 1)
    (r : ℝ) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4) :
    localL2Energy (Metric.ball (0 : Space) (R*r)) z ≤
      boundaryLocalizationC1 * ‖weakPotential χ z‖^2 +
      boundaryLocalizationC2 * r^3 * ‖z‖^2 := by
  let w := harmonicPart χ z
  have hh : WeakHarmonicOn (Metric.ball (0 : Space) R) (z-w) :=
    weakHarmonicOn_sub_harmonicPart χ _ z hz hχ
  have hloc := weakHarmonic_scaled_smallBall_energy (z-w) R hR hh r hr hrquarter
  have hw : ‖w‖^2 ≤ 36 * ‖weakPotential χ z‖^2 := by
    have H := pow_le_pow_left₀ (norm_nonneg w) (harmonicPart_norm_le χ z) 2
    simpa only [mul_pow, show (6:ℝ)^2 = 36 by norm_num] using H
  have hc := weakHarmonicSmallBallConstant_nonneg
  have hr3 : 0 ≤ r^3 := pow_nonneg hr _
  have hr31 : r^3 ≤ 1 := by
    have H := pow_le_pow_left₀ hr (show r ≤ (1:ℝ) by linarith) 3
    simpa only [one_pow] using H
  have hsplit := norm_sub_sq_le_twice_L2 z w
  calc
    _ ≤ 2 * localL2Energy (Metric.ball (0 : Space) (R*r)) (z-w) + 2 * ‖w‖^2 :=
      localL2Energy_le_of_decomposition _ z w
    _ ≤ 2 * (weakHarmonicSmallBallConstant * r^3 * ‖z-w‖^2) + 2 * ‖w‖^2 := by
      linarith
    _ ≤ 2 * (weakHarmonicSmallBallConstant * r^3 * (2*‖z‖^2+2*‖w‖^2)) +
        2 * ‖w‖^2 := by
      have H := mul_le_mul_of_nonneg_left hsplit (mul_nonneg hc hr3)
      linarith only [H]
    _ = 4 * weakHarmonicSmallBallConstant * r^3 * ‖z‖^2 +
        (2 + 4 * weakHarmonicSmallBallConstant * r^3) * ‖w‖^2 := by ring
    _ ≤ 4 * weakHarmonicSmallBallConstant * r^3 * ‖z‖^2 +
        (2 + 4 * weakHarmonicSmallBallConstant) * ‖w‖^2 := by
      have hfactor : 2 + 4 * weakHarmonicSmallBallConstant * r^3 ≤
          2 + 4 * weakHarmonicSmallBallConstant := by
        have H := mul_le_mul_of_nonneg_left hr31
          (show 0 ≤ 4 * weakHarmonicSmallBallConstant by positivity)
        linarith only [H]
      have H := mul_le_mul_of_nonneg_right hfactor (sq_nonneg ‖w‖)
      linarith only [H]
    _ ≤ 4 * weakHarmonicSmallBallConstant * r^3 * ‖z‖^2 +
        (2 + 4 * weakHarmonicSmallBallConstant) * (36 * ‖weakPotential χ z‖^2) := by
      have H := mul_le_mul_of_nonneg_left hw
        (show 0 ≤ 2 + 4 * weakHarmonicSmallBallConstant by positivity)
      linarith only [H]
    _ = _ := by unfold boundaryLocalizationC1 boundaryLocalizationC2; ring

/-- The same estimate directly in terms of the actual boundary quadratic form. -/
theorem boundary_localization_form (χ : Cutoff) (R : ℝ) (hR : 0 < R) (z : L2)
    (hz : z ∈ solenoidalSpace)
    (hχ : ∀ x ∈ Metric.ball (0 : Space) R, χ.field x = 1)
    (r : ℝ) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4) :
    localL2Energy (Metric.ball (0 : Space) (R*r)) z ≤
      boundaryLocalizationC1 * ⟪boundaryOperator χ z, z⟫_ℝ +
      boundaryLocalizationC2 * r^3 * ‖z‖^2 := by
  rw [boundaryOperator_energy]
  exact boundary_localization χ R hR z hz hχ r hr hrquarter

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Integrating the source's different lower bounds inside and outside the core. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerLiftedPressure
open scoped NNReal

theorem localized_coefficient_lower (M : Space → Space →L[ℝ] Space)
    (hM : AEStronglyMeasurable M volume) (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    (s : Set Space) (hs : MeasurableSet s) (Be Bc : ℝ) (hBe : 0 ≤ Be)
    (hext : ∀ x, x ∉ s → ∀ v : Space, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, x ∈ s → ∀ v : Space, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (z : L2) :
    -Be * ‖z‖^2 - Bc * localL2Energy s z ≤
      ⟪coefficientOperator M hM C hC z, z⟫_ℝ := by
  have hi := integrable_norm_sq_L2 z
  have his := hi.indicator hs
  have hieq : (∫ x, -Be * ‖z x‖^2 - Bc * s.indicator (fun y => ‖z y‖^2) x) =
      -Be * ‖z‖^2 - Bc * localL2Energy s z := by
    rw [integral_sub (hi.const_mul (-Be)) (his.const_mul Bc), integral_const_mul,
      integral_const_mul, integral_indicator hs, integral_norm_sq_L2]
    rfl
  rw [← hieq, MeasureTheory.L2.inner_def]
  apply integral_mono_ae ((hi.const_mul (-Be)).sub (his.const_mul Bc))
    (MeasureTheory.L2.integrable_inner (coefficientOperator M hM C hC z) z)
  filter_upwards [coefficientOperator_ae M hM C hC z] with x hx
  change -Be * ‖z x‖^2 - Bc * s.indicator (fun y => ‖z y‖^2) x ≤
    ⟪(coefficientOperator M hM C hC z) x, z x⟫_ℝ
  rw [hx]
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]
    have H := hcore x hxs (z x)
    nlinarith only [H, mul_nonneg hBe (sq_nonneg ‖z x‖)]
  · rw [Set.indicator_of_notMem hxs, mul_zero, sub_zero]
    exact hext x hxs (z x)

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual source outer cutoff in rescaled particle labels. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerGevrey
open scoped ContDiff

def scaledCutoff (ℓ : ℝ) (hℓ : 0 < ℓ) : Cutoff where
  field := fun x => EulerSpatialCutoffs.outerCutoff (ℓ • x)
  smooth := EulerSpatialCutoffs.outerCutoff_contDiff.comp (contDiff_id.const_smul ℓ)
  compact := EulerSpatialCutoffs.outerCutoff_compactSupport.comp_smul hℓ.ne'

theorem scaledCutoff_one (ℓ : ℝ) (hℓ : 0 < ℓ) (x : Space) (hx : ‖ℓ • x‖ ≤ 1) :
    (scaledCutoff ℓ hℓ).field x = 1 := EulerSpatialCutoffs.outerCutoff_one _ hx

theorem scaledCutoff_one_on_ball (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∀ x ∈ Metric.ball (0 : Space) ℓ⁻¹, (scaledCutoff ℓ hℓ).field x = 1 := by
  intro x hx
  apply scaledCutoff_one ℓ hℓ
  simp only [Metric.mem_ball, dist_zero_right] at hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
  have H := mul_le_mul_of_nonneg_left hx.le hℓ.le
  rwa [mul_inv_cancel₀ hℓ.ne'] at H

theorem scaledCutoff_support (ℓ : ℝ) (hℓ : 0 < ℓ) :
    tsupport (scaledCutoff ℓ hℓ).field ⊆ {x : Space | ‖ℓ • x‖ ≤ 2} := by
  intro x hx
  have H : ℓ • x ∈ tsupport EulerSpatialCutoffs.outerCutoff :=
    tsupport_comp_subset_preimage EulerSpatialCutoffs.outerCutoff (continuous_const_smul ℓ) hx
  change ‖ℓ • x‖ ≤ 2
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    EulerSpatialCutoffs.outerCutoff_support H

theorem scaledCutoff_even (ℓ : ℝ) (hℓ : 0 < ℓ) (x : Space) :
    (scaledCutoff ℓ hℓ).field (-x) = (scaledCutoff ℓ hℓ).field x := by
  change EulerSpatialCutoffs.outerCutoff (ℓ • (-x)) = _
  rw [smul_neg, EulerSpatialCutoffs.outerCutoff_even]
  rfl

theorem physical_ball_eq (ℓ r : ℝ) (hℓ : 0 < ℓ) :
    {x : Space | ‖ℓ • x‖ < r} = Metric.ball (0 : Space) (ℓ⁻¹*r) := by
  ext x
  simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ,
    Metric.mem_ball, dist_zero_right]
  constructor
  · intro h
    have H := mul_lt_mul_of_pos_left h (inv_pos.mpr hℓ)
    simpa only [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul] using H
  · intro h
    have H := mul_lt_mul_of_pos_left h hℓ
    simpa only [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] using H

/-- Rescaling by at most one preserves the fixed factorial derivative bound. -/
theorem scaledCutoff_gevrey (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (scaledCutoff ℓ hℓ).field x‖ ≤
      (9 * (1 + 3 / EulerGevreyCutoff.bumpMass)^2)^3 * majorant 256 0 n := by
  change ‖iteratedFDeriv ℝ n (fun y => EulerSpatialCutoffs.outerCutoff (ℓ • y)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul ℓ
    (EulerSpatialCutoffs.outerCutoff_contDiff.of_le ENat.LEInfty.out), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hℓ.le n)]
  have hpow : ℓ^n ≤ 1 := pow_le_one₀ hℓ.le hℓ1
  calc
    _ ≤ 1 * ‖iteratedFDeriv ℝ n EulerSpatialCutoffs.outerCutoff (ℓ • x)‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using EulerSpatialCutoffs.outerCutoff_gevrey n (ℓ • x)

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-! The concrete boundary lower bound used in the mean time-variational solve. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanBoundary
  EulerLiftedPressure
open scoped NNReal

/-- The actual localized boundary operator compensates for the core's negative gradient. -/
theorem mean_boundary_lower_bound (χ : Cutoff) (R : ℝ) (hR : 0 < R)
    (hχ : ∀ x ∈ Metric.ball (0 : Space) R, χ.field x = 1)
    (M : Space → Space →L[ℝ] Space) (hM : AEStronglyMeasurable M volume)
    (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
    (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4)
    (hext : ∀ x, x ∉ Metric.ball (0 : Space) (R*r) →
      ∀ v : Space, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, x ∈ Metric.ball (0 : Space) (R*r) →
      ∀ v : Space, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (z : L2) (hz : z ∈ solenoidalSpace) :
    -(Be + boundaryLocalizationC2 * Bc * r^3) * ‖z‖^2 ≤
      ⟪coefficientOperator M hM C hC z, z⟫_ℝ + L * ⟪boundaryOperator χ z, z⟫_ℝ := by
  have hcoeff := localized_coefficient_lower M hM C hC
    (Metric.ball (0 : Space) (R*r)) Metric.isOpen_ball.measurableSet Be Bc hBe hext hcore z
  have hloc := mul_le_mul_of_nonneg_left
    (boundary_localization_form χ R hR z hz hχ r hr hrquarter) hBc
  have hcomp := mul_le_mul_of_nonneg_right hL (boundaryOperator_positive χ z)
  nlinarith only [hcoeff, hloc, hcomp]

/-- The exact cutoff and physical-label core from source (7)–(8). -/
theorem scaled_mean_boundary_lower_bound (ℓ : ℝ) (hℓ : 0 < ℓ)
    (M : Space → Space →L[ℝ] Space) (hM : AEStronglyMeasurable M volume)
    (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
    (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4)
    (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : Space, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v : Space, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (z : L2) (hz : z ∈ solenoidalSpace) :
    -(Be + boundaryLocalizationC2 * Bc * r^3) * ‖z‖^2 ≤
      ⟪coefficientOperator M hM C hC z, z⟫_ℝ +
        L * ⟪boundaryOperator (scaledCutoff ℓ hℓ) z, z⟫_ℝ := by
  apply mean_boundary_lower_bound (scaledCutoff ℓ hℓ) ℓ⁻¹ (inv_pos.mpr hℓ)
    (scaledCutoff_one_on_ball ℓ hℓ) M hM C hC Be Bc L r hBe hBc hL hr hrquarter
    ?_ ?_ z hz
  · intro x hx
    apply hext x
    rw [← physical_ball_eq ℓ r hℓ] at hx
    exact le_of_not_gt hx
  · intro x hx
    apply hcore x
    rw [← physical_ball_eq ℓ r hℓ] at hx
    exact hx

end EulerMeanHarmonic
end
end EulerChunkUnit


