-- Prove2me | Definitions.hex_be.hex_b0.Def_EulerChunk3641_008b
-- name    : EulerChunk3641_008b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T05:43:07.064069+00:00
-- url     : https://prove2.me/theorems/beb030de-6f7c-5222-a157-79820011f3f5
-- title:
--   Euler blowup chunk 008b (#3641)
-- statement:
--   Chunk 008b of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_23.hex_26.Def_EulerChunk3641_005
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Algebra

import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
section EulerChunkUnit

/-! Uniform Taylor remainders for the actual smooth compact cutoffs. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanCutoffCurl
open scoped ContDiff ENNReal

-- Fix the canonical structures before forming the third nested operator space.
private local instance : NormedAddCommGroup (Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (Space →L[ℝ] Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space →L[ℝ] ℝ) := inferInstance

/-- A global second derivative bound gives the quadratic Taylor remainder directly by mean value. -/
theorem norm_linearization_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (hf : ContDiff ℝ ∞ f) (M : ℝ) (hM : 0 ≤ M)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x v : Space) :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ M * ‖v‖ ^ 2 := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hdifference (y : Space) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (s := Set.univ) (fun z _ => hdf z) (fun z _ => hD₂ z)
      (convex_univ : Convex ℝ (Set.univ : Set Space)) (Set.mem_univ x) (Set.mem_univ y)
  have hbound (y : Space) (hy : y ∈ Metric.closedBall x ‖v‖) :
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖v‖ := by
    exact (hdifference y).trans (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,
      dist_eq_norm] using hy) hM)
  have H := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := f) (s := Metric.closedBall x ‖v‖) (C := M * ‖v‖)
    (φ := fderiv ℝ f x) (x := x) (y := x+v)
    (fun y _ => (hf.differentiable (by simp)) y) hbound (convex_closedBall x ‖v‖)
    (by simp) (by simp [dist_eq_norm])
  simpa only [add_sub_cancel_left, pow_two, mul_assoc] using H

/-- Difference quotients converge with a quantitative first-order error. -/
theorem norm_differenceQuotient_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (hf : ContDiff ℝ ∞ f) (M : ℝ) (hM : 0 ≤ M)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (a : Space) (h : ℝ) (hh : h ≠ 0) (x : Space) :
    ‖h⁻¹ • (f (x+h•a) - f x) - fderiv ℝ f x a‖ ≤ M * |h| * ‖a‖ ^ 2 := by
  have heq : h⁻¹ • (f (x+h•a) - f x) - fderiv ℝ f x a =
      h⁻¹ • (f (x+h•a) - f x - fderiv ℝ f x (h•a)) := by
    simp only [smul_sub, map_smul, smul_smul, inv_mul_cancel₀ hh, one_smul]
  rw [heq, norm_smul, norm_inv, Real.norm_eq_abs]
  calc
    _ ≤ |h|⁻¹ * (M * ‖h•a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_linearization_remainder_le f hf M hM hD₂ x (h•a))
        (inv_nonneg.mpr (abs_nonneg h))
    _ = M * |h| * ‖a‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      field_simp [abs_ne_zero.mpr hh]

def Cutoff.directional (χ : Cutoff) (a : Space) : Cutoff :=
  ⟨fun x => fderiv ℝ χ.field x a,
    (χ.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    χ.compact.fderiv_apply ℝ a⟩

theorem Cutoff.directional_fderiv (χ : Cutoff) (a x : Space) :
    fderiv ℝ (χ.directional a).field x = fderiv ℝ (fderiv ℝ χ.field) x a := by
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ (fun y => fderiv ℝ χ.field y a) x) v = _
  have hd : DifferentiableAt ℝ (fderiv ℝ χ.field) x :=
    ((χ.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  rw [fderiv_clm_apply hd (differentiableAt_const a)]
  simpa using χ.smooth.contDiffAt.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) v a

theorem Cutoff.directional_support (χ : Cutoff) (a : Space) :
    tsupport (χ.directional a).field ⊆ tsupport χ.field := tsupport_fderiv_apply_subset ℝ a

theorem Cutoff.sub_support (χ ψ : Cutoff) (K : Set Space) (hK : IsClosed K)
    (hχ : tsupport χ.field ⊆ K) (hψ : tsupport ψ.field ⊆ K) : tsupport (χ.sub ψ).field ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hn
  have h₁ : χ.field x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hn (hχ ht))
  have h₂ : ψ.field x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hn (hψ ht))
  apply hx
  change χ.field x - ψ.field x = 0
  rw [h₁, h₂, sub_self]

/-- A compactly supported cutoff is bounded in the exact duality norm by pointwise data. -/
theorem cutoffBound_le_of_support (χ : Cutoff) (R M₀ M₁ : ℝ)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (hb : ∀ x, ‖χ.field x‖ ≤ M₀) (hdb : ∀ x, ‖fderiv ℝ χ.field x‖ ≤ M₁) :
    cutoffBound χ ≤ 3 * cutoffCurlConstant *
      (M₀ + M₁ * (volume (Metric.closedBall (0 : Space) R)).toReal ^ (1/3 : ℝ)) := by
  have hK := (isCompact_closedBall (0 : Space) R).measure_ne_top (μ := (volume : Measure Space))
  have h₀ := lpNorm_le_bound_volume χ.field χ.smooth.continuous.aestronglyMeasurable _ hK
    M₀ hM₀ hb (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))) (∞ : ℝ≥0∞)
  simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one] at h₀
  have h₁ := lpNorm_le_bound_volume (fderiv ℝ χ.field)
    (χ.smooth.fderiv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable _ hK M₁ hM₁ hdb
    (fun x hx => fderiv_of_notMem_tsupport ℝ (fun ht => hx (hs ht))) 3
  norm_num only [ENNReal.toReal_ofNat] at h₁
  unfold cutoffBound
  rw [lpNorm_gradient_eq_fderiv _ χ.smooth]
  exact mul_le_mul_of_nonneg_left (add_le_add h₀ h₁)
    (mul_nonneg (by norm_num) cutoffCurlConstant_pos.le)

def Cutoff.differenceError (χ : Cutoff) (a : Space) (h : ℝ) : Cutoff :=
  (χ.differenceQuotient a h).sub (χ.directional a)

theorem Cutoff.differenceError_support (χ : Cutoff) (R : ℝ)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (a : Space) (h : ℝ) (hstep : ‖h • a‖ ≤ 1) :
    tsupport (χ.differenceError a h).field ⊆ Metric.closedBall (0 : Space) (R+1) := by
  apply Cutoff.sub_support _ _ _ Metric.isClosed_closedBall
  · exact differenceQuotient_support χ R hs a h hstep
  · intro x hx
    have ht := hs (Cutoff.directional_support χ a hx)
    simp only [Metric.mem_closedBall, dist_zero_right] at ht ⊢
    linarith

theorem Cutoff.differenceError_fderiv (χ : Cutoff) (a : Space) (h : ℝ) (x : Space) :
    fderiv ℝ (χ.differenceError a h).field x =
      h⁻¹ • (fderiv ℝ χ.field (x+h•a) - fderiv ℝ χ.field x) -
        fderiv ℝ (fderiv ℝ χ.field) x a := by
  change fderiv ℝ ((χ.differenceQuotient a h).field - (χ.directional a).field) x = _
  rw [fderiv_sub (f := (χ.differenceQuotient a h).field) (g := (χ.directional a).field)
    ((χ.differenceQuotient a h).smooth.differentiable (by simp) x)
    ((χ.directional a).smooth.differentiable (by simp) x),
    differenceQuotient_fderiv, Cutoff.directional_fderiv]

/-- The cutoff difference quotient converges in precisely the norm controlling the boundary operator. -/
theorem cutoffBound_differenceError (χ : Cutoff) (R M₂ M₃ : ℝ)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ χ.field) x‖ ≤ M₂)
    (hD₃ : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ χ.field)) x‖ ≤ M₃)
    (a : Space) (h : ℝ) (hh : h ≠ 0) (hstep : ‖h • a‖ ≤ 1) :
    cutoffBound (χ.differenceError a h) ≤ cutoffDifferenceConstant R M₂ M₃ * |h| * ‖a‖ ^ 2 := by
  have hb (x : Space) : ‖(χ.differenceError a h).field x‖ ≤ M₂ * |h| * ‖a‖ ^ 2 :=
    norm_differenceQuotient_remainder_le χ.field χ.smooth M₂ hM₂ hD₂ a h hh x
  have hdb (x : Space) : ‖fderiv ℝ (χ.differenceError a h).field x‖ ≤ M₃ * |h| * ‖a‖ ^ 2 := by
    rw [Cutoff.differenceError_fderiv]
    exact norm_differenceQuotient_remainder_le (fderiv ℝ χ.field)
      (χ.smooth.fderiv_right (m := ∞) (by simp)) M₃ hM₃ hD₃ a h hh x
  have H := cutoffBound_le_of_support (χ.differenceError a h) (R+1)
    (M₂ * |h| * ‖a‖ ^ 2) (M₃ * |h| * ‖a‖ ^ 2)
    (mul_nonneg (mul_nonneg hM₂ (abs_nonneg h)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hM₃ (abs_nonneg h)) (sq_nonneg _))
    (Cutoff.differenceError_support χ R hs a h hstep) hb hdb
  refine H.trans_eq ?_
  unfold cutoffDifferenceConstant
  ring

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Spatial translations and their genuine uniform-norm derivatives for matrix coefficients. -/

noncomputable section

namespace EulerMeanCoefficients

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal Filter
open scoped ContDiff BoundedContinuousFunction Topology

section BoundedFields

variable {V : Type*} [NormedAddCommGroup V]

def translated (A : Space →ᵇ V) (a : Space) : Space →ᵇ V :=
  A.compContinuous ⟨fun x => x+a, continuous_id.add continuous_const⟩

@[simp] theorem translated_apply (A : Space →ᵇ V) (a x : Space) :
    translated A a x = A (x+a) := rfl

@[simp] theorem translated_zero (A : Space →ᵇ V) : translated A 0 = A := by
  ext x
  exact congrArg A (add_zero x)

theorem translated_add (A : Space →ᵇ V) (a b : Space) :
    translated (translated A a) b = translated A (b+a) := by
  ext x
  exact congrArg A (add_assoc x b a)

theorem translated_norm_le (A : Space →ᵇ V) (a : Space) : ‖translated A a‖ ≤ ‖A‖ :=
  BoundedContinuousFunction.norm_compContinuous_le _ _

variable [NormedSpace ℝ V]

def boundedDerivative (A : Space →ᵇ V) (hA : ContDiff ℝ ∞ (A : Space → V))
    (C : ℝ) (hC : ∀ x, ‖fderiv ℝ (A : Space → V) x‖ ≤ C) :
    Space →ᵇ (Space →L[ℝ] V) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (A : Space → V))
    (hA.fderiv_right (m := ∞) (by simp)).continuous C hC

def fieldDirection (DA : Space →ᵇ (Space →L[ℝ] V)) (a : Space) : Space →ᵇ V :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => DA x a)
    (DA.continuous.clm_apply continuous_const) (‖DA‖ * ‖a‖)
    (fun x => (DA x).le_opNorm a |>.trans
      (mul_le_mul_of_nonneg_right (DA.norm_coe_le_norm x) (norm_nonneg a)))

@[simp] theorem fieldDirection_apply (DA : Space →ᵇ (Space →L[ℝ] V)) (a x : Space) :
    fieldDirection DA a x = DA x a := rfl

theorem fieldDirection_norm_le (DA : Space →ᵇ (Space →L[ℝ] V)) (a : Space) :
    ‖fieldDirection DA a‖ ≤ ‖DA‖ * ‖a‖ :=
  (BoundedContinuousFunction.norm_le (f := fieldDirection DA a)
    (mul_nonneg (norm_nonneg DA) (norm_nonneg a))).2
    (fun x => (DA x).le_opNorm a |>.trans
      (mul_le_mul_of_nonneg_right (DA.norm_coe_le_norm x) (norm_nonneg a)))

def fieldDerivativeLinear (DA : Space →ᵇ (Space →L[ℝ] V)) : Space →ₗ[ℝ] (Space →ᵇ V) where
  toFun := fieldDirection DA
  map_add' a b := by ext x; exact (DA x).map_add a b
  map_smul' c a := by ext x; exact (DA x).map_smul c a

def fieldDerivativeMap (DA : Space →ᵇ (Space →L[ℝ] V)) : Space →L[ℝ] (Space →ᵇ V) where
  toLinearMap := fieldDerivativeLinear DA
  cont := AddMonoidHomClass.continuous_of_bound (fieldDerivativeLinear DA) ‖DA‖
    (fieldDirection_norm_le DA)

@[simp] theorem fieldDerivativeMap_apply (DA : Space →ᵇ (Space →L[ℝ] V)) (a x : Space) :
    fieldDerivativeMap DA a x = DA x a := rfl

theorem translated_taylor_bound (A : Space →ᵇ V) (DA : Space →ᵇ (Space →L[ℝ] V))
    (hA : ContDiff ℝ ∞ (A : Space → V))
    (hDA : ∀ x, DA x = fderiv ℝ (A : Space → V) x)
    (M : ℝ) (hM : 0 ≤ M)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ (A : Space → V)) x‖ ≤ M) (a b : Space) :
    ‖translated A b - translated A a - fieldDerivativeMap (translated DA a) (b-a)‖ ≤
      M * ‖b-a‖^2 := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hM (sq_nonneg _))).2
  intro x
  change ‖A (x+b) - A (x+a) - DA (x+a) (b-a)‖ ≤ _
  rw [hDA]
  have h := EulerMeanBoundary.norm_linearization_remainder_le
    (A : Space → V) hA M hM h₂ (x+a) (b-a)
  have he : x+a+(b-a) = x+b := by abel
  rwa [he] at h

/-- Bounded actual second derivatives yield the true Fréchet derivative of translation in sup norm. -/
theorem translated_hasFDerivAt (A : Space →ᵇ V) (DA : Space →ᵇ (Space →L[ℝ] V))
    (hA : ContDiff ℝ ∞ (A : Space → V))
    (hDA : ∀ x, DA x = fderiv ℝ (A : Space → V) x)
    (M : ℝ) (hM : 0 ≤ M)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ (A : Space → V)) x‖ ≤ M) (a : Space) :
    HasFDerivAt (translated A) (fieldDerivativeMap (translated DA a)) a := by
  apply hasFDerivAt_iff_tendsto.mpr
  apply squeeze_zero (fun b => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (g := fun b : Space => M * ‖b-a‖)
  · intro b
    calc
      _ ≤ ‖b-a‖⁻¹ * (M * ‖b-a‖^2) := mul_le_mul_of_nonneg_left
        (translated_taylor_bound A DA hA hDA M hM h₂ a b) (inv_nonneg.mpr (norm_nonneg _))
      _ = M * ‖b-a‖ := by
        by_cases h : ‖b-a‖ = 0
        · simp only [h, inv_zero, zero_mul, mul_zero]
        · field_simp
  · have hc : Continuous (fun b : Space => M * ‖b-a‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto a

end BoundedFields

/-- Multiplication by an actual translated coefficient intertwines the ordinary L² translations. -/
theorem multiplier_translation (A : Field) (a : Space) (u : L2) :
    translation a (multiplier A u) = multiplier (translated A a) (translation a u) := by
  apply Lp.ext
  filter_upwards [translation_ae a (multiplier A u),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
      (multiplier_ae A u), multiplier_ae (translated A a) (translation a u),
    translation_ae a u] with x hl hm hr hu
  rw [hl, hm, hr, hu, translated_apply]

end EulerMeanCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! All-order parameter regularity of actual bounded smooth coefficient translations. -/

noncomputable section

namespace EulerMeanCoefficients

open EulerSmoothLimit MeasureTheory InnerProductSpace
open scoped ContDiff BoundedContinuousFunction

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fieldDerivativeMap_norm_le (DA : Space →ᵇ (Space →L[ℝ] V)) :
    ‖fieldDerivativeMap DA‖ ≤ ‖DA‖ :=
  (fieldDerivativeMap DA).opNorm_le_bound (norm_nonneg DA) (fieldDirection_norm_le DA)

def derivativeBundlingLinear : (Space →ᵇ (Space →L[ℝ] V)) →ₗ[ℝ]
    (Space →L[ℝ] (Space →ᵇ V)) where
  toFun := fieldDerivativeMap
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro v
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  map_smul' c A := by
    apply ContinuousLinearMap.ext
    intro v
    apply BoundedContinuousFunction.ext
    intro x
    rfl

/-- Currying a bounded field of linear maps is itself a bounded linear operation. -/
def derivativeBundling : (Space →ᵇ (Space →L[ℝ] V)) →L[ℝ]
    (Space →L[ℝ] (Space →ᵇ V)) where
  toLinearMap := derivativeBundlingLinear
  cont := AddMonoidHomClass.continuous_of_bound derivativeBundlingLinear 1 (fun A => by
    change ‖fieldDerivativeMap A‖ ≤ 1 * ‖A‖
    simpa only [one_mul] using fieldDerivativeMap_norm_le A)

@[simp] theorem derivativeBundling_apply (A : Space →ᵇ (Space →L[ℝ] V)) :
    derivativeBundling A = fieldDerivativeMap A := rfl

/-- A concrete smooth coefficient with globally bounded actual derivatives of every order. -/
structure BoundedSmoothField (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : Space →ᵇ V
  smooth : ContDiff ℝ ∞ (field : Space → V)
  bounded : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (field : Space → V) x‖ ≤ C

namespace BoundedSmoothField

def derivative (A : BoundedSmoothField V) : BoundedSmoothField (Space →L[ℝ] V) where
  field := boundedDerivative A.field A.smooth (Classical.choose (A.bounded 1)) (fun x => by
    rw [← norm_iteratedFDeriv_one]
    exact Classical.choose_spec (A.bounded 1) x)
  smooth := A.smooth.fderiv_right (m := ∞) (by simp)
  bounded n := by
    change ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (fderiv ℝ (A.field : Space → V)) x‖ ≤ C
    simpa only [norm_iteratedFDeriv_fderiv] using A.bounded (n+1)

@[simp] theorem derivative_field_apply (A : BoundedSmoothField V) (x : Space) :
    A.derivative.field x = fderiv ℝ (A.field : Space → V) x := rfl

theorem translation_hasFDerivAt (A : BoundedSmoothField V) (a : Space) :
    HasFDerivAt (translated A.field) (fieldDerivativeMap (translated A.derivative.field a)) a := by
  obtain ⟨M, hM⟩ := A.bounded 2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  apply translated_hasFDerivAt A.field A.derivative.field A.smooth (fun _ => rfl) M hM0
  intro x
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact hM x

theorem translation_fderiv (A : BoundedSmoothField V) :
    fderiv ℝ (translated A.field) = fun a => derivativeBundling (translated A.derivative.field a) :=
  funext (fun a => (A.translation_hasFDerivAt a).fderiv)

private theorem translation_contDiff_nat_aux (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : BoundedSmoothField V),
      ContDiff ℝ n (translated A.field) := by
  induction n with
  | zero =>
    intro V _ _ A
    apply contDiff_zero.mpr
    exact continuous_iff_continuousAt.mpr (fun a => (A.translation_hasFDerivAt a).continuousAt)
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a => (A.translation_hasFDerivAt a).differentiableAt, by simp, ?_⟩
    rw [A.translation_fderiv]
    exact (derivativeBundling (V := V)).contDiff.comp (ih (Space →L[ℝ] V) A.derivative)

/-- Every spatial translation of an actual globally bounded smooth coefficient depends smoothly on its parameter. -/
theorem translation_contDiff (A : BoundedSmoothField V) : ContDiff ℝ ∞ (translated A.field) :=
  contDiff_infty.mpr (fun n => translation_contDiff_nat_aux n V A)

end BoundedSmoothField

end EulerMeanCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The terminal primitive of a genuine Bochner L² time field

The derivative is the input equivalence class.  Integration of its zero extension
constructs the continuous representative, its zero terminal trace, and its
almost-everywhere derivative.  No primitive or evolution solution is assumed.
-/

noncomputable section

namespace EulerTerminalTimePrimitive

open MeasureTheory Set EulerTimeLp EulerVolterraConvolution
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical time representative extended by zero outside the time interval. -/
def zeroExtension (T : ℝ) (u : TimeLp T E) : ℝ → E :=
  (Icc (0 : ℝ) T).indicator u

omit [NormedSpace ℝ E] in
/-- Zero extension preserves genuine square integrability. -/
theorem zeroExtension_memLp (T : ℝ) (u : TimeLp T E) :
    MemLp (zeroExtension T u) 2 volume := by
  exact (memLp_indicator_iff_restrict measurableSet_Icc).2 (Lp.memLp u)

omit [NormedSpace ℝ E] in
/-- The finite time interval makes the zero extension Bochner integrable. -/
theorem zeroExtension_integrable (T : ℝ) (u : TimeLp T E) :
    Integrable (zeroExtension T u) volume := by
  exact (show IntegrableOn (fun t => u t) (Icc (0 : ℝ) T) volume from
    (Lp.memLp u).integrable (by norm_num)).integrable_indicator measurableSet_Icc

omit [NormedSpace ℝ E] in
/-- The zero extension is the original time field almost everywhere on its interval. -/
theorem zeroExtension_ae (T : ℝ) (u : TimeLp T E) :
    zeroExtension T u =ᵐ[timeMeasure T] fun t => u t :=
  indicator_ae_eq_restrict measurableSet_Icc

/-- The actual real-valued-time representative, with terminal value zero. -/
def realPrimitive (T : ℝ) (u : TimeLp T E) (t : ℝ) : E :=
  ∫ s in T..t, zeroExtension T u s

/-- The constructed primitive is continuous on all of real time. -/
theorem realPrimitive_continuous (T : ℝ) (u : TimeLp T E) :
    Continuous (realPrimitive T u) :=
  (zeroExtension_integrable T u).continuous_primitive T

/-- The terminal condition holds by construction. -/
@[simp] theorem realPrimitive_terminal (T : ℝ) (u : TimeLp T E) :
    realPrimitive T u T = 0 := by simp [realPrimitive]

/-- All increments are the literal Bochner integrals of the zero-extended derivative. -/
theorem realPrimitive_increment (T : ℝ) (u : TimeLp T E) (s t : ℝ) :
    realPrimitive T u t - realPrimitive T u s = ∫ r in s..t, zeroExtension T u r :=
  intervalIntegral.integral_interval_sub_left
    (zeroExtension_integrable T u).intervalIntegrable
    (zeroExtension_integrable T u).intervalIntegrable

/-- On the time interval this is exactly the terminal integral of the input field. -/
theorem realPrimitive_eq_neg_integral (T : ℝ) (u : TimeLp T E)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    realPrimitive T u t = -(∫ s in t..T, u s) := by
  rw [realPrimitive, intervalIntegral.integral_symm]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.2] at hs
  change (Icc (0 : ℝ) T).indicator (fun x => u x) s = u s
  exact Set.indicator_of_mem (show s ∈ Icc (0 : ℝ) T from ⟨ht.1.trans hs.1, hs.2⟩) _

/-- The constructed real-time representative has its genuine derivative almost everywhere. -/
theorem realPrimitive_hasDerivAt_ae_global [CompleteSpace E] (T : ℝ) (u : TimeLp T E) :
    ∀ᵐ t, HasDerivAt (realPrimitive T u) (zeroExtension T u t) t := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (zeroExtension_integrable T u).locallyIntegrable]
    with t ht using ht T

/-- Its derivative on the time interval is the original Bochner L² field. -/
theorem realPrimitive_hasDerivAt_ae [CompleteSpace E] (T : ℝ) (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (realPrimitive T u) (u t) t := by
  filter_upwards [ae_mono Measure.restrict_le_self (realPrimitive_hasDerivAt_ae_global T u),
    zeroExtension_ae T u] with t ht he
  simpa only [he] using ht

/-- The genuine continuous path on the prescribed time interval. -/
def primitivePath (T : ℝ) (u : TimeLp T E) : C(Icc (0 : ℝ) T, E) :=
  ⟨fun t => realPrimitive T u t, (realPrimitive_continuous T u).comp continuous_subtype_val⟩

/-- Cauchy--Schwarz for a square-integrable scalar function on an interval. -/
theorem integral_sq_le_length_mul (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun t => (g t)^2) volume a b) :
    (∫ t in a..b, g t)^2 ≤ (b-a)*(∫ t in a..b, (g t)^2) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let c := (∫ t in a..b, g t)/(b-a)
  have hn := intervalIntegral.integral_nonneg (μ := volume) hab.le
    (fun t _ => sq_nonneg (g t-c))
  have he : (fun t => (g t-c)^2) = (fun t => (g t)^2-2*c*g t+c^2) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_add (hg2.sub (hg.const_mul (2*c)))
    intervalIntegrable_const, intervalIntegral.integral_sub hg2 (hg.const_mul (2*c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hn
  simp only [smul_eq_mul] at hn
  have hlen : 0 < b-a := sub_pos.mpr hab
  have hc : c*(b-a) = ∫ t in a..b, g t := div_mul_cancel₀ _ hlen.ne'
  have hp := mul_nonneg hlen.le hn
  nlinarith [sq_nonneg ((b-a)*(∫ t in a..b, g t))]

/-- Bochner Cauchy--Schwarz, requiring actual square integrability rather than continuity. -/
theorem norm_integral_sq_le_length_mul (f : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun t => ‖f t‖^2) volume a b) :
    ‖∫ t in a..b, f t‖^2 ≤ (b-a)*(∫ t in a..b, ‖f t‖^2) := by
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hab
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (integral_sq_le_length_mul (fun t => ‖f t‖) hab hf.norm hf2)

omit [NormedSpace ℝ E] in
/-- The squared norm of the zero extension is integrable on all of real time. -/
theorem zeroExtension_norm_sq_integrable (T : ℝ) (u : TimeLp T E) :
    Integrable (fun t => ‖zeroExtension T u t‖^2) volume :=
  (zeroExtension_memLp T u).integrable_norm_pow (by norm_num)

omit [NormedSpace ℝ E] in
/-- Zero extension preserves the literal L² time energy. -/
theorem zeroExtension_norm_sq_integral (T : ℝ) (u : TimeLp T E) :
    (∫ t, ‖zeroExtension T u t‖^2) = ‖u‖^2 := by
  calc
    (∫ t, ‖zeroExtension T u t‖^2) = ∫ t in Icc (0 : ℝ) T, ‖u t‖^2 := by
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [zeroExtension, ht]
    _ = ‖u‖^2 := (norm_sq_eq_integral T u).symm

/-- The sharp terminal trace bound at every time, with the global derivative energy. -/
theorem realPrimitive_norm_sq_le (T : ℝ) (u : TimeLp T E) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖realPrimitive T u t‖^2 ≤ (T-t)*‖u‖^2 := by
  have hlocal := norm_integral_sq_le_length_mul (zeroExtension T u) ht.2
    (zeroExtension_integrable T u).intervalIntegrable
    (zeroExtension_norm_sq_integrable T u).intervalIntegrable
  have hmono : (∫ s in t..T, ‖zeroExtension T u s‖^2) ≤ ‖u‖^2 := by
    rw [intervalIntegral.integral_of_le ht.2]
    exact (setIntegral_le_integral (zeroExtension_norm_sq_integrable T u)
      (Filter.Eventually.of_forall (fun s => sq_nonneg ‖zeroExtension T u s‖))).trans_eq
      (zeroExtension_norm_sq_integral T u)
  rw [realPrimitive, intervalIntegral.integral_symm, norm_neg]
  exact hlocal.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr ht.2))

/-- The pointwise square-root form of the sharp terminal trace estimate. -/
theorem realPrimitive_norm_le (T : ℝ) (u : TimeLp T E) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖realPrimitive T u t‖ ≤ Real.sqrt (T-t)*‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht.2)]
  exact realPrimitive_norm_sq_le T u t ht

/-- The constructed representative is absolutely continuous, also for vector-valued inputs. -/
theorem realPrimitive_absolutelyContinuous (T : ℝ) (u : TimeLp T E) :
    AbsolutelyContinuousOnInterval (realPrimitive T u) 0 T := by
  let g : ℝ → ℝ := fun t => ∫ r in T..t, ‖zeroExtension T u r‖
  have hg : AbsolutelyContinuousOnInterval g 0 T :=
    (zeroExtension_integrable T u).norm.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      right_mem_uIcc
  have hd (s t : ℝ) : dist (realPrimitive T u s) (realPrimitive T u t) ≤ dist (g s) (g t) := by
    calc
      dist (realPrimitive T u s) (realPrimitive T u t) =
          ‖∫ r in t..s, zeroExtension T u r‖ := by rw [dist_eq_norm, realPrimitive_increment]
      _ ≤ |∫ r in t..s, ‖zeroExtension T u r‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
      _ = dist (g s) (g t) := by
        rw [Real.dist_eq]
        congr 1
        exact (intervalIntegral.integral_interval_sub_left
          (zeroExtension_integrable T u).norm.intervalIntegrable
          (zeroExtension_integrable T u).norm.intervalIntegrable).symm
  exact squeeze_zero (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))
    (fun _ => Finset.sum_le_sum (fun _ _ => hd _ _)) hg

omit [NormedSpace ℝ E] in
/-- The zero extension respects addition as an actual Lebesgue almost-everywhere identity. -/
theorem zeroExtension_add_ae (T : ℝ) (u v : TimeLp T E) :
    zeroExtension T (u+v) =ᵐ[volume] fun t => zeroExtension T u t+zeroExtension T v t := by
  have h := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp (Lp.coeFn_add u v)
  filter_upwards [h] with t ht
  by_cases hm : t ∈ Icc (0 : ℝ) T
  · simpa [zeroExtension, hm] using ht
  · simp [zeroExtension, hm]

/-- The zero extension respects real scalar multiplication almost everywhere. -/
theorem zeroExtension_smul_ae (T : ℝ) (a : ℝ) (u : TimeLp T E) :
    zeroExtension T (a • u) =ᵐ[volume] fun t => a • zeroExtension T u t := by
  have h := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp (Lp.coeFn_smul a u)
  filter_upwards [h] with t ht
  by_cases hm : t ∈ Icc (0 : ℝ) T
  · simpa [zeroExtension, hm] using ht
  · simp [zeroExtension, hm]

/-- The primitive path respects addition of genuine L² equivalence classes. -/
theorem primitivePath_add (T : ℝ) (u v : TimeLp T E) :
    primitivePath T (u+v) = primitivePath T u+primitivePath T v := by
  ext t
  change (∫ r in T..t.val, zeroExtension T (u+v) r) =
    (∫ r in T..t.val, zeroExtension T u r)+(∫ r in T..t.val, zeroExtension T v r)
  rw [← intervalIntegral.integral_add (zeroExtension_integrable T u).intervalIntegrable
    (zeroExtension_integrable T v).intervalIntegrable]
  exact intervalIntegral.integral_congr_ae ((zeroExtension_add_ae T u v).mono (fun _ h _ => h))

/-- The primitive path respects real scalar multiplication. -/
theorem primitivePath_smul (T : ℝ) (a : ℝ) (u : TimeLp T E) :
    primitivePath T (a • u) = a • primitivePath T u := by
  ext t
  change (∫ r in T..t.val, zeroExtension T (a • u) r) = a • (∫ r in T..t.val, zeroExtension T u r)
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr_ae ((zeroExtension_smul_ae T a u).mono (fun _ h _ => h))

/-- The continuous-path norm is bounded by the sharp terminal trace constant. -/
theorem primitivePath_norm_le (T : ℝ) (_hT : 0 ≤ T) (u : TimeLp T E) :
    ‖primitivePath T u‖ ≤ Real.sqrt T*‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
  intro t
  exact (realPrimitive_norm_le T u t t.property).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self T t.property.1)) (norm_nonneg _))

/-- Bounded terminal integration from actual Bochner L² fields to continuous paths. -/
def terminalPrimitive (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  ({ toFun := primitivePath T
     map_add' := primitivePath_add T
     map_smul' := fun a u => by simpa only [RingHom.id_apply] using primitivePath_smul T a u } :
      TimeLp T E →ₗ[ℝ] C(Icc (0 : ℝ) T, E)).mkContinuous (Real.sqrt T) (primitivePath_norm_le T hT)

/-- Evaluation is the actual integral representative. -/
@[simp] theorem terminalPrimitive_apply (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E)
    (t : Icc (0 : ℝ) T) : terminalPrimitive T hT u t = realPrimitive T u t := rfl

/-- The bounded primitive has exactly zero terminal trace. -/
@[simp] theorem terminalPrimitive_terminal (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    terminalPrimitive T hT u ⟨T, hT, le_rfl⟩ = 0 := realPrimitive_terminal T u

/-- The sharp pointwise squared trace estimate for the bounded primitive. -/
theorem terminalPrimitive_apply_norm_sq_le (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E)
    (t : Icc (0 : ℝ) T) : ‖terminalPrimitive T hT u t‖^2 ≤ (T-t.val)*‖u‖^2 :=
  realPrimitive_norm_sq_le T u t t.property

/-- Evaluation at any interval point is a continuous linear map of the derivative. -/
def evaluation (T : ℝ) (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) : TimeLp T E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ t).comp (terminalPrimitive T hT)

/-- The initial trace, with its zero-terminal normalization. -/
def initialTrace (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] E :=
  evaluation T hT ⟨0, le_rfl, hT⟩

/-- The bounded primitive regarded as an actual Bochner L² time field. -/
def primitiveTimeLp (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] TimeLp T E :=
  (pathLpOperator T hT).comp (terminalPrimitive T hT)

/-- The Bochner primitive is represented by the same continuous real-time function. -/
theorem primitiveTimeLp_ae (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    (primitiveTimeLp T hT u : ℝ → E) =ᵐ[timeMeasure T] realPrimitive T u := by
  change (pathLp T hT (terminalPrimitive T hT u) : ℝ → E) =ᵐ[timeMeasure T] realPrimitive T u
  filter_upwards [pathLp_ae T hT (terminalPrimitive T hT u),
    ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht]
  change realPrimitive T u (projIcc 0 T hT t) = realPrimitive T u t
  rw [projIcc_of_mem hT hmem]

/-- The primitive's increments within the interval are literal integrals of its L² derivative. -/
theorem terminalPrimitive_increment (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E)
    (s t : Icc (0 : ℝ) T) :
    terminalPrimitive T hT u t-terminalPrimitive T hT u s = ∫ r in s.val..t.val, u r := by
  rw [terminalPrimitive_apply, terminalPrimitive_apply, realPrimitive_increment]
  apply intervalIntegral.integral_congr
  intro r hr
  have hm : r ∈ Icc (0 : ℝ) T :=
    (uIcc_subset_Icc s.property t.property) hr
  exact Set.indicator_of_mem hm _

/-- The explicit initial trace is the negative total integral of the derivative. -/
theorem initialTrace_eq_integral (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    initialTrace T hT u = -(∫ t in 0..T, u t) :=
  realPrimitive_eq_neg_integral T u 0 ⟨le_rfl, hT⟩

/-- The initial trace has the exact squared energy estimate from the source. -/
theorem initialTrace_norm_sq_le (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    ‖initialTrace T hT u‖^2 ≤ T*‖u‖^2 := by
  change ‖terminalPrimitive T hT u ⟨0, le_rfl, hT⟩‖^2 ≤ T*‖u‖^2
  simpa only [sub_zero] using terminalPrimitive_apply_norm_sq_le T hT u ⟨0, le_rfl, hT⟩

/-- The operator norm of terminal integration is bounded by the square root of the interval length. -/
theorem terminalPrimitive_norm_le (T : ℝ) (hT : 0 ≤ T) :
    ‖terminalPrimitive (E := E) T hT‖ ≤ Real.sqrt T :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (primitivePath_norm_le T hT)

/-- Evaluation retains the sharper bound corresponding to the remaining interval length. -/
theorem evaluation_norm_le (T : ℝ) (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) :
    ‖evaluation (E := E) T hT t‖ ≤ Real.sqrt (T-t.val) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  exact realPrimitive_norm_le T u t t.property

/-- The initial trace is a bounded map with the exact source trace constant. -/
theorem initialTrace_norm_le (T : ℝ) (hT : 0 ≤ T) :
    ‖initialTrace (E := E) T hT‖ ≤ Real.sqrt T := by
  change ‖evaluation (E := E) T hT ⟨0, le_rfl, hT⟩‖ ≤ Real.sqrt T
  simpa only [sub_zero] using evaluation_norm_le (E := E) T hT ⟨0, le_rfl, hT⟩

/-- The integral version of the terminal Poincaré estimate, for actual L² derivative data. -/
theorem realPrimitive_poincare (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    (∫ t in 0..T, ‖realPrimitive T u t‖^2) ≤ T^2/2*‖u‖^2 := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT
    (((realPrimitive_continuous T u).norm.pow 2).intervalIntegrable 0 T)
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable (a := 0) (b := T))
    (fun t ht => realPrimitive_norm_sq_le T u t ht)
  have he : (∫ t in 0..T, (T-t)*‖u‖^2) = T^2/2*‖u‖^2 := by
    have hic : IntervalIntegrable (fun _ : ℝ => T) volume 0 T := intervalIntegrable_const
    have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 T := continuous_id.intervalIntegrable 0 T
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub hic hid,
      intervalIntegral.integral_const, integral_id]
    simp only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), smul_eq_mul]
    ring
  exact hi.trans_eq he

/-- The sharp source Poincaré constant for the genuine bounded Bochner primitive. -/
theorem primitiveTimeLp_norm_sq_le (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    ‖primitiveTimeLp T hT u‖^2 ≤ T^2/2*‖u‖^2 := by
  rw [norm_sq_eq_integral]
  have he : (∫ t, ‖(primitiveTimeLp T hT u : ℝ → E) t‖^2 ∂timeMeasure T) =
      ∫ t in 0..T, ‖realPrimitive T u t‖^2 := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae ((primitiveTimeLp_ae T hT u).mono
      (fun _ h => congrArg (fun v : E => ‖v‖^2) h))
  rw [he]
  exact realPrimitive_poincare T hT u

/-- The corresponding operator norm bound, suitable for composing variational forms. -/
theorem primitiveTimeLp_norm_le (T : ℝ) (hT : 0 ≤ T) :
    ‖primitiveTimeLp (E := E) T hT‖ ≤ Real.sqrt (T^2/2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact primitiveTimeLp_norm_sq_le T hT u

/-- Distinct derivative classes give distinct terminal-zero paths.
Thus Bochner L², equipped with the derivative norm, is a faithful Hilbert model
of these terminal H¹ paths when the target is a Hilbert space. -/
theorem terminalPrimitive_injective [CompleteSpace E] (T : ℝ) (hT : 0 ≤ T) :
    Function.Injective (terminalPrimitive (E := E) T hT) := by
  intro u v huv
  apply Lp.ext
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [realPrimitive_hasDerivAt_ae T u, realPrimitive_hasDerivAt_ae T v, hmem]
    with t hu hv ht
  have he : realPrimitive T u =ᶠ[𝓝 t] realPrimitive T v := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact congrArg (fun f : C(Icc (0 : ℝ) T, E) => f ⟨s, hs.1.le, hs.2.le⟩) huv
  exact hu.unique (hv.congr_of_eventuallyEq he)

/-- Every absolutely continuous terminal-zero path with the prescribed L²
derivative is the constructed primitive.  This identifies arbitrary genuine H¹
test paths with the derivative-coordinate model used by the variational form. -/
theorem eq_realPrimitive_of_ac_hasDerivAt_ae [CompleteSpace E]
    (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) (η : ℝ → E)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (u t) t)
    (hterminal : η T = 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    η t = realPrimitive T u t := by
  have hdiff := hη.sub (realPrimitive_absolutelyContinuous T u)
  have hz : ∀ᵐ s ∂timeMeasure T, HasDerivAt (η-realPrimitive T u) 0 s := by
    filter_upwards [hder, realPrimitive_hasDerivAt_ae T u] with s hs hj
    simpa only [sub_self] using hs.sub hj
  have hz' : ∀ᵐ s, s ∈ uIcc (0 : ℝ) T → HasDerivAt (η-realPrimitive T u) 0 s := by
    rw [uIcc_of_le hT]
    exact (ae_restrict_iff' measurableSet_Icc).mp hz
  obtain ⟨c, hc⟩ := hdiff.const_of_ae_hasDerivAt_zero hz'
  have hc0 : c = 0 := by
    have he := hc T right_mem_uIcc
    simpa only [Pi.sub_apply, hterminal, realPrimitive_terminal, sub_self] using he.symm
  have he := hc t (by simpa only [uIcc_of_le hT] using ht)
  rw [hc0] at he
  exact sub_eq_zero.mp he

end EulerTerminalTimePrimitive
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Products of genuine time-H¹ paths and differentiable operator paths

The product derivative is constructed in the actual Bochner L² space from the
coefficient multiplier and terminal primitive. Its integral is identified with
the literal pointwise product by absolute continuity and uniqueness of primitives.
-/

noncomputable section


namespace EulerTimeH1OperatorProduct

open MeasureTheory Set Filter EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise application of two absolutely continuous operator/vector paths is
absolutely continuous. The estimate uses their actual compact-interval bounds. -/
theorem clm_apply_absolutelyContinuous {a b : ℝ} {A : ℝ → E →L[ℝ] F} {u : ℝ → E}
    (hA : AbsolutelyContinuousOnInterval A a b)
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t => A t (u t)) a b := by
  obtain ⟨C, hC⟩ := hA.exists_bound
  obtain ⟨D, hD⟩ := hu.exists_bound
  unfold AbsolutelyContinuousOnInterval at hA hu
  apply squeeze_zero' ?_ ?_ (by simpa using (hu.const_mul C).add (hA.const_mul D))
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)
  rw [eventually_inf_principal]
  filter_upwards with (n, I) hnI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  gcongr with i hi
  have hs := (show ∀ i ∈ Finset.range n, (I i).1 ∈ uIcc a b ∧ (I i).2 ∈ uIcc a b from
    hnI.left) i hi
  calc
    dist (A (I i).1 (u (I i).1)) (A (I i).2 (u (I i).2)) ≤
        dist (A (I i).1 (u (I i).1)) (A (I i).1 (u (I i).2)) +
        dist (A (I i).1 (u (I i).2)) (A (I i).2 (u (I i).2)) := dist_triangle _ _ _
    _ ≤ C * dist (u (I i).1) (u (I i).2) + D * dist (A (I i).1) (A (I i).2) := by
      apply add_le_add
      · rw [dist_eq_norm, ← map_sub, dist_eq_norm]
        exact ((A (I i).1).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hC _ hs.1) (norm_nonneg _))
      · rw [dist_eq_norm, ← sub_apply, dist_eq_norm]
        exact ((A (I i).1-A (I i).2).le_opNorm _).trans (by
          calc
            _ ≤ ‖A (I i).1-A (I i).2‖ * D :=
              mul_le_mul_of_nonneg_left (hD _ hs.2) (norm_nonneg _)
            _ = _ := mul_comm _ _)

variable (T : ℝ) (hT : 0 ≤ T)
  (A A' : C(Icc (0 : ℝ) T, E →L[ℝ] F))

/-- A genuine differentiable extension supplies the within-interval derivative
hypothesis for its clamped continuous path, including both endpoints. -/
theorem operatorPath_hasDerivWithinAt_of_extension (a : ℝ → E →L[ℝ] F)
    (ha : ∀ t : Icc (0 : ℝ) T, A t = a t)
    (hader : ∀ t : Icc (0 : ℝ) T, HasDerivAt a (A' t) t) :
    ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A' t) (Icc (0 : ℝ) T) t := by
  intro t
  apply (hader t).hasDerivWithinAt.congr_of_mem _ t.property
  intro x hx
  simpa only [extendPath, projIcc_of_mem hT hx] using ha ⟨x, hx⟩

/-- Within-interval differentiability with a continuous derivative implies actual
absolute continuity of the clamped coefficient path. -/
theorem operatorPath_absolutelyContinuous
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A' t) (Icc (0 : ℝ) T) t) :
    AbsolutelyContinuousOnInterval (extendPath T hT A) 0 T := by
  have hl : LipschitzOnWith ‖A'‖₊ (extendPath T hT A) (Icc (0 : ℝ) T) := by
    apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := extendPath T hT A')
    · intro t ht
      simpa only [extendPath, projIcc_of_mem hT ht] using hA ⟨t, ht⟩
    · intro t ht
      exact A'.norm_coe_le_norm (projIcc 0 T hT t)
  have hl' : LipschitzOnWith ‖A'‖₊ (extendPath T hT A) (uIcc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT] using hl
  exact hl'.absolutelyContinuousOnInterval

/-- The derivative of `A(t) Ju(t)`, constructed as an actual bounded L² operator. -/
def productDerivative : TimeLp T E →L[ℝ] TimeLp T F :=
  (timeMultiplier T hT A').comp (primitiveTimeLp T hT) + timeMultiplier T hT A

/-- The product derivative has its literal Leibniz-rule representative. -/
theorem productDerivative_ae (u : TimeLp T E) :
    (productDerivative T hT A A' u : ℝ → F) =ᵐ[timeMeasure T]
      fun t => extendPath T hT A' t (realPrimitive T u t) + extendPath T hT A t (u t) := by
  filter_upwards [Lp.coeFn_add (timeMultiplier T hT A' (primitiveTimeLp T hT u))
      (timeMultiplier T hT A u),
    timeMultiplier_ae T hT A' (primitiveTimeLp T hT u), timeMultiplier_ae T hT A u,
    primitiveTimeLp_ae T hT u] with t hadd ha' ha hu
  change (timeMultiplier T hT A' (primitiveTimeLp T hT u) + timeMultiplier T hT A u) t = _
  change _ = (timeMultiplier T hT A' (primitiveTimeLp T hT u)) t +
    (timeMultiplier T hT A u) t at hadd
  rw [hadd, ha', ha, hu]

/-- The actual pointwise coefficient-times-primitive path. -/
def productPrimitive (u : TimeLp T E) : ℝ → F :=
  fun t => extendPath T hT A t (realPrimitive T u t)

/-- Every such product has zero terminal trace. -/
@[simp] theorem productPrimitive_terminal (u : TimeLp T E) : productPrimitive T hT A u T = 0 := by
  simp only [productPrimitive, realPrimitive_terminal, map_zero]

/-- The product path is genuinely absolutely continuous. -/
theorem productPrimitive_absolutelyContinuous
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A' t) (Icc (0 : ℝ) T) t)
    (u : TimeLp T E) : AbsolutelyContinuousOnInterval (productPrimitive T hT A u) 0 T :=
  clm_apply_absolutelyContinuous (operatorPath_absolutelyContinuous T hT A A' hA)
    (realPrimitive_absolutelyContinuous T u)

/-- The constructed L² field is the actual a.e. derivative of the pointwise product. -/
theorem productPrimitive_hasDerivAt_ae [CompleteSpace E]
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A' t) (Icc (0 : ℝ) T) t)
    (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (productPrimitive T hT A u) (productDerivative T hT A A' u t) t := by
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem, realPrimitive_hasDerivAt_ae T u,
    productDerivative_ae T hT A A' u] with t ht hu hprod
  rw [hprod]
  have hAt := (hA ⟨t, ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hAt' : HasDerivAt (extendPath T hT A) (extendPath T hT A' t) t := by
    simpa only [extendPath, projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩] using hAt
  exact hAt'.clm_apply hu

/-- The literal product is the terminal primitive of the derivative constructed
in L². This identifies the product as a genuine terminal-zero H¹ path. -/
theorem productPrimitive_eq_realPrimitive [CompleteSpace E] [CompleteSpace F]
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A' t) (Icc (0 : ℝ) T) t)
    (u : TimeLp T E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    productPrimitive T hT A u t = realPrimitive T (productDerivative T hT A A' u) t :=
  eq_realPrimitive_of_ac_hasDerivAt_ae T hT (productDerivative T hT A A' u)
    (productPrimitive T hT A u) (productPrimitive_absolutelyContinuous T hT A A' hA u)
    (productPrimitive_hasDerivAt_ae T hT A A' hA u) (productPrimitive_terminal T hT A u) t ht

/-- Integrating the product derivative recovers the literal pointwise product
at every time, including both endpoints. -/
theorem terminalPrimitive_productDerivative [CompleteSpace E] [CompleteSpace F]
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A' t) (Icc (0 : ℝ) T) t)
    (u : TimeLp T E) (t : Icc (0 : ℝ) T) :
    terminalPrimitive T hT (productDerivative T hT A A' u) t =
      A t (terminalPrimitive T hT u t) := by
  change realPrimitive T (productDerivative T hT A A' u) t = A t (realPrimitive T u t)
  simpa only [productPrimitive, extendPath, projIcc_of_mem hT t.property] using
    (productPrimitive_eq_realPrimitive T hT A A' hA u t t.property).symm

/-- The same product rule is an exact identity of actual Bochner L² fields. -/
theorem primitiveTimeLp_productDerivative [CompleteSpace E] [CompleteSpace F]
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A' t) (Icc (0 : ℝ) T) t)
    (u : TimeLp T E) :
    primitiveTimeLp T hT (productDerivative T hT A A' u) =
      timeMultiplier T hT A (primitiveTimeLp T hT u) := by
  apply Lp.ext
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem, primitiveTimeLp_ae T hT (productDerivative T hT A A' u),
    timeMultiplier_ae T hT A (primitiveTimeLp T hT u), primitiveTimeLp_ae T hT u]
    with t ht hp ha hu
  calc
    primitiveTimeLp T hT (productDerivative T hT A A' u) t =
        realPrimitive T (productDerivative T hT A A' u) t := hp
    _ = extendPath T hT A t (realPrimitive T u t) :=
      (productPrimitive_eq_realPrimitive T hT A A' hA u t ht).symm
    _ = extendPath T hT A t (primitiveTimeLp T hT u t) :=
      congrArg (fun z : E => extendPath T hT A t z) hu.symm
    _ = timeMultiplier T hT A (primitiveTimeLp T hT u) t := ha.symm

/-- The actual initial trace transforms by the coefficient's initial value. -/
theorem initialTrace_productDerivative [CompleteSpace E] [CompleteSpace F]
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A' t) (Icc (0 : ℝ) T) t)
    (u : TimeLp T E) :
    initialTrace T hT (productDerivative T hT A A' u) =
      A ⟨0, le_rfl, hT⟩ (initialTrace T hT u) :=
  terminalPrimitive_productDerivative T hT A A' hA u ⟨0, le_rfl, hT⟩

/-- A uniform bound on the actual derivative in terms of the coefficient and
its derivative; the time primitive retains its sharp square-root bound. -/
theorem productDerivative_norm_le (u : TimeLp T E) :
    ‖productDerivative T hT A A' u‖ ≤
      (‖A'‖ * Real.sqrt (T^2/2) + ‖A‖) * ‖u‖ := by
  have hp : ‖primitiveTimeLp T hT u‖ ≤ Real.sqrt (T^2/2) * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact primitiveTimeLp_norm_sq_le T hT u
  change ‖timeMultiplier T hT A' (primitiveTimeLp T hT u) + timeMultiplier T hT A u‖ ≤ _
  calc
    _ ≤ ‖timeMultiplier T hT A' (primitiveTimeLp T hT u)‖ + ‖timeMultiplier T hT A u‖ :=
      norm_add_le _ _
    _ ≤ ‖A'‖ * ‖primitiveTimeLp T hT u‖ + ‖A‖ * ‖u‖ :=
      add_le_add (timeApply_bound T hT A' _) (timeApply_bound T hT A u)
    _ ≤ ‖A'‖ * (Real.sqrt (T^2/2) * ‖u‖) + ‖A‖ * ‖u‖ := by
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg A')
      exact hp
    _ = _ := by ring

end EulerTimeH1OperatorProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Pointwise time differentiation of actual matrix fields yields differentiation
of their L² multiplication operators. The bridge is proved by evaluating the
Bochner fundamental theorem of calculus, not by assuming operator derivatives.
-/

noncomputable section

namespace EulerMeanCoefficients

open MeasureTheory InnerProductSpace Set EulerSmoothLimit EulerMeanSolenoidal EulerVolterraConvolution
open scoped BoundedContinuousFunction

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance

def operatorPath (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) :
    C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) :=
  ⟨fun t => multiplierMap (A t), multiplierMap.continuous.comp A.continuous⟩

theorem field_integral_eq_sub (T : ℝ) (hT : 0 ≤ T)
    (A A' : C(Icc (0 : ℝ) T, Field))
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
      HasDerivWithinAt (fun s => extendPath (Y := Field) T hT A s x)
        (extendPath (Y := Field) T hT A' t x) (Icc (0 : ℝ) T) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..t, extendPath (Y := Field) T hT A' s) =
      extendPath (Y := Field) T hT A t - extendPath (Y := Field) T hT A 0 := by
  apply BoundedContinuousFunction.ext
  intro x
  let ev : Field →L[ℝ] (Space →L[ℝ] Space) := BoundedContinuousFunction.evalCLM ℝ x
  have hcA := ev.continuous.comp (extendPath_continuous (Y := Field) T hT A)
  have hcA' := ev.continuous.comp (extendPath_continuous (Y := Field) T hT A')
  calc
    (∫ s in (0 : ℝ)..t, extendPath (Y := Field) T hT A' s) x =
        ∫ s in (0 : ℝ)..t, extendPath (Y := Field) T hT A' s x := by
      change ev (∫ s in (0 : ℝ)..t, extendPath (Y := Field) T hT A' s) =
        ∫ s in (0 : ℝ)..t, ev (extendPath (Y := Field) T hT A' s)
      exact (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) (E := Field)
        (F := Space →L[ℝ] Space) (μ := volume) ev
        ((extendPath_continuous (Y := Field) T hT A').intervalIntegrable 0 t)).symm
    _ = extendPath (Y := Field) T hT A t x - extendPath (Y := Field) T hT A 0 x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcA.continuousOn
        ?_ (hcA'.intervalIntegrable 0 t)
      intro s hs
      have hsT : s < T := hs.2.trans_le ht.2
      exact (hpoint s ⟨hs.1.le, hsT.le⟩ x).hasDerivAt (Icc_mem_nhds hs.1 hsT)

/-- Pointwise matrix derivatives and sup-norm continuity of the derivative are sufficient. -/
theorem field_hasDerivWithinAt (T : ℝ) (hT : 0 ≤ T)
    (A A' : C(Icc (0 : ℝ) T, Field))
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
      HasDerivWithinAt (fun s => extendPath (Y := Field) T hT A s x)
        (extendPath (Y := Field) T hT A' t x) (Icc (0 : ℝ) T) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath (Y := Field) T hT A) (extendPath (Y := Field) T hT A' t) (Icc (0 : ℝ) T) t := by
  have hc := extendPath_continuous (Y := Field) T hT A'
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply (hd.const_add (extendPath (Y := Field) T hT A 0)).hasDerivWithinAt.congr_of_mem ?_ ht
  intro s hs
  rw [field_integral_eq_sub T hT A A' hpoint s hs]
  abel

/-- The operator-valued derivative used by the mean solver follows from the matrix-field derivative. -/
theorem operatorPath_hasDerivWithinAt (T : ℝ) (hT : 0 ≤ T)
    (A A' : C(Icc (0 : ℝ) T, Field))
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
      HasDerivWithinAt (fun s => extendPath (Y := Field) T hT A s x)
        (extendPath (Y := Field) T hT A' t x) (Icc (0 : ℝ) T) t) :
    ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT (operatorPath T A)) (operatorPath T A' t)
        (Icc (0 : ℝ) T) t := by
  intro t
  have hlinear : HasFDerivAt (fun A : Field => multiplierMap A) multiplierMap
      (extendPath (Y := Field) T hT A t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Field) (F := L2 →L[ℝ] L2) multiplierMap
  have hfield := field_hasDerivWithinAt T hT A A' hpoint t t.property
  have hd : HasDerivWithinAt (fun s => multiplierMap (extendPath (Y := Field) T hT A s))
      (multiplierMap (extendPath (Y := Field) T hT A' t)) (Icc (0 : ℝ) T) t :=
    hlinear.comp_hasDerivWithinAt (t : ℝ) hfield
  change HasDerivWithinAt (fun s => multiplierMap (A (projIcc 0 T hT s)))
    (multiplierMap (A' t)) (Icc (0 : ℝ) T) t
  change HasDerivWithinAt (fun s => multiplierMap (A (projIcc 0 T hT s)))
    (multiplierMap (A' (projIcc 0 T hT t))) (Icc (0 : ℝ) T) t at hd
  rwa [projIcc_of_mem hT t.property] at hd

theorem operatorPath_inverse (T : ℝ) (A B : C(Icc (0 : ℝ) T, Field))
    (hAB : ∀ t x v, A t x (B t x v) = v) :
    ∀ t (u : L2), operatorPath T A t (operatorPath T B t u) = u := by
  intro t u
  exact multiplier_inverse (A t) (B t) (hAB t) u

theorem operatorPath_quadratic_upper (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) (K : ℝ)
    (hA : ∀ t x v, ⟪A t x v, v⟫_ℝ ≤ K * ‖v‖^2) :
    ∀ t (u : L2), ⟪operatorPath T A t u, u⟫_ℝ ≤ K * ‖u‖^2 := by
  intro t u
  exact multiplier_quadratic_upper (A t) K (hA t) u

end EulerMeanCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Spatial translation calculus for coefficients uniformly on a compact time interval. -/

noncomputable section

namespace EulerMeanCoefficients

open MeasureTheory InnerProductSpace EulerSmoothLimit Set Filter
open scoped ContDiff BoundedContinuousFunction Topology

section Paths

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (Space →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ V) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ (Space →L[ℝ] V)) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ (Space →L[ℝ] V)) := inferInstance

def translateCoefficientPath (A : C(K, Space →ᵇ V)) (a : Space) : C(K, Space →ᵇ V) :=
  (BoundedContinuousFunction.compContinuousCLM V ℝ
    ⟨fun x : Space => x+a, continuous_id.add continuous_const⟩).compLeftContinuous ℝ K A

omit [CompactSpace K] in
@[simp] theorem translateCoefficientPath_apply (A : C(K, Space →ᵇ V)) (a : Space) (t : K) :
    translateCoefficientPath A a t = translated (A t) a := rfl

def pathDirection (DA : C(K, Space →ᵇ (Space →L[ℝ] V))) (a : Space) : C(K, Space →ᵇ V) :=
  ⟨fun t => fieldDerivativeMap (DA t) a,
    ((derivativeBundling (V := V)).continuous.comp DA.continuous).clm_apply continuous_const⟩

omit [CompactSpace K] in
@[simp] theorem pathDirection_apply (DA : C(K, Space →ᵇ (Space →L[ℝ] V)))
    (a : Space) (t : K) (x : Space) : pathDirection DA a t x = DA t x a := rfl

theorem pathDirection_norm_le (DA : C(K, Space →ᵇ (Space →L[ℝ] V))) (a : Space) :
    ‖pathDirection DA a‖ ≤ ‖DA‖ * ‖a‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro t
  exact (fieldDirection_norm_le (DA t) a).trans
    (mul_le_mul_of_nonneg_right (DA.norm_coe_le_norm t) (norm_nonneg a))

def pathDerivativeLinear (DA : C(K, Space →ᵇ (Space →L[ℝ] V))) :
    Space →ₗ[ℝ] C(K, Space →ᵇ V) where
  toFun := pathDirection DA
  map_add' a b := by ext t x; exact (DA t x).map_add a b
  map_smul' c a := by ext t x; exact (DA t x).map_smul c a

def pathDerivativeMap (DA : C(K, Space →ᵇ (Space →L[ℝ] V))) :
    Space →L[ℝ] C(K, Space →ᵇ V) where
  toLinearMap := pathDerivativeLinear DA
  cont := AddMonoidHomClass.continuous_of_bound (pathDerivativeLinear DA) ‖DA‖
    (pathDirection_norm_le DA)

@[simp] theorem pathDerivativeMap_apply (DA : C(K, Space →ᵇ (Space →L[ℝ] V)))
    (a : Space) (t : K) (x : Space) : pathDerivativeMap DA a t x = DA t x a := rfl

theorem pathDerivativeMap_norm_le (DA : C(K, Space →ᵇ (Space →L[ℝ] V))) :
    ‖pathDerivativeMap DA‖ ≤ ‖DA‖ :=
  (pathDerivativeMap DA).opNorm_le_bound (norm_nonneg DA) (pathDirection_norm_le DA)

def pathDerivativeBundlingLinear : C(K, Space →ᵇ (Space →L[ℝ] V)) →ₗ[ℝ]
    (Space →L[ℝ] C(K, Space →ᵇ V)) where
  toFun := pathDerivativeMap
  map_add' A B := by ext v t x; rfl
  map_smul' c A := by ext v t x; rfl

def pathDerivativeBundling : C(K, Space →ᵇ (Space →L[ℝ] V)) →L[ℝ]
    (Space →L[ℝ] C(K, Space →ᵇ V)) where
  toLinearMap := pathDerivativeBundlingLinear
  cont := AddMonoidHomClass.continuous_of_bound (pathDerivativeBundlingLinear (K := K) (V := V)) 1
    (fun (A : C(K, Space →ᵇ (Space →L[ℝ] V))) => by
    change ‖pathDerivativeMap A‖ ≤ 1 * ‖A‖
    simpa only [one_mul] using pathDerivativeMap_norm_le A)

theorem translateCoefficientPath_taylor (A : C(K, Space →ᵇ V))
    (DA : C(K, Space →ᵇ (Space →L[ℝ] V)))
    (hA : ∀ t, ContDiff ℝ ∞ (A t : Space → V))
    (hDA : ∀ t x, DA t x = fderiv ℝ (A t : Space → V) x)
    (M : ℝ) (hM : 0 ≤ M)
    (h₂ : ∀ t x, ‖fderiv ℝ (fderiv ℝ (A t : Space → V)) x‖ ≤ M) (a b : Space) :
    ‖translateCoefficientPath A b - translateCoefficientPath A a -
      pathDerivativeMap (translateCoefficientPath DA a) (b-a)‖ ≤ M * ‖b-a‖^2 := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hM (sq_nonneg _))).2
  intro t
  exact translated_taylor_bound (A t) (DA t) (hA t) (hDA t) M hM (h₂ t) a b

/-- Actual spatial differentiation holds in the uniform time-path norm. -/
theorem translateCoefficientPath_hasFDerivAt (A : C(K, Space →ᵇ V))
    (DA : C(K, Space →ᵇ (Space →L[ℝ] V)))
    (hA : ∀ t, ContDiff ℝ ∞ (A t : Space → V))
    (hDA : ∀ t x, DA t x = fderiv ℝ (A t : Space → V) x)
    (M : ℝ) (hM : 0 ≤ M)
    (h₂ : ∀ t x, ‖fderiv ℝ (fderiv ℝ (A t : Space → V)) x‖ ≤ M) (a : Space) :
    HasFDerivAt (translateCoefficientPath A)
      (pathDerivativeMap (translateCoefficientPath DA a)) a := by
  apply hasFDerivAt_iff_tendsto.mpr
  apply squeeze_zero (fun b => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (g := fun b : Space => M * ‖b-a‖)
  · intro b
    calc
      _ ≤ ‖b-a‖⁻¹ * (M * ‖b-a‖^2) := mul_le_mul_of_nonneg_left
        (translateCoefficientPath_taylor A DA hA hDA M hM h₂ a b)
          (inv_nonneg.mpr (norm_nonneg _))
      _ = M * ‖b-a‖ := by
        by_cases h : ‖b-a‖ = 0
        · simp only [h, inv_zero, zero_mul, mul_zero]
        · field_simp
  · have hc : Continuous (fun b : Space => M * ‖b-a‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto a

end Paths

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance

abbrev translatedPath (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) (a : Space) :
    C(Icc (0 : ℝ) T, Field) := translateCoefficientPath A a

@[simp] theorem translatedPath_apply (T : ℝ) (A : C(Icc (0 : ℝ) T, Field))
    (a : Space) (t : Icc (0 : ℝ) T) (x : Space) : translatedPath T A a t x = A t (x+a) := rfl

end EulerMeanCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual spatial translations between supported L² spaces

Translation is the genuine measure-preserving action on ordinary R³ L².
A compact support inside an open set has a translation neighborhood in
which the translated data lie in one fixed larger supported space. This
margin is qualitative and does not occur in any operator-norm constant.
-/

noncomputable section


namespace EulerLpSupportedTranslation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpSupportedSubspace
  EulerLpSupportedMultiplier EulerLpTranslation
open scoped BoundedContinuousFunction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The exact support set of a translated field. -/
def shiftedSet (a : Space) (S : Set Space) : Set Space := {x | x+a ∈ S}

/-- Translated supports remain measurable. -/
theorem shiftedSet_measurable (a : Space) (S : Set Space) (hS : MeasurableSet S) :
    MeasurableSet (shiftedSet a S) := hS.preimage (measurable_id.add measurable_const)

/-- Translation carries an actual supported L² field into its translated support set. -/
theorem translation_mem (a : Space) (S Ω : Set Space) (hS : MeasurableSet S) (hΩ : MeasurableSet Ω)
    (hsub : shiftedSet a S ⊆ Ω) (u : supportedSpace (V := V) volume S hS) :
    translation a (u : L2Space V) ∈ supportedSpace volume Ω hΩ := by
  apply (mem_supportedSpace_ae volume Ω hΩ _).2
  have hu := (mem_supportedSpace_ae volume S hS (u : L2Space V)).1 u.property
  filter_upwards [translation_ae a (u : L2Space V),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae hu]
    with x hx hout hnot
  rw [hx]
  apply hout
  intro hs
  exact hnot (hsub hs)

/-- Actual isometric translation into a fixed larger supported space. -/
def intoLarger (a : Space) (S Ω : Set Space) (hS : MeasurableSet S) (hΩ : MeasurableSet Ω)
    (hsub : shiftedSet a S ⊆ Ω) :
    supportedSpace (V := V) volume S hS →ₗᵢ[ℝ] supportedSpace (V := V) volume Ω hΩ where
  toLinearMap := ((translation (V := V) a).toLinearMap.comp (supportedSpace volume S hS).subtype).codRestrict
    (supportedSpace volume Ω hΩ) (translation_mem a S Ω hS hΩ hsub)
  norm_map' := fun u => (translation a).norm_map (u : L2Space V)

@[simp] theorem intoLarger_coe (a : Space) (S Ω : Set Space) (hS : MeasurableSet S) (hΩ : MeasurableSet Ω)
    (hsub : shiftedSet a S ⊆ Ω) (u : supportedSpace (V := V) volume S hS) :
    (intoLarger a S Ω hS hΩ hsub u : L2Space V) = translation a (u : L2Space V) := rfl

/-- The translated coefficient is the literal original field at `x+a`. -/
def translatedField (A : Field (α := Space) (V := V)) (a : Space) : Field (α := Space) (V := V) :=
  EulerMeanCoefficients.translated A a

/-- Actual coefficient multiplication intertwines the support-changing translation. -/
theorem operator_intertwines (a : Space) (S Ω : Set Space) (hS : MeasurableSet S) (hΩ : MeasurableSet Ω)
    (hsub : shiftedSet a S ⊆ Ω) (A : Field (α := Space) (V := V))
    (u : supportedSpace (V := V) volume S hS) :
    operator volume Ω hΩ (translatedField A a) (intoLarger a S Ω hS hΩ hsub u) =
      intoLarger a S Ω hS hΩ hsub (operator volume S hS A u) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [full_ae volume (translatedField A a) (translation a (u : L2Space V)),
    translation_ae a (u : L2Space V), translation_ae a (full volume A (u : L2Space V)),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
      (full_ae volume A (u : L2Space V))] with x hl hu hr ha
  change (full volume (translatedField A a) (translation a (u : L2Space V))) x =
    (translation a (full volume A (u : L2Space V))) x
  rw [hl, hu, hr, ha]
  rfl

/-- Compactly supported data have a qualitative translation neighborhood
inside any prescribed larger open support region. -/
theorem compact_support_translation_margin (K Ω : Set Space) (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hsub : K ⊆ Ω) : ∃ δ : ℝ, 0 < δ ∧ ∀ a : Space, ‖a‖ < δ → shiftedSet a K ⊆ Ω := by
  obtain ⟨δ,hδ,hinside⟩ := hK.exists_thickening_subset_open hΩ hsub
  refine ⟨δ,hδ,?_⟩
  intro a ha x hx
  apply hinside
  apply Metric.mem_thickening_iff.2
  refine ⟨x+a,hx,?_⟩
  simpa [dist_eq_norm, sub_add_eq_sub_sub] using ha

end EulerLpSupportedTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual mixed spatial/angular translations on the cylinder

The parameter is the real covering space R³×R. Its action on ordinary
L²(R³×AddCircle) is the genuine measure-preserving translation, for arbitrary
Hilbert-valued fields. A spatial support condition is preserved under the
same qualitative margin as before; angular translation costs no margin.
-/

noncomputable section

namespace EulerLpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap EulerLiftedGradientSpace EulerSmoothLimit
  EulerLpSupportedSubspace
open scoped Topology BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]

abbrev CylinderL2 (V : Type*) [NormedAddCommGroup V] := Lp V 2 (liftMeasure period)

section Translation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual translation by a real covering-space parameter. -/
def translate (a : LiftTangent) : CylinderL2 period V →ₗᵢ[ℝ] CylinderL2 period V :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : LiftDomain period => x+coveringMap period a)
    (measurePreserving_translation period (coveringMap period a))

theorem translate_ae (a : LiftTangent) (u : CylinderL2 period V) :
    translate period a u =ᵐ[liftMeasure period] fun x => u (x+coveringMap period a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_translation period (coveringMap period a))

@[simp] theorem translate_zero (u : CylinderL2 period V) : translate period 0 u = u := by
  apply Lp.ext
  filter_upwards [translate_ae period 0 u] with x hx
  simpa only [coveringMap, Prod.fst_zero, Prod.snd_zero, AddCircle.coe_zero, Prod.mk_zero_zero, add_zero] using hx

omit [Fact (0 < period)] in
theorem coveringMap_add (a b : LiftTangent) :
    coveringMap period (a+b) = coveringMap period a+coveringMap period b := by
  apply Prod.ext
  · rfl
  · simp only [coveringMap, Prod.snd_add, QuotientAddGroup.mk_add]

theorem translate_add (a b : LiftTangent) (u : CylinderL2 period V) :
    translate period a (translate period b u) = translate period (a+b) u := by
  apply Lp.ext
  filter_upwards [translate_ae period a (translate period b u), translate_ae period (a+b) u,
    (measurePreserving_translation period (coveringMap period a)).quasiMeasurePreserving.ae
      (translate_ae period b u)] with x ha hab hb
  rw [ha,hb,hab,coveringMap_add,add_assoc]

/-- This is an actual strongly continuous action on the full cylinder L². -/
theorem translate_continuous (u : CylinderL2 period V) :
    Continuous (fun a : LiftTangent => translate period a u) := by
  let g : LiftTangent → C(LiftDomain period,LiftDomain period) := fun a =>
    ⟨fun x => x+coveringMap period a, continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.add ((coveringMap_isOpenQuotient period).continuous.comp continuous_fst))
  exact continuous_const.compMeasurePreservingLp hg
    (fun a => measurePreserving_translation period (coveringMap period a)) (by norm_num)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The same mixed translation on actual continuous time paths. -/
def pathTranslate (a : LiftTangent) : C(K,CylinderL2 period V) →L[ℝ] C(K,CylinderL2 period V) :=
  (translate period a).toContinuousLinearMap.compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem pathTranslate_apply (a : LiftTangent) (u : C(K,CylinderL2 period V)) (t : K) :
    pathTranslate period a u t = translate period a (u t) := rfl

theorem pathTranslate_norm (a : LiftTangent) : ‖pathTranslate (K := K) (V := V) period a‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).2
  intro t
  change ‖translate period a (u t)‖ ≤ ‖u‖
  rw [LinearIsometry.norm_map]
  exact u.norm_coe_le_norm t

end Translation

section Fields

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An angle-independent coefficient on the actual cylinder. -/
def fieldLift : (Space →ᵇ W) →L[ℝ] (LiftDomain period →ᵇ W) :=
  BoundedContinuousFunction.compContinuousCLM W ℝ ⟨Prod.fst,continuous_fst⟩

omit [Fact (0 < period)] in
@[simp] theorem fieldLift_apply (A : Space →ᵇ W) (x : LiftDomain period) :
    fieldLift period A x = A x.1 := rfl

omit [Fact (0 < period)] in
theorem fieldLift_norm : ‖fieldLift (W := W) period‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).2
  intro x
  exact A.norm_coe_le_norm x.1

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The bounded linear lift of an entire coefficient time path. -/
def fieldPathLift : C(K,Space →ᵇ W) →L[ℝ] C(K,LiftDomain period →ᵇ W) :=
  (fieldLift period).compLeftContinuous ℝ K

omit [CompactSpace K] [Fact (0 < period)] in
@[simp] theorem fieldPathLift_apply (A : C(K,Space →ᵇ W)) (t : K) (x : LiftDomain period) :
    fieldPathLift period A t x = A t x.1 := rfl

omit [Fact (0 < period)] in
theorem fieldPathLift_norm : ‖fieldPathLift (K := K) (W := W) period‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).2
  intro x
  exact ((A t).norm_coe_le_norm x.1).trans (A.norm_coe_le_norm t)

end Fields

/-- Support in a set of spatial labels, with arbitrary angular coordinate. -/
def spatialSet (S : Set Space) : Set (LiftDomain period) := Prod.fst ⁻¹' S

omit [Fact (0 < period)] in
theorem spatialSet_measurable (S : Set Space) (hS : MeasurableSet S) :
    MeasurableSet (spatialSet period S) := hS.preimage measurable_fst

section Supported

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The mixed translated field lies in the spatially enlarged supporting set. -/
theorem translate_mem (a : LiftTangent) (S Ω : Set Space) (hS : MeasurableSet S) (hΩ : MeasurableSet Ω)
    (hsub : EulerLpSupportedTranslation.shiftedSet a.1 S ⊆ Ω)
    (u : supportedSpace (V := V) (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)) :
    translate period a (u : CylinderL2 period V) ∈
      supportedSpace (liftMeasure period) (spatialSet period Ω) (spatialSet_measurable period Ω hΩ) := by
  apply (mem_supportedSpace_ae _ _ _ _).2
  have hu := (mem_supportedSpace_ae _ _ _ (u : CylinderL2 period V)).1 u.property
  filter_upwards [translate_ae period a (u : CylinderL2 period V),
    (measurePreserving_translation period (coveringMap period a)).quasiMeasurePreserving.ae hu]
      with x hx hout hnot
  rw [hx]
  apply hout
  intro hs
  exact hnot (hsub hs)

/-- Actual isometric mixed translation into a fixed spatial support region. -/
def intoLarger (a : LiftTangent) (S Ω : Set Space) (hS : MeasurableSet S) (hΩ : MeasurableSet Ω)
    (hsub : EulerLpSupportedTranslation.shiftedSet a.1 S ⊆ Ω) :
    supportedSpace (V := V) (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS) →ₗᵢ[ℝ]
      supportedSpace (V := V) (liftMeasure period) (spatialSet period Ω) (spatialSet_measurable period Ω hΩ) where
  toLinearMap := ((translate (V := V) period a).toLinearMap.comp
    (supportedSpace (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)).subtype).codRestrict
      (supportedSpace (liftMeasure period) (spatialSet period Ω) (spatialSet_measurable period Ω hΩ))
      (translate_mem period a S Ω hS hΩ hsub)
  norm_map' := fun u => (translate period a).norm_map (u : CylinderL2 period V)

end Supported

/-- Angular displacement costs no support margin; the spatial margin is purely qualitative. -/
theorem compact_support_mixed_margin (S Ω : Set Space) (hS : IsCompact S) (hΩ : IsOpen Ω) (hsub : S ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : LiftTangent, ‖a‖ < δ → EulerLpSupportedTranslation.shiftedSet a.1 S ⊆ Ω := by
  obtain ⟨δ,hδ,hm⟩ := EulerLpSupportedTranslation.compact_support_translation_margin S Ω hS hΩ hsub
  exact ⟨δ,hδ,fun a ha => hm a.1 ((norm_fst_le a).trans_lt ha)⟩

end EulerLpCylinderTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The constructed Hilbert operator for the transverse displacement form

The time primitive will be substituted for `J` in `TransverseVariationalInverse`.
This file constructs, rather than assumes, the inverse of the actual operator
`I - J* H J`.  Its coercivity follows from the potential upper bound and the
primitive estimate.  No inverse, solution, or weak equation is an input.
-/

noncomputable section

namespace EulerTransverseVariationalInverse

open InnerProductSpace ContinuousLinearMap EulerCoerciveProjection

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The operator representing the kinetic form minus the actual potential form. -/
def dirichletOperator (J : V →L[ℝ] W) (H : W →L[ℝ] W) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - J.adjoint.comp (H.comp J)

/-- This is precisely the displacement variational form. -/
theorem dirichletOperator_inner (J : V →L[ℝ] W) (H : W →L[ℝ] W) (u v : V) :
    ⟪dirichletOperator J H u, v⟫_ℝ = ⟪u, v⟫_ℝ - ⟪H (J u), J v⟫_ℝ := by
  simp only [dirichletOperator, sub_apply, id_apply, comp_apply,
    inner_sub_left, adjoint_inner_left]

/-- The primitive estimate and the one-sided potential bound prove coercivity. -/
theorem dirichletOperator_coercive (J : V →L[ℝ] W) (H : W →L[ℝ] W)
    (L K : ℝ) (hK : 0 ≤ K)
    (hJ : ∀ u, ‖J u‖ ^ 2 ≤ L * ‖u‖ ^ 2)
    (hH : ∀ w, ⟪H w, w⟫_ℝ ≤ K * ‖w‖ ^ 2)
    (hsmall : K * L ≤ 1 / 2) (u : V) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ⟪dirichletOperator J H u, u⟫_ℝ := by
  rw [dirichletOperator_inner, real_inner_self_eq_norm_sq]
  have hj := mul_le_mul_of_nonneg_left (hJ u) hK
  have hs := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖u‖)
  nlinarith only [hH (J u), hj, hs]

/-- The actual forcing-to-derivative solution map constructed by Lax--Milgram. -/
def dirichletSolver (J : V →L[ℝ] W) (H : W →L[ℝ] W)
    (L K : ℝ) (hK : 0 ≤ K)
    (hJ : ∀ u, ‖J u‖ ^ 2 ≤ L * ‖u‖ ^ 2)
    (hH : ∀ w, ⟪H w, w⟫_ℝ ≤ K * ‖w‖ ^ 2)
    (hsmall : K * L ≤ 1 / 2) : W →L[ℝ] V :=
  (coerciveInverse (dirichletOperator J H) (1 / 2) (by norm_num)
    (dirichletOperator_coercive J H L K hK hJ hH hsmall)).comp (-J.adjoint)

/-- The constructed solution obeys the actual weak displacement equation. -/
theorem dirichletSolver_weak (J : V →L[ℝ] W) (H : W →L[ℝ] W)
    (L K : ℝ) (hK : 0 ≤ K)
    (hJ : ∀ u, ‖J u‖ ^ 2 ≤ L * ‖u‖ ^ 2)
    (hH : ∀ w, ⟪H w, w⟫_ℝ ≤ K * ‖w‖ ^ 2)
    (hsmall : K * L ≤ 1 / 2) (f : W) (v : V) :
    let u := dirichletSolver J H L K hK hJ hH hsmall f
    ⟪u, v⟫_ℝ - ⟪H (J u), J v⟫_ℝ = -⟪f, J v⟫_ℝ := by
  dsimp only
  rw [← dirichletOperator_inner]
  change ⟪dirichletOperator J H
    (coerciveInverse (dirichletOperator J H) (1 / 2) (by norm_num)
      (dirichletOperator_coercive J H L K hK hJ hH hsmall) (-J.adjoint f)), v⟫_ℝ = _
  rw [operator_inverse_apply, inner_neg_left, adjoint_inner_left]

/-- No other derivative in the same Hilbert displacement space solves this form. -/
theorem dirichletSolver_unique (J : V →L[ℝ] W) (H : W →L[ℝ] W)
    (L K : ℝ) (hK : 0 ≤ K)
    (hJ : ∀ u, ‖J u‖ ^ 2 ≤ L * ‖u‖ ^ 2)
    (hH : ∀ w, ⟪H w, w⟫_ℝ ≤ K * ‖w‖ ^ 2)
    (hsmall : K * L ≤ 1 / 2) (f : W) (u : V)
    (hu : ∀ v, ⟪u, v⟫_ℝ - ⟪H (J u), J v⟫_ℝ = -⟪f, J v⟫_ℝ) :
    u = dirichletSolver J H L K hK hJ hH hsmall f := by
  apply (coerciveEquiv (dirichletOperator J H) (1 / 2) (by norm_num)
    (dirichletOperator_coercive J H L K hK hJ hH hsmall)).injective
  simp only [coerciveEquiv_apply]
  apply ext_inner_right ℝ
  intro v
  rw [dirichletOperator_inner, hu, dirichletOperator_inner,
    dirichletSolver_weak]

/-- Quantitative boundedness of the genuinely constructed solution map. -/
theorem dirichletSolver_norm (J : V →L[ℝ] W) (H : W →L[ℝ] W)
    (L K : ℝ) (hK : 0 ≤ K)
    (hJ : ∀ u, ‖J u‖ ^ 2 ≤ L * ‖u‖ ^ 2)
    (hH : ∀ w, ⟪H w, w⟫_ℝ ≤ K * ‖w‖ ^ 2)
    (hsmall : K * L ≤ 1 / 2) (f : W) :
    ‖dirichletSolver J H L K hK hJ hH hsmall f‖ ≤ 2 * ‖J‖ * ‖f‖ := by
  have hi := coerciveInverse_apply_norm_le (dirichletOperator J H) (1 / 2)
    (by norm_num) (dirichletOperator_coercive J H L K hK hJ hH hsmall)
    (-J.adjoint f)
  change ‖dirichletSolver J H L K hK hJ hH hsmall f‖ ≤ _ at hi
  have ha := J.adjoint.le_opNorm f
  simp only [norm_neg, inv_div, div_one, LinearIsometryEquiv.norm_map] at hi ha
  calc
    ‖dirichletSolver J H L K hK hJ hH hsmall f‖ ≤ 2 * ‖J.adjoint f‖ := hi
    _ ≤ 2 * (‖J‖ * ‖f‖) := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = 2 * ‖J‖ * ‖f‖ := by ring

/-- Existence and uniqueness, as conclusions from coefficient and primitive bounds. -/
theorem existsUnique_dirichlet_solution (J : V →L[ℝ] W) (H : W →L[ℝ] W)
    (L K : ℝ) (hK : 0 ≤ K)
    (hJ : ∀ u, ‖J u‖ ^ 2 ≤ L * ‖u‖ ^ 2)
    (hH : ∀ w, ⟪H w, w⟫_ℝ ≤ K * ‖w‖ ^ 2)
    (hsmall : K * L ≤ 1 / 2) (f : W) :
    ∃! u : V, ∀ v, ⟪u, v⟫_ℝ - ⟪H (J u), J v⟫_ℝ = -⟪f, J v⟫_ℝ := by
  exact ⟨dirichletSolver J H L K hK hJ hH hsmall f,
    dirichletSolver_weak J H L K hK hJ hH hsmall f,
    fun u hu => dirichletSolver_unique J H L K hK hJ hH hsmall f u hu⟩

open MeasureTheory Set EulerTimeLp EulerVolterraConvolution

omit [CompleteSpace W] in
/-- A pointwise upper bound on the given time-dependent Hessian gives the actual
Bochner-space quadratic-form upper bound. -/
theorem timeMultiplier_quadratic_upper (T : ℝ) (hT : 0 ≤ T)
    (H : C(Icc (0 : ℝ) T, W →L[ℝ] W)) (K : ℝ)
    (hH : ∀ t w, ⟪H t w, w⟫_ℝ ≤ K * ‖w‖ ^ 2) (u : TimeLp T W) :
    ⟪timeMultiplier T hT H u, u⟫_ℝ ≤ K * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner (timeMultiplier T hT H u) u)
    ((L2.integrable_inner u u).const_mul K)
  filter_upwards [timeMultiplier_ae T hT H u] with t ht
  rw [ht, real_inner_self_eq_norm_sq]
  exact hH (projIcc 0 T hT t) (u t)

end EulerTransverseVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Parameter regularity of the genuinely constructed coercive inverse

The positive lower-bound certificate may vary with the parameter and need not
be differentiable. The inverse itself is the actual operator inverse, so its
regularity depends only on the operator coefficients.
-/

noncomputable section

open scoped ContDiff

namespace EulerHilbertCoerciveParameter

open ContinuousLinearMap InnerProductSpace EulerCoerciveProjection EulerInverseRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Changing the coercivity certificate does not affect parameter regularity
of the actual inverse operator. -/
theorem contDiff_coerciveInverse_variable
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : P → E →L[ℝ] E) (c : P → ℝ) (hc : ∀ x, 0 < c x)
    (hA : ∀ x v, c x * ‖v‖^2 ≤ ⟪A x v, v⟫_ℝ)
    {n : ℕ∞ω} (hreg : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x => coerciveInverse (A x) (c x) (hc x) (hA x)) := by
  have hfun : (fun x => coerciveInverse (A x) (c x) (hc x) (hA x)) =
      fun x => (A x).inverse := by
    funext x
    exact coerciveInverse_eq_mapInverse (A x) (c x) (hc x) (hA x)
  rw [hfun, contDiff_iff_contDiffAt]
  intro x
  have he : (coerciveEquiv (A x) (c x) (hc x) (hA x) : E →L[ℝ] E) = A x := by
    ext v
    exact coerciveEquiv_apply (A x) (c x) (hc x) (hA x) v
  have hinv : ContDiffAt ℝ n ContinuousLinearMap.inverse (A x) := by
    rw [← he]
    exact contDiffAt_map_inverse (coerciveEquiv (A x) (c x) (hc x) (hA x))
  exact hinv.comp x hreg.contDiffAt

/-- The actual derivative of an inverse, even with a varying coercivity certificate. -/
theorem hasDerivAt_coerciveInverse_variable
    (A : ℝ → E →L[ℝ] E) (c : ℝ → ℝ) (hc : ∀ x, 0 < c x)
    (hA : ∀ x v, c x * ‖v‖^2 ≤ ⟪A x v, v⟫_ℝ)
    (x : ℝ) (A₁ : E →L[ℝ] E) (hder : HasDerivAt A A₁ x) :
    HasDerivAt (fun r => coerciveInverse (A r) (c r) (hc r) (hA r))
      (-(coerciveInverse (A x) (c x) (hc x) (hA x)).comp
        (A₁.comp (coerciveInverse (A x) (c x) (hc x) (hA x)))) x := by
  let u : (E →L[ℝ] E)ˣ := (coerciveEquiv (A x) (c x) (hc x) (hA x)).toUnit
  have hu : (u : E →L[ℝ] E) = A x := by
    ext v
    exact coerciveEquiv_apply (A x) (c x) (hc x) (hA x) v
  have hui : (↑u⁻¹ : E →L[ℝ] E) = coerciveInverse (A x) (c x) (hc x) (hA x) := rfl
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have hcomp := hi.comp_hasDerivAt x hder
  have hfun : (fun r => coerciveInverse (A r) (c r) (hc r) (hA r)) = Ring.inverse ∘ A := by
    funext r
    exact coerciveInverse_eq_ringInverse (A r) (c r) (hc r) (hA r)
  rw [hfun]
  simpa only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hui,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hcomp

/-- Actual forcing-to-solution regularity for a parameterized coercive solve. -/
theorem contDiff_coerciveSolution_variable
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : P → E →L[ℝ] E) (c : P → ℝ) (hc : ∀ x, 0 < c x)
    (hA : ∀ x v, c x * ‖v‖^2 ≤ ⟪A x v, v⟫_ℝ)
    (f : P → E) {n : ℕ∞ω} (hreg : ContDiff ℝ n A) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => coerciveInverse (A x) (c x) (hc x) (hA x) (f x)) :=
  (contDiff_coerciveInverse_variable A c hc hA hreg).clm_apply hf

end EulerHilbertCoerciveParameter
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual all-order estimates for a coercive inverse

At a parameter value `x`, freeze the inverse of `A x` and write
`u y = (A x)⁻¹ (f y - (A y - A x) (u y))`. The coefficient difference
vanishes at `x`, so differentiating gives a triangular estimate with no
highest-order solution term on the right. The factorial estimate below is
therefore derived from genuine derivatives of the constructed inverse.
-/

noncomputable section

open scoped ContDiff

namespace EulerHilbertCoerciveGevrey

open ContinuousLinearMap Finset InnerProductSpace EulerGevrey
  EulerCoerciveProjection EulerHilbertCoerciveParameter

section Normed

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Freezing the coefficient gives the actual triangular derivative bound. -/
theorem derivative_recurrence
    (A : P → E →L[ℝ] E) (u f : P → E)
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ y, A y (u y) = f y) (x : P)
    (I : E →L[ℝ] E) (hI : ∀ v, I (A x v) = v) (n : ℕ) :
    ‖iteratedFDeriv ℝ n u x‖ ≤ ‖I‖ *
      (‖iteratedFDeriv ℝ n f x‖ + ∑ j ∈ range n,
        (n.choose (j+1) : ℝ) * ‖iteratedFDeriv ℝ (j+1) A x‖ *
          ‖iteratedFDeriv ℝ (n-(j+1)) u x‖) := by
  let B : P → E →L[ℝ] E := fun y => A y - A x
  have hB : ContDiff ℝ ∞ B := hA.sub contDiff_const
  have hBu : ContDiff ℝ ∞ (fun y => B y (u y)) := hB.clm_apply hu
  have hfreeze : u = I ∘ (fun y => f y - B y (u y)) := by
    funext y
    dsimp [B]
    rw [sub_apply, ← heq y, sub_sub_cancel]
    exact (hI (u y)).symm
  have hzero : ‖iteratedFDeriv ℝ 0 B x‖ = 0 := by
    rw [norm_iteratedFDeriv_zero]
    simp [B]
  have hpositive (j : ℕ) :
      iteratedFDeriv ℝ (j+1) B x = iteratedFDeriv ℝ (j+1) A x := by
    change iteratedFDeriv ℝ (j+1) (A - fun _ => A x) x = _
    rw [iteratedFDeriv_sub_apply (hA.contDiffAt.of_le ENat.LEInfty.out) contDiffAt_const]
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
  have hprod := norm_iteratedFDeriv_clm_apply hB hu x (n := n) ENat.LEInfty.out
  rw [sum_range_succ'] at hprod
  simp only [hzero, mul_zero, zero_mul, add_zero, hpositive] at hprod
  have hsub : ‖iteratedFDeriv ℝ n (fun y => f y - B y (u y)) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n (fun y => B y (u y)) x‖ := by
    change ‖iteratedFDeriv ℝ n (f - fun y => B y (u y)) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le ENat.LEInfty.out)
      (hBu.contDiffAt.of_le ENat.LEInfty.out)]
    exact norm_sub_le _ _
  have hbound := I.norm_iteratedFDeriv_comp_left (x := x)
    ((hf.sub hBu).contDiffAt) (n := n) ENat.LEInfty.out
  rw [← hfreeze] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (hsub.trans (add_le_add (le_refl ‖iteratedFDeriv ℝ n f x‖) hprod)) (norm_nonneg I))

end Normed

section Hilbert

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The recurrence for the actual Lax--Milgram inverse, with its coercivity bound. -/
theorem coerciveSolution_derivative_recurrence
    (A : P → E →L[ℝ] E) (c : P → ℝ) (hc : ∀ x, 0 < c x)
    (hcoercive : ∀ x v, c x * ‖v‖^2 ≤ ⟪A x v, v⟫_ℝ)
    (f : P → E) (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (x : P) (n : ℕ) :
    ‖iteratedFDeriv ℝ n
      (fun y => coerciveInverse (A y) (c y) (hc y) (hcoercive y) (f y)) x‖ ≤
    (c x)⁻¹ * (‖iteratedFDeriv ℝ n f x‖ + ∑ j ∈ range n,
      (n.choose (j+1) : ℝ) * ‖iteratedFDeriv ℝ (j+1) A x‖ *
        ‖iteratedFDeriv ℝ (n-(j+1))
          (fun y => coerciveInverse (A y) (c y) (hc y) (hcoercive y) (f y)) x‖) := by
  let u := fun y => coerciveInverse (A y) (c y) (hc y) (hcoercive y) (f y)
  have hu : ContDiff ℝ ∞ u := contDiff_coerciveSolution_variable A c hc hcoercive f hA hf
  have hrec := derivative_recurrence A u f hA hu hf
    (fun y => operator_inverse_apply (A y) (c y) (hc y) (hcoercive y) (f y)) x
    (coerciveInverse (A x) (c x) (hc x) (hcoercive x))
    (inverse_operator_apply (A x) (c x) (hc x) (hcoercive x)) n
  exact hrec.trans (mul_le_mul_of_nonneg_right
    (coerciveInverse_norm_le (A x) (c x) (hc x) (hcoercive x)) (by positivity))

/-- A single factorial shift controls every actual derivative of the inverse solve. -/
theorem coerciveSolution_gevrey
    (A : P → E →L[ℝ] E) (c : P → ℝ) (hc : ∀ x, 0 < c x)
    (hcoercive : ∀ x v, c x * ‖v‖^2 ≤ ⟪A x v, v⟫_ℝ)
    (f : P → E) (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (M Rc R : ℝ) (hM : 1 ≤ M) (hRc : 0 ≤ Rc) (hR : 2*M*(Rc+1) ≤ R)
    (hinv : ∀ x, (c x)⁻¹ ≤ M)
    (hcoeff : ∀ j x, ‖iteratedFDeriv ℝ (j+1) A x‖ ≤
      Rc^(j+1) * ((j+1).factorial : ℝ)^2)
    (d : ℕ) (hforce : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n
      (fun y => coerciveInverse (A y) (c y) (hc y) (hcoercive y) (f y)) x‖ ≤
        majorant R (d+1) n := by
  let u := fun y => coerciveInverse (A y) (c y) (hc y) (hcoercive y) (f y)
  apply triangular_inverse_majorant M Rc R hM hRc hR d
    (fun k => ‖iteratedFDeriv ℝ k f x‖)
    (fun k => ‖iteratedFDeriv ℝ k u x‖) (fun k => hforce k x) _ n
  intro k
  have hrec := coerciveSolution_derivative_recurrence A c hc hcoercive f hA hf x k
  have hsum : (∑ j ∈ range k,
      (k.choose (j+1) : ℝ) * ‖iteratedFDeriv ℝ (j+1) A x‖ *
        ‖iteratedFDeriv ℝ (k-(j+1)) u x‖) ≤
      ∑ j ∈ range k, (k.choose (j+1) : ℝ) * Rc^(j+1) *
        ((j+1).factorial : ℝ)^2 * ‖iteratedFDeriv ℝ (k-(j+1)) u x‖ := by
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcoeff j x) (by positivity : (0 : ℝ) ≤ k.choose (j+1)))
      (norm_nonneg (iteratedFDeriv ℝ (k-(j+1)) u x))
    simpa only [mul_assoc] using h
  exact hrec.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ‖iteratedFDeriv ℝ k f x‖) hsum)
    (inv_nonneg.mpr (hc x).le)).trans
      (mul_le_mul_of_nonneg_right (hinv x) (by positivity)))

/-- Polynomial coefficient and forcing amplitudes enter only the fixed top
constant, not the derivative-order radius. -/
theorem coerciveSolution_gevrey_amplitudes
    (A : P → E →L[ℝ] E) (c : P → ℝ) (hc : ∀ x, 0 < c x)
    (hcoercive : ∀ x v, c x * ‖v‖^2 ≤ ⟪A x v, v⟫_ℝ)
    (f : P → E) (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (I C D M Rc R : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : 1 ≤ M) (hMC : I*C ≤ M) (hMD : I*D ≤ M)
    (hRc : 0 ≤ Rc) (hR : 2*M*(Rc+1) ≤ R)
    (hinv : ∀ x, (c x)⁻¹ ≤ I)
    (hcoeff : ∀ j x, ‖iteratedFDeriv ℝ (j+1) A x‖ ≤
      C * (Rc^(j+1) * ((j+1).factorial : ℝ)^2))
    (d : ℕ) (hforce : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D * majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n
      (fun y => coerciveInverse (A y) (c y) (hc y) (hcoercive y) (f y)) x‖ ≤
        majorant R (d+1) n := by
  let u := fun y => coerciveInverse (A y) (c y) (hc y) (hcoercive y) (f y)
  have hR0 : 0 ≤ R := by nlinarith
  apply triangular_inverse_majorant M Rc R hM hRc hR d
    (fun k => majorant R d k) (fun k => ‖iteratedFDeriv ℝ k u x‖) (fun _ => le_rfl) _ n
  intro k
  let S : ℝ := ∑ j ∈ range k, (k.choose (j+1) : ℝ) * Rc^(j+1) *
    ((j+1).factorial : ℝ)^2 * ‖iteratedFDeriv ℝ (k-(j+1)) u x‖
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hsum : (∑ j ∈ range k,
      (k.choose (j+1) : ℝ) * ‖iteratedFDeriv ℝ (j+1) A x‖ *
        ‖iteratedFDeriv ℝ (k-(j+1)) u x‖) ≤ C*S := by
    dsimp [S]
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcoeff j x) (by positivity : (0 : ℝ) ≤ k.choose (j+1)))
      (norm_nonneg (iteratedFDeriv ℝ (k-(j+1)) u x))
    convert h using 1
    ring
  have hrec := coerciveSolution_derivative_recurrence A c hc hcoercive f hA hf x k
  have hb : ‖iteratedFDeriv ℝ k u x‖ ≤ I * (D * majorant R d k + C*S) := by
    apply hrec.trans
    exact (mul_le_mul_of_nonneg_left (add_le_add (hforce k x) hsum)
      (inv_nonneg.mpr (hc x).le)).trans
      (mul_le_mul_of_nonneg_right (hinv x)
        (add_nonneg (mul_nonneg hD (majorant_nonneg R hR0 d k)) (mul_nonneg hC hS)))
  have ha := mul_le_mul_of_nonneg_right hMC hS
  have hf' := mul_le_mul_of_nonneg_right hMD (majorant_nonneg R hR0 d k)
  change ‖iteratedFDeriv ℝ k u x‖ ≤ M * (majorant R d k + S)
  nlinarith

end Hilbert

end EulerHilbertCoerciveGevrey
end
end EulerChunkUnit


