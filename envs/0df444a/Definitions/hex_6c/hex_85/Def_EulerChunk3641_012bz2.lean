-- Prove2me | Definitions.hex_6c.hex_85.Def_EulerChunk3641_012bz2
-- name    : EulerChunk3641_012bz2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:45:11.975381+00:00
-- url     : https://prove2.me/theorems/6c856b39-ce38-54c0-8fe1-a70f429f8a07
-- title:
--   EulerChunk3641_012bz2
-- statement:
--   EulerChunk3641_012bz2 following staged handoff handoffs/euler/012bz2/chunk_012bz2.lean (gate run149 restage of EulerChunk3641_012bz). Euler chunk 012bz2 continuing the EulerChunk3641 sequence; predecessor EulerChunk3641_012a2 is now published (job 9af0c774 PUBLISHED tid 6c88b5b6-5229-55bb-94d5-d976ec259e34, published module Definitions.Def_EulerChunk3641_012a2). The staged 012bz file imported the never-published Def_EulerChunk3641_012a; gate149 re-pointed only that import line to Def_EulerChunk3641_012a2, with the remaining imports and body byte-identical. Sandbox-validated under Lean v4.33.1 (lake build EXIT0).
-- source:
--   Local v4.33.1 port; see handoffs/euler/012bz2/chunk_012bz2.lean (gate run149).

import Definitions.hex_6c.hex_88.Def_EulerChunk3641_012a2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.MeanValue

section EulerChunkUnit

/-! Genuine directional derivatives of the localized Newtonian operator family in operator norm. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanGradientTest
  Filter
open scoped ContDiff Topology

private local instance : NormedAddCommGroup (Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (Space →L[ℝ] Space →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space →L[ℝ] ℝ) := inferInstance

@[simp] theorem Cutoff.translate_zero (χ : Cutoff) : χ.translate 0 = χ := by
  apply Cutoff.ext
  exact funext fun x => congrArg χ.field (add_zero x)

theorem cutoffCurl_differenceError (χ : Cutoff) (a : Space) (h : ℝ) :
    cutoffCurl (χ.differenceError a h) =
      h⁻¹ • (cutoffCurl (χ.translate (h • a)) - cutoffCurl χ) - cutoffCurl (χ.directional a) := by
  rw [Cutoff.differenceError, cutoffCurl_sub, Cutoff.differenceQuotient,
    cutoffCurl_scale, cutoffCurl_sub]

theorem Cutoff.exists_taylor_controls (χ : Cutoff) :
    ∃ R M₂ M₃ : ℝ, 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      tsupport χ.field ⊆ Metric.closedBall (0 : Space) R ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ χ.field) x‖ ≤ M₂) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ χ.field)) x‖ ≤ M₃) := by
  obtain ⟨R, hR⟩ := χ.compact.isBounded.subset_closedBall (0 : Space)
  have hs₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ.field)) :=
    (χ.smooth.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hs₃ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (fderiv ℝ χ.field))) :=
    hs₂.fderiv_right (m := ∞) (by simp)
  obtain ⟨M₂, h₂⟩ := ((χ.compact.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous hs₂.continuous
  obtain ⟨M₃, h₃⟩ := (((χ.compact.fderiv ℝ).fderiv ℝ).fderiv ℝ).exists_bound_of_continuous hs₃.continuous
  exact ⟨R, M₂, M₃, (norm_nonneg _).trans (h₂ 0), (norm_nonneg _).trans (h₃ 0), hR, h₂, h₃⟩

/-- Translating the actual cutoff differentiates the bounded cutoff-curl map in operator norm. -/
theorem cutoffCurl_hasDerivAt_zero (χ : Cutoff) (a : Space) :
    HasDerivAt (fun t : ℝ => cutoffCurl (χ.translate (t • a)))
      (cutoffCurl (χ.directional a)) 0 := by
  obtain ⟨R, M₂, M₃, hM₂, hM₃, hs, h₂, h₃⟩ := χ.exists_taylor_controls
  have hstep : ∀ᶠ h : ℝ in 𝓝 0, ‖h • a‖ ≤ 1 := by
    have hc : ContinuousAt (fun h : ℝ => ‖h • a‖) 0 := by fun_prop
    exact (hc.eventually (gt_mem_nhds (by simp : ‖(0 : ℝ) • a‖ < 1))).mono (fun _ hh => hh.le)
  apply (hasDerivAt_iff_tendsto_slope_zero
    (f := fun t : ℝ => cutoffCurl (χ.translate (t • a)))
    (f' := cutoffCurl (χ.directional a)) (x := 0)).mpr
  simp only [zero_add, zero_smul, Cutoff.translate_zero]
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm'
    (f := fun h : ℝ => h⁻¹ • (cutoffCurl (χ.translate (h • a)) - cutoffCurl χ) -
      cutoffCurl (χ.directional a))
    (t₀ := 𝓝[≠] (0 : ℝ))
    (a := fun h : ℝ => cutoffDifferenceConstant R M₂ M₃ * |h| * ‖a‖ ^ 2)
  · filter_upwards [self_mem_nhdsWithin, hstep.filter_mono nhdsWithin_le_nhds] with h hh hsmall
    have hne : h ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
    rw [← cutoffCurl_differenceError]
    exact (cutoffCurl_norm_le _).trans (cutoffBound_differenceError χ R M₂ M₃ hM₂ hM₃ hs h₂ h₃ a h hne hsmall)
  · have hc : Continuous (fun h : ℝ => cutoffDifferenceConstant R M₂ M₃ * |h| * ‖a‖ ^ 2) := by fun_prop
    simpa only [abs_zero, mul_zero, zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem weakPotential_differenceError (χ : Cutoff) (a : Space) (h : ℝ) :
    weakPotential (χ.differenceError a h) =
      h⁻¹ • (weakPotential (χ.translate (h • a)) - weakPotential χ) - weakPotential (χ.directional a) := by
  calc
    _ = weakPotential (χ.differenceQuotient a h) - weakPotential (χ.directional a) :=
      weakPotential_sub _ _
    _ = h⁻¹ • weakPotential ((χ.translate (h • a)).sub χ) - weakPotential (χ.directional a) :=
      congrArg (fun B : L2 →L[ℝ] homogeneousSpace => B - weakPotential (χ.directional a))
        (weakPotential_scale ((χ.translate (h • a)).sub χ) h⁻¹)
    _ = _ := congrArg (fun B : L2 →L[ℝ] homogeneousSpace => h⁻¹ • B - weakPotential (χ.directional a))
      (weakPotential_sub (χ.translate (h • a)) χ)

theorem weakPotential_operatorNorm_le (χ : Cutoff) : ‖weakPotential χ‖ ≤ cutoffBound χ := by
  change ‖(cutoffCurl χ).adjoint‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact cutoffCurl_norm_le χ

/-- The represented weak potential differentiates with the same actual cutoff derivative. -/
theorem weakPotential_hasDerivAt_zero (χ : Cutoff) (a : Space) :
    HasDerivAt (fun t : ℝ => weakPotential (χ.translate (t • a)))
      (weakPotential (χ.directional a)) 0 := by
  obtain ⟨R, M₂, M₃, hM₂, hM₃, hs, h₂, h₃⟩ := χ.exists_taylor_controls
  have hstep : ∀ᶠ h : ℝ in 𝓝 0, ‖h • a‖ ≤ 1 := by
    have hc : ContinuousAt (fun h : ℝ => ‖h • a‖) 0 := by fun_prop
    exact (hc.eventually (gt_mem_nhds (by simp : ‖(0 : ℝ) • a‖ < 1))).mono (fun _ hh => hh.le)
  apply (hasDerivAt_iff_tendsto_slope_zero
    (f := fun t : ℝ => weakPotential (χ.translate (t • a)))
    (f' := weakPotential (χ.directional a)) (x := 0)).mpr
  simp only [zero_add, zero_smul, Cutoff.translate_zero]
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm'
    (f := fun h : ℝ => h⁻¹ • (weakPotential (χ.translate (h • a)) - weakPotential χ) -
      weakPotential (χ.directional a))
    (t₀ := 𝓝[≠] (0 : ℝ))
    (a := fun h : ℝ => cutoffDifferenceConstant R M₂ M₃ * |h| * ‖a‖ ^ 2)
  · filter_upwards [self_mem_nhdsWithin, hstep.filter_mono nhdsWithin_le_nhds] with h hh hsmall
    have hne : h ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hh
    rw [← weakPotential_differenceError]
    exact (weakPotential_operatorNorm_le _).trans (cutoffBound_differenceError χ R M₂ M₃ hM₂ hM₃ hs h₂ h₃ a h hne hsmall)
  · have hc : Continuous (fun h : ℝ => cutoffDifferenceConstant R M₂ M₃ * |h| * ‖a‖ ^ 2) := by fun_prop
    simpa only [abs_zero, mul_zero, zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Both cutoff positions contribute to the actual operator-norm derivative. -/
theorem mixedBoundaryOperator_hasDerivAt_zero (χ ψ : Cutoff) (a : Space) :
    HasDerivAt (fun t : ℝ => mixedBoundaryOperator (χ.translate (t • a)) (ψ.translate (t • a)))
      (mixedBoundaryOperator (χ.directional a) ψ + mixedBoundaryOperator χ (ψ.directional a)) 0 := by
  have h := (cutoffCurl_hasDerivAt_zero χ a).clm_comp (weakPotential_hasDerivAt_zero ψ a)
  simpa only [zero_smul, Cutoff.translate_zero, mixedBoundaryOperator] using h

/-- The corresponding differential commutator has the source's duality bound. -/
theorem mixedBoundaryOperator_derivative_norm_le (χ ψ : Cutoff) (a : Space) :
    ‖mixedBoundaryOperator (χ.directional a) ψ + mixedBoundaryOperator χ (ψ.directional a)‖ ≤
      cutoffBound (χ.directional a) * cutoffBound ψ + cutoffBound χ * cutoffBound (ψ.directional a) :=
  (norm_add_le _ _).trans (add_le_add (mixedBoundaryOperator_norm_le _ _) (mixedBoundaryOperator_norm_le _ _))

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-! Full spatial-parameter smoothness of the actual localized Newtonian operators. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanGradientTest Filter
open scoped ContDiff Topology

theorem Cutoff.translate_add (χ : Cutoff) (a b : Space) :
    (χ.translate a).translate b = χ.translate (a+b) := by
  apply Cutoff.ext
  funext x
  change χ.field ((x+b)+a) = χ.field (x+(a+b))
  congr 1
  abel

theorem Cutoff.directional_translate (χ : Cutoff) (a b : Space) :
    (χ.translate b).directional a = (χ.directional a).translate b := by
  apply Cutoff.ext
  funext x
  change (fderiv ℝ (fun y => χ.field (y+b)) x) a = (fderiv ℝ χ.field (x+b)) a
  rw [fderiv_comp_add_right]

theorem Cutoff.directional_add (χ : Cutoff) (a b : Space) :
    χ.directional (a+b) = (χ.directional a).add (χ.directional b) := by
  apply Cutoff.ext
  exact funext fun x => (fderiv ℝ χ.field x).map_add a b

theorem Cutoff.directional_smul (χ : Cutoff) (c : ℝ) (a : Space) :
    χ.directional (c • a) = (χ.directional a).scale c := by
  apply Cutoff.ext
  exact funext fun x => (fderiv ℝ χ.field x).map_smul c a

section LinearCutoffOperation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative with respect to a translation parameter of an operation linear in the cutoff. -/
def cutoffDirectionalMap (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ) (χ : Cutoff) : Space →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => L (χ.directional a)
      map_add' := fun a b => by rw [Cutoff.directional_add, hadd]
      map_smul' := fun c a => by rw [Cutoff.directional_smul, hsmul]; rfl }

@[simp] theorem cutoffDirectionalMap_apply (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ) (χ : Cutoff) (a : Space) :
    cutoffDirectionalMap L hadd hsmul χ a = L (χ.directional a) := rfl

theorem cutoffOperation_differenceError (L : Cutoff → E)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ) (χ : Cutoff) (a b : Space) :
    L ((χ.translate a).differenceError (b-a) 1) =
      L (χ.translate b) - L (χ.translate a) - L ((χ.translate a).directional (b-a)) := by
  rw [Cutoff.differenceError, hsub, Cutoff.differenceQuotient, hsmul, hsub]
  simp only [inv_one, one_smul, Cutoff.translate_add, add_sub_cancel]

/-- The proved cutoff dual norm and a genuine Taylor remainder give the full Fréchet derivative. -/
theorem cutoffOperation_hasFDerivAt (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ) (χ : Cutoff) (a : Space) :
    HasFDerivAt (fun b : Space => L (χ.translate b))
      (cutoffDirectionalMap L hadd hsmul (χ.translate a)) a := by
  obtain ⟨R, M₂, M₃, hM₂, hM₃, hs, h₂, h₃⟩ := (χ.translate a).exists_taylor_controls
  have hstep : ∀ᶠ b : Space in 𝓝 a, ‖b-a‖ ≤ 1 := by
    have hc : ContinuousAt (fun b : Space => ‖b-a‖) a := by fun_prop
    exact (hc.eventually (gt_mem_nhds (by simp : ‖a-a‖ < 1))).mono (fun _ h => h.le)
  have hrem (b : Space) (hb : ‖b-a‖ ≤ 1) :
      ‖L (χ.translate b) - L (χ.translate a) -
        cutoffDirectionalMap L hadd hsmul (χ.translate a) (b-a)‖ ≤
          cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖^2 := by
    rw [cutoffDirectionalMap_apply, ← cutoffOperation_differenceError L hsmul hsub]
    have H := (hbound _).trans
      (cutoffBound_differenceError (χ.translate a) R M₂ M₃ hM₂ hM₃ hs h₂ h₃
        (b-a) 1 one_ne_zero (by simpa only [one_smul] using hb))
    simpa only [abs_one, mul_one] using H
  apply hasFDerivAt_iff_tendsto.mpr
  refine squeeze_zero' (Eventually.of_forall (fun b =>
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) ?_ ?_
      (g := fun b : Space => cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖)
  · filter_upwards [hstep] with b hb
    calc
      _ ≤ ‖b-a‖⁻¹ * (cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖^2) :=
        mul_le_mul_of_nonneg_left (hrem b hb) (inv_nonneg.mpr (norm_nonneg _))
      _ = cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖ := by
        by_cases h : ‖b-a‖ = 0
        · simp only [h, inv_zero, zero_mul, mul_zero]
        · field_simp
  · have hc : Continuous (fun b : Space => cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto a

/-- Induction differentiates the actual cutoff repeatedly, with no smoothness hypothesis on L. -/
theorem cutoffOperation_contDiff (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ) (χ : Cutoff) :
    ContDiff ℝ ∞ (fun a : Space => L (χ.translate a)) := by
  have hnat : ∀ n : ℕ, ∀ ψ : Cutoff, ContDiff ℝ n (fun a : Space => L (ψ.translate a)) := by
    intro n
    induction n with
    | zero =>
      intro ψ
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun a => (cutoffOperation_hasFDerivAt L hadd hsmul hsub hbound ψ a).continuousAt))
    | succ n ih =>
      intro ψ
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨fun a => cutoffDirectionalMap L hadd hsmul (ψ.translate a), ?_,
        fun a => cutoffOperation_hasFDerivAt L hadd hsmul hsub hbound ψ a⟩
      apply contDiff_clm_apply_iff.mpr
      intro b
      simpa only [cutoffDirectionalMap_apply, Cutoff.directional_translate] using ih (ψ.directional b)
  exact contDiff_iff_forall_nat_le.mpr (fun n _ => hnat n χ)

end LinearCutoffOperation

/-- Actual Fréchet derivative of the cutoff-curl extension. -/
theorem cutoffCurl_hasFDerivAt (χ : Cutoff) (a : Space) :
    HasFDerivAt (fun b : Space => cutoffCurl (χ.translate b))
      (cutoffDirectionalMap cutoffCurl cutoffCurl_add cutoffCurl_scale (χ.translate a)) a :=
  cutoffOperation_hasFDerivAt cutoffCurl cutoffCurl_add cutoffCurl_scale cutoffCurl_sub
    cutoffCurl_norm_le χ a

/-- Actual Fréchet derivative of the weak Newtonian potential. -/
theorem weakPotential_hasFDerivAt (χ : Cutoff) (a : Space) :
    HasFDerivAt (fun b : Space => weakPotential (χ.translate b))
      (cutoffDirectionalMap weakPotential weakPotential_add weakPotential_scale (χ.translate a)) a :=
  cutoffOperation_hasFDerivAt weakPotential weakPotential_add weakPotential_scale weakPotential_sub
    weakPotential_operatorNorm_le χ a

theorem cutoffCurl_contDiff (χ : Cutoff) :
    ContDiff ℝ ∞ (fun a : Space => cutoffCurl (χ.translate a)) :=
  cutoffOperation_contDiff cutoffCurl cutoffCurl_add cutoffCurl_scale cutoffCurl_sub
    cutoffCurl_norm_le χ

theorem weakPotential_contDiff (χ : Cutoff) :
    ContDiff ℝ ∞ (fun a : Space => weakPotential (χ.translate a)) :=
  cutoffOperation_contDiff weakPotential weakPotential_add weakPotential_scale weakPotential_sub
    weakPotential_operatorNorm_le χ

/-- Joint translation of both cutoffs is smooth in the full three-dimensional parameter. -/
theorem mixedBoundaryOperator_contDiff (χ ψ : Cutoff) :
    ContDiff ℝ ∞ (fun a : Space =>
      mixedBoundaryOperator (χ.translate a) (ψ.translate a)) :=
  (cutoffCurl_contDiff χ).clm_comp (weakPotential_contDiff ψ)

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Transport of actual H¹ derivative spaces by a moving frame

The forward map is the actual derivative of `Q(t) Jv(t)`. Its left inverse is
the actual derivative after applying the constructed Gram left inverse. This
places parameter-dependent transverse variational problems on one fixed Hilbert
space before coefficient differentiation or all-order estimates.
-/

noncomputable section

namespace EulerTimeH1FrameTransport

open Set InnerProductSpace ContinuousLinearMap MeasureTheory
  EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution
  EulerTimeH1OperatorProduct EulerTransverseVariationalInverse
  EulerTransverseGramInverse EulerTransverseGramPath
  EulerTransverseCoordinateRegularity EulerTransverseStrongEstimates

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x, c * ‖x‖^2 ≤ ‖Q t x‖^2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)

include hd in
/-- Differentiating the constructed left inverse recovers every coordinate
H¹ derivative. No initial condition is needed for this transport identity. -/
theorem coordinateDerivative_productDerivative (v : TimeLp T U) :
    coordinateDerivative T hT Q Q₁ c hc hQ (productDerivative T hT Q Q₁ v) = v := by
  apply terminalPrimitive_injective T hT
  apply ContinuousMap.ext
  intro t
  change terminalPrimitive T hT
    (productDerivative T hT (frameLeftInversePath T Q c hc hQ)
      (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
      (productDerivative T hT Q Q₁ v)) t = _
  rw [terminalPrimitive_productDerivative T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
    (frameLeftInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd),
    terminalPrimitive_productDerivative T hT Q Q₁ hd]
  exact frameLeftInverse_apply (Q t) c hc (hQ t) _

/-- A strictly positive polynomial transport cost from the inverse-frame bounds. -/
def transportCost : ℝ :=
  1 + ((2 * (c⁻¹)^2 * ‖Q‖^2 * ‖Q₁‖ + c⁻¹ * ‖Q₁‖) * T + c⁻¹ * ‖Q‖)

omit [CompleteSpace U] [CompleteSpace E] in
include hT hc in
/-- The transport cost is positive even in a degenerate zero-dimensional space. -/
theorem transportCost_pos : 0 < transportCost T Q Q₁ c := by
  unfold transportCost
  positivity

include hc hQ hd in
/-- The coordinate derivative norm is bounded by the physical derivative norm. -/
theorem norm_le_transportCost_productDerivative (v : TimeLp T U) :
    ‖v‖ ≤ transportCost T Q Q₁ c * ‖productDerivative T hT Q Q₁ v‖ := by
  calc
    ‖v‖ = ‖coordinateDerivative T hT Q Q₁ c hc hQ (productDerivative T hT Q Q₁ v)‖ := by
      rw [coordinateDerivative_productDerivative T hT Q Q₁ c hc hQ hd]
    _ ≤ ((2 * (c⁻¹)^2 * ‖Q‖^2 * ‖Q₁‖ + c⁻¹ * ‖Q₁‖) * T + c⁻¹ * ‖Q‖) *
        ‖productDerivative T hT Q Q₁ v‖ :=
      coordinateDerivative_norm T Q Q₁ c hc hQ hT _
    _ ≤ transportCost T Q Q₁ c * ‖productDerivative T hT Q Q₁ v‖ := by
      unfold transportCost
      nlinarith only [norm_nonneg (productDerivative T hT Q Q₁ v)]

include hc hQ hd in
/-- A quantitative lower bound for the transported kinetic energy. -/
theorem productDerivative_norm_sq_lower (v : TimeLp T U) :
    (transportCost T Q Q₁ c)⁻¹ ^ 2 * ‖v‖^2 ≤ ‖productDerivative T hT Q Q₁ v‖^2 := by
  have hC := transportCost_pos T hT Q Q₁ c hc
  have hn := norm_le_transportCost_productDerivative T hT Q Q₁ c hc hQ hd v
  have hdiv : ‖v‖ / transportCost T Q Q₁ c ≤ ‖productDerivative T hT Q Q₁ v‖ :=
    (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hn)
  have hs := (sq_le_sq₀ (div_nonneg (norm_nonneg v) hC.le) (norm_nonneg _)).2 hdiv
  simpa only [div_eq_mul_inv, mul_pow, mul_comm] using hs

/-- The fixed Hilbert space of coordinate derivatives with zero initial trace.
Terminal zero is already supplied by the primitive. -/
def zeroTraceDerivatives (T : ℝ) (hT : 0 ≤ T) : Submodule ℝ (TimeLp T U) :=
  LinearMap.ker (initialTrace T hT).toLinearMap

/-- The fixed zero-trace coordinate space is complete. -/
instance zeroTraceDerivatives_complete (T : ℝ) (hT : 0 ≤ T) :
    CompleteSpace (zeroTraceDerivatives (U := U) T hT) :=
  (initialTrace (E := U) T hT).isClosed_ker.completeSpace_coe

variable (m : Icc (0 : ℝ) T → E)
  (hTangent : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
  (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)

/-- Actual differentiation transports the fixed coordinate space to the
physical zero-endpoint moving-plane space. -/
def transverseForward : zeroTraceDerivatives (U := U) T hT →L[ℝ] transverseDerivatives T hT m :=
  ((productDerivative T hT Q Q₁).comp (zeroTraceDerivatives (U := U) T hT).subtypeL).codRestrict
    (transverseDerivatives T hT m) (fun v =>
      EulerTransverseMomentumRegularity.productDerivative_mem_transverse T hT Q Q₁ hd m hTangent
        (v : TimeLp T U) v.property)

/-- Applying the constructed inverse-frame derivative transports back to the
same fixed coordinate space. -/
def transverseBackward : transverseDerivatives T hT m →L[ℝ] zeroTraceDerivatives (U := U) T hT :=
  ((productDerivative T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)).comp
      (transverseDerivatives T hT m).subtypeL).codRestrict
    (zeroTraceDerivatives T hT) (fun u => by
      change initialTrace T hT (productDerivative T hT (frameLeftInversePath T Q c hc hQ)
        (frameLeftInverseDerivativePath T Q Q₁ c hc hQ) (u : TimeLp T E)) = 0
      rw [initialTrace_productDerivative T hT (frameLeftInversePath T Q c hc hQ)
        (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
        (frameLeftInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd), u.property.1, map_zero])

/-- The backward transport is the actual inverse on every fixed coordinate derivative. -/
theorem transverseBackward_forward (v : zeroTraceDerivatives (U := U) T hT) :
    transverseBackward T hT Q Q₁ c hc hQ hd m
      (transverseForward T hT Q Q₁ hd m hTangent v) = v := by
  apply Subtype.ext
  exact coordinateDerivative_productDerivative T hT Q Q₁ c hc hQ hd (v : TimeLp T U)

include hRange in
/-- The forward transport recovers every physical transverse derivative. -/
theorem transverseForward_backward (u : transverseDerivatives T hT m) :
    transverseForward T hT Q Q₁ hd m hTangent
      (transverseBackward T hT Q Q₁ c hc hQ hd m u) = u := by
  apply Subtype.ext
  exact coordinateDerivative_reconstruct T hT Q Q₁ c hc hQ hd m hRange u

/-- A proved bounded linear equivalence to a parameter-independent Hilbert space. -/
def transverseEquiv : zeroTraceDerivatives (U := U) T hT ≃L[ℝ] transverseDerivatives T hT m where
  toLinearEquiv :=
    { toFun := transverseForward T hT Q Q₁ hd m hTangent
      invFun := transverseBackward T hT Q Q₁ c hc hQ hd m
      left_inv := transverseBackward_forward T hT Q Q₁ c hc hQ hd m hTangent
      right_inv := transverseForward_backward T hT Q Q₁ c hc hQ hd m hTangent hRange
      map_add' := map_add _
      map_smul' := map_smul _ }
  continuous_toFun := (transverseForward T hT Q Q₁ hd m hTangent).continuous
  continuous_invFun := (transverseBackward T hT Q Q₁ c hc hQ hd m).continuous

end EulerTimeH1FrameTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# A fixed Hilbert derivative space for the actual mean inverse

The fixed space is `TimeLp T solenoidalSpace`: the terminal condition is built
into its primitive and the initial value is free. Forward transport differentiates
F times that primitive; backward transport uses the constructed Gram left inverse.
These maps are proved inverse, so no parameter-dependent test space is hidden
when comparing translated or differentiated coefficients.
-/

noncomputable section


namespace EulerMeanVariationalInverse

open Set InnerProductSpace ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerMeanSolenoidal EulerVolterraConvolution EulerTimeH1OperatorProduct
  EulerTimeH1FrameTransport EulerTransverseGramPath EulerTransverseCoordinateRegularity
  EulerTransverseStrongEstimates

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)

/-- Actual bounded derivative transport back to the fixed solenoidal Hilbert space. -/
def meanBackward : meanDerivatives T hT FInv →L[ℝ] TimeLp T solenoidalSpace :=
  (productDerivative T hT
    (frameLeftInversePath T (solenoidalFrame T F) (meanFrameCoercivity T FInv)
      (meanFrameCoercivity_pos T FInv) (solenoidalFrame_lower T FInv F hInv))
    (frameLeftInverseDerivativePath T (solenoidalFrame T F) (solenoidalFrame T F₁)
      (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
      (solenoidalFrame_lower T FInv F hInv))).comp (meanDerivatives T hT FInv).subtypeL

variable (hF : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)

/-- Forward then backward transport recovers every fixed derivative field. -/
theorem meanBackward_forward (v : TimeLp T solenoidalSpace) :
    meanBackward T hT FInv F F₁ hInv (meanTestMap T hT FInv F F₁ hF hInv v) = v :=
  coordinateDerivative_productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
    (solenoidalFrame_lower T FInv F hInv) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF) v

/-- Backward then forward transport recovers every admissible mean derivative. -/
theorem meanForward_backward
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (u : meanDerivatives T hT FInv) :
    meanTestMap T hT FInv F F₁ hF hInv (meanBackward T hT FInv F F₁ hInv u) = u := by
  apply Subtype.ext
  exact coordinateDerivative_reconstruct_of_range T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
    (solenoidalFrame_lower T FInv F hInv) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF)
    (u : TimeLp T L2) (meanPrimitive_in_frame_range T hT FInv F hRight u)

/-- A genuine continuous linear equivalence to a coefficient-independent mean space. -/
def meanTransportEquiv
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) :
    TimeLp T solenoidalSpace ≃L[ℝ] meanDerivatives T hT FInv where
  toLinearEquiv :=
    { toFun := meanTestMap T hT FInv F F₁ hF hInv
      invFun := meanBackward T hT FInv F F₁ hInv
      left_inv := meanBackward_forward T hT FInv F F₁ hInv hF
      right_inv := meanForward_backward T hT FInv F F₁ hInv hF hRight
      map_add' := map_add _
      map_smul' := map_smul _ }
  continuous_toFun := (meanTestMap T hT FInv F F₁ hF hInv).continuous
  continuous_invFun := (meanBackward T hT FInv F F₁ hInv).continuous

/-- Explicit polynomial transport cost for the mean fixed-space formulation. -/
def meanTransportCost : ℝ :=
  transportCost T (solenoidalFrame T F) (solenoidalFrame T F₁) (meanFrameCoercivity T FInv)

include hT in
/-- The actual transport cost is positive. -/
theorem meanTransportCost_pos : 0 < meanTransportCost T FInv F F₁ :=
  transportCost_pos T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)

/-- The forward transport retains a quantitative lower kinetic bound. -/
theorem meanForward_norm_sq_lower (v : TimeLp T solenoidalSpace) :
    (meanTransportCost T FInv F F₁)⁻¹^2*‖v‖^2 ≤
      ‖meanTestMap T hT FInv F F₁ hF hInv v‖^2 :=
  productDerivative_norm_sq_lower T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
    (solenoidalFrame_lower T FInv F hInv) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF) v

end EulerMeanVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Coercive operator transport between Hilbert models

This elementary operator lemma applies equally to mean and transverse
displacement spaces, including forms with nonlocal initial-trace terms.
-/

noncomputable section

namespace EulerHilbertCoerciveTransport

open InnerProductSpace ContinuousLinearMap

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Pull a genuine bounded operator back along a bounded linear coordinate map. -/
def transportedOperator (D : V →L[ℝ] W) (A : W →L[ℝ] W) : V →L[ℝ] V :=
  D.adjoint.comp (A.comp D)

/-- The transported bilinear form is exactly the original form on the image. -/
theorem transportedOperator_inner (D : V →L[ℝ] W) (A : W →L[ℝ] W) (u v : V) :
    ⟪transportedOperator D A u, v⟫_ℝ = ⟪A (D u), D v⟫_ℝ := by
  exact adjoint_inner_left D v (A (D u))

/-- Coercivity transports using only a proved lower bound for the coordinate map. -/
theorem transportedOperator_coercive (D : V →L[ℝ] W) (A : W →L[ℝ] W)
    (a d : ℝ) (ha : 0 ≤ a)
    (hA : ∀ w, a * ‖w‖^2 ≤ ⟪A w, w⟫_ℝ)
    (hD : ∀ v, d * ‖v‖^2 ≤ ‖D v‖^2) (v : V) :
    (a*d) * ‖v‖^2 ≤ ⟪transportedOperator D A v, v⟫_ℝ := by
  rw [transportedOperator_inner]
  calc
    (a*d) * ‖v‖^2 = a * (d * ‖v‖^2) := by ring
    _ ≤ a * ‖D v‖^2 := mul_le_mul_of_nonneg_left (hD v) ha
    _ ≤ ⟪A (D v), D v⟫_ℝ := hA (D v)

/-- The transported forcing is the actual adjoint pullback. -/
theorem transported_forcing_inner (D : V →L[ℝ] W) (f : W) (v : V) :
    ⟪D.adjoint f, v⟫_ℝ = ⟪f, D v⟫_ℝ := adjoint_inner_left D v f

end EulerHilbertCoerciveTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual mean variational inverse on a fixed Hilbert space

The fixed space is ordinary solenoidal Bochner L² time. The transported operator
contains the original kinetic, potential, and nonlocal initial-trace terms. Its
coercive inverse is constructed and identified with the original mean solve,
so coefficient comparisons can use a common domain without assuming an inverse.
-/

noncomputable section


namespace EulerMeanFixedSpaceInverse

open Set InnerProductSpace ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerMeanSolenoidal EulerVolterraConvolution EulerTimeH1OperatorProduct
  EulerMeanVariationalInverse EulerMeanVariationalOperator EulerHilbertCoerciveTransport
  EulerCoerciveProjection EulerTransverseVariationalInverse

-- Cache the nested Hilbert-space instances used throughout the operator identities.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

private theorem coercive_forcing_inner {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (O : V →L[ℝ] V) (J : V →L[ℝ] W) (c : ℝ) (hc : 0 < c)
    (hO : ∀ v, c*‖v‖^2 ≤ ⟪O v,v⟫_ℝ) (f : W) (v : V) :
    ⟪O (coerciveInverse O c hc hO (-J.adjoint f)), v⟫_ℝ = -⟪f,J v⟫_ℝ := by
  rw [operator_inverse_apply, inner_neg_left, adjoint_inner_left]

private theorem coercive_forcing_unique {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (O : V →L[ℝ] V) (J : V →L[ℝ] W) (c : ℝ) (hc : 0 < c)
    (hO : ∀ v, c*‖v‖^2 ≤ ⟪O v,v⟫_ℝ) (f : W) (u : V)
    (hu : ∀ v, ⟪O u,v⟫_ℝ = -⟪f,J v⟫_ℝ) :
    u = coerciveInverse O c hc hO (-J.adjoint f) := by
  apply (coerciveEquiv O c hc hO).injective
  simp only [coerciveEquiv_apply]
  apply ext_inner_right ℝ
  intro v
  exact (hu v).trans (coercive_forcing_inner O J c hc hO f v).symm

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L : ℝ)

/-- Actual physical derivative on the fixed solenoidal coordinate space. -/
def fixedMeanDerivative : TimeLp T solenoidalSpace →L[ℝ] TimeLp T L2 :=
  productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁)

/-- Actual physical displacement on the fixed coordinate space. -/
def fixedMeanPrimitive : TimeLp T solenoidalSpace →L[ℝ] TimeLp T L2 :=
  (primitiveTimeLp T hT).comp (fixedMeanDerivative T hT F F₁)

/-- Actual physical initial trace on the fixed coordinate space. -/
def fixedMeanTrace : TimeLp T solenoidalSpace →L[ℝ] L2 :=
  (initialTrace T hT).comp (fixedMeanDerivative T hT F F₁)

/-- The full original mean form as an operator on one fixed Hilbert space. -/
def fixedMeanOperator : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  transportedOperator (fixedMeanDerivative T hT F F₁)
    (meanOperator (primitiveTimeLp T hT) (initialTrace T hT) (timeMultiplier T hT H) (M0+L • A))

/-- The transported operator has precisely the original mean bilinear form. -/
theorem fixedMeanOperator_inner (u v : TimeLp T solenoidalSpace) :
    ⟪fixedMeanOperator T hT F F₁ H M0 A L u, v⟫_ℝ =
      ⟪fixedMeanDerivative T hT F F₁ u, fixedMeanDerivative T hT F F₁ v⟫_ℝ-
      ⟪timeMultiplier T hT H (fixedMeanPrimitive T hT F F₁ u),
        fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
      ⟪(M0+L • A) (fixedMeanTrace T hT F F₁ u), fixedMeanTrace T hT F F₁ v⟫_ℝ := by
  exact (transportedOperator_inner (fixedMeanDerivative T hT F F₁)
    (meanOperator (primitiveTimeLp T hT) (initialTrace T hT) (timeMultiplier T hT H) (M0+L • A)) u v).trans
      (meanOperator_inner (primitiveTimeLp T hT) (initialTrace T hT)
        (timeMultiplier T hT H) (M0+L • A)
        (fixedMeanDerivative T hT F F₁ u) (fixedMeanDerivative T hT F F₁ v))

variable (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
  (hF : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)

/-- An explicit positive coercivity constant from the proved mean transport bound. -/
def fixedMeanCoercivity : ℝ := (meanTransportCost T FInv F F₁)⁻¹^2 / 2

include hT in
/-- The fixed-space coercivity constant is positive. -/
theorem fixedMeanCoercivity_pos : 0 < fixedMeanCoercivity T F F₁ FInv := by
  unfold fixedMeanCoercivity
  exact div_pos (pow_pos (inv_pos.mpr (meanTransportCost_pos T hT FInv F F₁)) 2) (by norm_num)

variable (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
  (hFInv₀ : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K*‖z‖^2)
  (hboundary : ∀ z : L2, z ∈ solenoidalSpace →
    -B*‖z‖^2 ≤ ⟪M0 z, z⟫_ℝ+L*⟪A z, z⟫_ℝ)
  (hsmall : K*(T^2/2)+B*T ≤ 1/2)

include hInv hF K B hK hB hFInv₀ hH hboundary hsmall in
/-- The source smallness and actual transport bounds prove fixed-space coercivity. -/
theorem fixedMeanOperator_coercive (v : TimeLp T solenoidalSpace) :
    fixedMeanCoercivity T F F₁ FInv*‖v‖^2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v, v⟫_ℝ := by
  let u := meanTestMap T hT FInv F F₁ hF hInv v
  have hbase := meanOperator_coercive (meanPrimitive T hT FInv) (meanTrace T hT FInv)
    (timeMultiplier T hT H) (M0+L • A) (T^2/2) T K B hK hB
    (meanPrimitive_norm_sq T hT FInv) (meanTrace_norm_sq T hT FInv)
    (timeMultiplier_quadratic_upper T hT H K hH)
    (meanTrace_boundary T hT FInv M0 A L B hFInv₀ hboundary) hsmall u
  have hp := hbase.trans_eq (meanOperator_inner (meanPrimitive T hT FInv)
    (meanTrace T hT FInv) (timeMultiplier T hT H) (M0+L • A) u u)
  change (1/2 : ℝ)*‖fixedMeanDerivative T hT F F₁ v‖^2 ≤
    ⟪fixedMeanDerivative T hT F F₁ v, fixedMeanDerivative T hT F F₁ v⟫_ℝ-
      ⟪timeMultiplier T hT H (fixedMeanPrimitive T hT F F₁ v), fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
      ⟪(M0+L • A) (fixedMeanTrace T hT F F₁ v), fixedMeanTrace T hT F F₁ v⟫_ℝ at hp
  have hlow := meanForward_norm_sq_lower T hT FInv F F₁ hInv hF v
  calc
    fixedMeanCoercivity T F F₁ FInv*‖v‖^2 =
        (1/2 : ℝ)*((meanTransportCost T FInv F F₁)⁻¹^2*‖v‖^2) := by
      unfold fixedMeanCoercivity
      ring
    _ ≤ (1/2 : ℝ)*‖fixedMeanDerivative T hT F F₁ v‖^2 :=
      mul_le_mul_of_nonneg_left hlow (by norm_num)
    _ ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v, v⟫_ℝ :=
      hp.trans_eq (fixedMeanOperator_inner T hT F F₁ H M0 A L v v).symm

/-- The actual fixed-space inverse operator. -/
def fixedMeanInverse : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) (fixedMeanCoercivity T F F₁ FInv)
    (fixedMeanCoercivity_pos T hT F F₁ FInv)
    (fixedMeanOperator_coercive T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall)

/-- The actual forcing-to-coordinate-derivative map on the fixed space. -/
def fixedMeanSolver : TimeLp T L2 →L[ℝ] TimeLp T solenoidalSpace :=
  (fixedMeanInverse T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall).comp
    (-(fixedMeanPrimitive T hT F F₁).adjoint)

/-- The fixed inverse has its actual quantitative coercive norm bound. -/
theorem fixedMeanInverse_norm :
    ‖fixedMeanInverse T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall‖ ≤
      (fixedMeanCoercivity T F F₁ FInv)⁻¹ :=
  coerciveInverse_norm_le (fixedMeanOperator T hT F F₁ H M0 A L) (fixedMeanCoercivity T F F₁ FInv)
    (fixedMeanCoercivity_pos T hT F F₁ FInv)
    (fixedMeanOperator_coercive T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall)

/-- The constructed fixed-space solution satisfies the full original form. -/
theorem fixedMeanSolver_weak (f : TimeLp T L2) (v : TimeLp T solenoidalSpace) :
    let u := fixedMeanSolver T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall f
    ⟪fixedMeanDerivative T hT F F₁ u, fixedMeanDerivative T hT F F₁ v⟫_ℝ-
      ⟪timeMultiplier T hT H (fixedMeanPrimitive T hT F F₁ u), fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
      ⟪(M0+L • A) (fixedMeanTrace T hT F F₁ u), fixedMeanTrace T hT F F₁ v⟫_ℝ =
      -⟪f, fixedMeanPrimitive T hT F F₁ v⟫_ℝ := by
  exact (fixedMeanOperator_inner T hT F F₁ H M0 A L
    (fixedMeanSolver T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall f) v).symm.trans
    (coercive_forcing_inner (fixedMeanOperator T hT F F₁ H M0 A L)
      (fixedMeanPrimitive T hT F F₁) (fixedMeanCoercivity T F F₁ FInv)
      (fixedMeanCoercivity_pos T hT F F₁ FInv)
      (fixedMeanOperator_coercive T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall) f v)

/-- Uniqueness is on the same fixed Hilbert space. -/
theorem fixedMeanSolver_unique (f : TimeLp T L2) (u : TimeLp T solenoidalSpace)
    (hu : ∀ v : TimeLp T solenoidalSpace,
      ⟪fixedMeanDerivative T hT F F₁ u, fixedMeanDerivative T hT F F₁ v⟫_ℝ-
        ⟪timeMultiplier T hT H (fixedMeanPrimitive T hT F F₁ u), fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
        ⟪(M0+L • A) (fixedMeanTrace T hT F F₁ u), fixedMeanTrace T hT F F₁ v⟫_ℝ =
        -⟪f, fixedMeanPrimitive T hT F F₁ v⟫_ℝ) :
    u = fixedMeanSolver T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall f := by
  exact coercive_forcing_unique (fixedMeanOperator T hT F F₁ H M0 A L)
    (fixedMeanPrimitive T hT F F₁) (fixedMeanCoercivity T F F₁ FInv)
    (fixedMeanCoercivity_pos T hT F F₁ FInv)
    (fixedMeanOperator_coercive T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall) f u
    (fun v => (fixedMeanOperator_inner T hT F F₁ H M0 A L u v).trans (hu v))

/-- The fixed inverse is precisely the coordinate transport of the original actual solve. -/
theorem fixedMeanSolver_eq_mean
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) (f : TimeLp T L2) :
    fixedMeanSolver T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall f =
      meanBackward T hT FInv F F₁ hInv
        (EulerMeanVariationalInverse.meanSolver T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f) := by
  symm
  apply fixedMeanSolver_unique T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall
  intro v
  let u := EulerMeanVariationalInverse.meanSolver T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f
  have h := EulerMeanVariationalInverse.meanSolver_weak T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f
    (meanTestMap T hT FInv F F₁ hF hInv v)
  have hu := congrArg (fun w : meanDerivatives T hT FInv => (w : TimeLp T L2))
    (meanForward_backward T hT FInv F F₁ hInv hF hRight u)
  change fixedMeanDerivative T hT F F₁ (meanBackward T hT FInv F F₁ hInv u) = (u : TimeLp T L2) at hu
  change ⟪fixedMeanDerivative T hT F F₁ (meanBackward T hT FInv F F₁ hInv u),
      fixedMeanDerivative T hT F F₁ v⟫_ℝ-
    ⟪timeMultiplier T hT H (primitiveTimeLp T hT
      (fixedMeanDerivative T hT F F₁ (meanBackward T hT FInv F F₁ hInv u))), fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
    ⟪(M0+L • A) (initialTrace T hT
      (fixedMeanDerivative T hT F F₁ (meanBackward T hT FInv F F₁ hInv u))), fixedMeanTrace T hT F F₁ v⟫_ℝ = _
  have heq := congrArg (fun w : TimeLp T L2 =>
    ⟪w, fixedMeanDerivative T hT F F₁ v⟫_ℝ-
      ⟪timeMultiplier T hT H (primitiveTimeLp T hT w), fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
      ⟪(M0+L • A) (initialTrace T hT w), fixedMeanTrace T hT F F₁ v⟫_ℝ) hu
  apply heq.trans
  simpa only [u, fixedMeanDerivative, fixedMeanPrimitive, fixedMeanTrace, meanPrimitive,
    meanTrace, comp_apply, Submodule.subtypeL_apply, meanTestMap_coe,
    add_apply, smul_apply, inner_add_left, real_inner_smul_left, add_assoc] using h

end EulerMeanFixedSpaceInverse
end
end EulerChunkUnit


