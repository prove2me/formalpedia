-- Prove2me | Definitions.hex_a1.hex_19.Def_EulerChunk3641_012bb2
-- name    : EulerChunk3641_012bb2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:03:01.050778+00:00
-- url     : https://prove2.me/theorems/a1199b91-cd2a-556c-80b6-71dd961d31a2
-- title:
--   EulerChunk3641_012bb2
-- statement:
--   EulerChunk3641_012bb2 following staged handoff handoffs/euler/012bb2/chunk_012bb2.lean (gate run153 restage of EulerChunk3641_012bb). Euler chunk 012bb2 continuing the EulerChunk3641 sequence; predecessor EulerChunk3641_012ba2 is now published (job 69fb5ca6 PUBLISHED tid 53418805-12cf-5314-bcca-7b330e9e42ee, published module Definitions.Def_EulerChunk3641_012ba2, run153 GET-once). The staged 012bb file imported the never-published Def_EulerChunk3641_012ba; gate153 re-pointed only that import line to Def_EulerChunk3641_012ba2, remaining imports and body byte-identical. Sandbox-validated under Lean v4.33.1 (lake build EXIT0).
-- source:
--   Local v4.33.1 port; see handoffs/euler/012bb2/chunk_012bb2.lean (gate run153).

import Definitions.hex_53.hex_41.Def_EulerChunk3641_012ba2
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

/-!
# Spatial regularity of the actual source mean operator

All coefficient families here are formed from literal bounded smooth matrix
fields and smooth compact cutoffs. Their operator regularity is proved by
those constructions and then passed through the genuine fixed mean inverse.
-/

noncomputable section

namespace EulerMeanSourceOperatorRegularity

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanCoefficients
  EulerMeanBoundary EulerMeanOperatorTranslation EulerMeanTimeTranslation EulerMeanFixedTranslation
  EulerMeanFixedCoefficientRegularity EulerMeanFixedSpaceInverse EulerMeanTranslatedInverse
  EulerTimeLp EulerCoerciveProjection
open scoped ContDiff

-- Reuse the nested Hilbert-space instances before forming operator families.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (M0 : BoundedSmoothField (Space →L[ℝ] Space)) (χ : Cutoff) (L : ℝ)

/-- The entire translated source mean operator is genuinely smooth in the spatial shift. -/
theorem translatedSourceOperator_contDiff :
    ContDiff ℝ ∞ (fun a : Space => translatedMeanOperator T hT a
      (operatorPath T F.field) (operatorPath T F₁.field) (operatorPath T H.field)
      (multiplier M0.field) (boundaryOperator χ) L) := by
  have hA : ContDiff ℝ ∞ (fun a : Space => boundaryOperator (χ.translate a)) :=
    mixedBoundaryOperator_contDiff χ χ
  have h := contDiff_fixedMeanOperator T hT
    (fun a => operatorPath T (translatedPath T F.field a))
    (fun a => operatorPath T (translatedPath T F₁.field a))
    (fun a => operatorPath T (translatedPath T H.field a))
    (fun a => multiplier (translated M0.field a))
    (fun a => boundaryOperator (χ.translate a)) L
    (operatorPathTranslation_contDiff T F) (operatorPathTranslation_contDiff T F₁)
    (operatorPathTranslation_contDiff T H) (multiplierTranslation_contDiff M0) hA
  simpa only [translatedMeanOperator, translatePath_operatorPath,
    translateOperator_multiplier, translateOperator_boundary] using h

/-- The translated primitive in the forcing term is a genuinely smooth operator family. -/
theorem translatedSourcePrimitive_contDiff :
    ContDiff ℝ ∞ (fun a : Space => translatedMeanPrimitive T hT a
      (operatorPath T F.field) (operatorPath T F₁.field)) := by
  have h := contDiff_fixedMeanPrimitive T hT
    (fun a => operatorPath T (translatedPath T F.field a))
    (fun a => operatorPath T (translatedPath T F₁.field a))
    (operatorPathTranslation_contDiff T F) (operatorPathTranslation_contDiff T F₁)
  simpa only [translatedMeanPrimitive, translatePath_operatorPath] using h

/-- The actual source inverse has a smooth spatial orbit when the given forcing does.
The coercivity certificate is supplied by the already proved source boundary estimate. -/
theorem sourceSolution_translation_contDiff (c : ℝ) (hc : 0 < c)
    (hcoercive : ∀ v, c*‖v‖^2 ≤
      ⟪fixedMeanOperator T hT (operatorPath T F.field) (operatorPath T F₁.field)
        (operatorPath T H.field) (multiplier M0.field) (boundaryOperator χ) L v,v⟫_ℝ)
    (f : TimeLp T L2) (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a
      (coerciveInverse (fixedMeanOperator T hT (operatorPath T F.field) (operatorPath T F₁.field)
        (operatorPath T H.field) (multiplier M0.field) (boundaryOperator χ) L) c hc hcoercive
          (-(fixedMeanPrimitive T hT (operatorPath T F.field) (operatorPath T F₁.field)).adjoint f))) :=
  solution_translation_contDiff T hT (operatorPath T F.field) (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator χ) L c hc hcoercive f
    (translatedSourceOperator_contDiff T hT F F₁ H M0 χ L)
    (translatedSourcePrimitive_contDiff T hT F F₁) hf

end EulerMeanSourceOperatorRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual source mean inverse on a fixed spatial Hilbert space

The lower boundary bound is discharged by the proved harmonic localization
estimate. Coefficients are actual bounded smooth matrix fields. The fixed
coordinate solver is identified with the original source mean solver, and its
spatial translation regularity follows from the constructed coefficient families.
-/

noncomputable section

namespace EulerMeanSourceFixedInverse

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanCoefficients EulerMeanBoundary EulerMeanHarmonic EulerMeanSourceInverse
  EulerMeanVariationalInverse EulerMeanFixedSpaceInverse EulerMeanSourceOperatorRegularity
  EulerMeanTimeTranslation EulerTimeLp EulerCoerciveProjection
open scoped NNReal ContDiff

-- Reuse the nested Hilbert-space instances in the source solver construction.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ)
  (F F₁ H : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (M0 : BoundedSmoothField (Space →L[ℝ] Space)) (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
  (hL : boundaryLocalizationC1*Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4)
  (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : Space, -Be*‖v‖^2 ≤ ⟪M0.field x v,v⟫_ℝ)
  (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v : Space, -Bc*‖v‖^2 ≤ ⟪M0.field x v,v⟫_ℝ)
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (operatorPath T F.field t x) = x)
  (hF : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (EulerVolterraConvolution.extendPath T hT (operatorPath T F.field))
      (operatorPath T F₁.field t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K)
  (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t x v, ⟪H.field t x v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2)+Be*T+boundaryLocalizationC2*Bc*r^3*T ≤ 1/2)

/-- The actual full source form on fixed solenoidal derivative coordinates. -/
def sourceFixedForm : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  fixedMeanOperator T hT (operatorPath T F.field) (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator (scaledCutoff ℓ hℓ)) L

/-- The positive source coercivity constant uses the actual inverse-frame bound. -/
def sourceFixedCoercivity : ℝ :=
  fixedMeanCoercivity T (operatorPath T F.field) (operatorPath T F₁.field) FInv

include hT in
theorem sourceFixedCoercivity_pos : 0 < sourceFixedCoercivity T F F₁ FInv :=
  fixedMeanCoercivity_pos T hT (operatorPath T F.field) (operatorPath T F₁.field) FInv

include hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall in
/-- The source's spatial and time assumptions imply fixed-space coercivity. -/
theorem sourceFixedForm_coercive (v : TimeLp T solenoidalSpace) :
    sourceFixedCoercivity T F F₁ FInv*‖v‖^2 ≤ ⟪sourceFixedForm T hT ℓ hℓ F F₁ H M0 L v,v⟫_ℝ :=
  fixedMeanOperator_coercive T hT (operatorPath T F.field) (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator (scaledCutoff ℓ hℓ)) L
    FInv hInv hF K (effectiveNegativeBound Be Bc r) hK
    (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0
    (operatorPath_quadratic_upper T H.field K hH)
    (scaled_mean_boundary_lower_bound ℓ hℓ M0.field M0.field.continuous.aestronglyMeasurable
      ‖M0.field‖₊ M0.field.norm_coe_le_norm Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (source_smallness T K Be Bc r hsmall) v

/-- The fixed coordinate source solver is constructed from the proved coercive form. -/
def sourceCoordinateSolver : TimeLp T L2 →L[ℝ] TimeLp T solenoidalSpace :=
  (coerciveInverse (sourceFixedForm T hT ℓ hℓ F F₁ H M0 L) (sourceFixedCoercivity T F F₁ FInv)
    (sourceFixedCoercivity_pos T hT F F₁ FInv)
    (sourceFixedForm_coercive T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
      hext hcore hInv hF K hK hF0 hH hsmall)).comp
    (-(fixedMeanPrimitive T hT (operatorPath T F.field) (operatorPath T F₁.field)).adjoint)

/-- The new fixed representation is exactly the original actual source solver in coordinates. -/
theorem sourceCoordinateSolver_eq_mean
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), operatorPath T F.field t (FInv t x) = x)
    (f : TimeLp T L2) :
    sourceCoordinateSolver T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
      hext hcore hInv hF K hK hF0 hH hsmall f =
    meanBackward T hT FInv (operatorPath T F.field) (operatorPath T F₁.field) hInv
      (sourceMeanSolver T hT ℓ hℓ M0.field M0.field.continuous.aestronglyMeasurable
        ‖M0.field‖₊ M0.field.norm_coe_le_norm Be Bc L r hBe hBc hL hr hrquarter hext hcore
        FInv (operatorPath T H.field) K hK hF0 (operatorPath_quadratic_upper T H.field K hH) hsmall f) :=
  fixedMeanSolver_eq_mean T hT (operatorPath T F.field) (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator (scaledCutoff ℓ hℓ)) L
    FInv hInv hF K (effectiveNegativeBound Be Bc r) hK
    (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0
    (operatorPath_quadratic_upper T H.field K hH)
    (scaled_mean_boundary_lower_bound ℓ hℓ M0.field M0.field.continuous.aestronglyMeasurable
      ‖M0.field‖₊ M0.field.norm_coe_le_norm Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (source_smallness T K Be Bc r hsmall) hRight f

/-- Actual smooth coefficients and a smooth forcing orbit imply a smooth source-solution orbit;
no inverse regularity or coercivity premise remains to be supplied. -/
theorem sourceCoordinateSolver_translation_contDiff (f : TimeLp T L2)
    (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a
      (sourceCoordinateSolver T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
        hext hcore hInv hF K hK hF0 hH hsmall f)) :=
  sourceSolution_translation_contDiff T hT F F₁ H M0 (scaledCutoff ℓ hℓ) L
    (sourceFixedCoercivity T F F₁ FInv) (sourceFixedCoercivity_pos T hT F F₁ FInv)
    (sourceFixedForm_coercive T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
      hext hcore hInv hF K hK hF0 hH hsmall) f hf

end EulerMeanSourceFixedInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Polynomial factorial bounds for the full mean variational form

All quantities are actual iterated Fréchet derivatives. The initial trace
operator contributes through its proved operator norm, just as the time
primitive does. The estimates keep the coefficient amplitudes outside the
factorial radius.
-/

noncomputable section

namespace EulerMeanFormGevrey

open ContinuousLinearMap InnerProductSpace EulerGevrey EulerMeanVariationalOperator
  EulerHilbertCoerciveTransport EulerOperatorGevreyCalculus EulerTransverseGramInverse
  EulerTransverseVariationalInverse
open scoped ContDiff

variable {P V W X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

variable (J : W →L[ℝ] W) (R : W →L[ℝ] X)
  (H : P → W →L[ℝ] W) (C : P → X →L[ℝ] X)

/-- The full physical form is a smooth polynomial in its genuine coefficient operators. -/
theorem meanOperator_contDiff {n : ℕ∞ω} (hH : ContDiff ℝ n H) (hC : ContDiff ℝ n C) :
    ContDiff ℝ n (fun p => meanOperator J R (H p) (C p)) :=
  (contDiff_const.sub (contDiff_const.clm_comp (hH.clm_comp contDiff_const))).add
    (contDiff_const.clm_comp (hC.clm_comp contDiff_const))

/-- A polynomial amplitude for the original kinetic, potential, and boundary form. -/
def baseAmplitude (CH CC : ℝ) : ℝ := 1+‖J‖^2*CH+‖R‖^2*CC

omit [CompleteSpace W] [CompleteSpace X] in
theorem baseAmplitude_nonneg (CH CC : ℝ) (hCH : 0 ≤ CH) (hCC : 0 ≤ CC) :
    0 ≤ baseAmplitude J R CH CC := by unfold baseAmplitude; positivity

/-- The actual physical mean operator has the stated all-order factorial bound. -/
theorem meanOperator_bound (hH : ContDiff ℝ ∞ H) (hC : ContDiff ℝ ∞ C)
    (r CH CC : ℝ) (hr : 0 ≤ r) (hCH : 0 ≤ CH) (hCC : 0 ≤ CC)
    (hHb : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH * majorant r 0 n)
    (hCb : ∀ n x, ‖iteratedFDeriv ℝ n C x‖ ≤ CC * majorant r 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p => meanOperator J R (H p) (C p)) x‖ ≤
      baseAmplitude J R CH CC * majorant r 0 n := by
  have hHJ := clm_comp_const_right_bound H J hH r CH hr hCH 0 hHb
  have hJHJ : ∀ k y,
      ‖iteratedFDeriv ℝ k (fun p => J.adjoint.comp ((H p).comp J)) y‖ ≤
        (‖J‖^2*CH) * majorant r 0 k := by
    intro k y
    have h := clm_comp_const_left_bound J.adjoint (fun p => (H p).comp J)
      (hH.clm_comp contDiff_const) r (‖J‖*CH) hr (mul_nonneg (norm_nonneg _) hCH) 0 hHJ k y
    simpa only [LinearIsometryEquiv.norm_map, pow_two, mul_assoc] using h
  have hCR := clm_comp_const_right_bound C R hC r CC hr hCC 0 hCb
  have hRCR : ∀ k y,
      ‖iteratedFDeriv ℝ k (fun p => R.adjoint.comp ((C p).comp R)) y‖ ≤
        (‖R‖^2*CC) * majorant r 0 k := by
    intro k y
    have h := clm_comp_const_left_bound R.adjoint (fun p => (C p).comp R)
      (hC.clm_comp contDiff_const) r (‖R‖*CC) hr (mul_nonneg (norm_nonneg _) hCC) 0 hCR k y
    simpa only [LinearIsometryEquiv.norm_map, pow_two, mul_assoc] using h
  have hId := const_bound (P := P) (ContinuousLinearMap.id ℝ W) r 1 hr (norm_id_le : ‖ContinuousLinearMap.id ℝ W‖ ≤ 1)
  have hsub := sub_bound (fun _ : P => ContinuousLinearMap.id ℝ W)
    (fun p => J.adjoint.comp ((H p).comp J)) contDiff_const
    (contDiff_const.clm_comp (hH.clm_comp contDiff_const)) r 1 (‖J‖^2*CH) 0 hId hJHJ
  exact add_bound
    (fun p => ContinuousLinearMap.id ℝ W-J.adjoint.comp ((H p).comp J))
    (fun p => R.adjoint.comp ((C p).comp R))
    (contDiff_const.sub (contDiff_const.clm_comp (hH.clm_comp contDiff_const)))
    (contDiff_const.clm_comp (hC.clm_comp contDiff_const))
    r (1+‖J‖^2*CH) (‖R‖^2*CC) 0 hsub hRCR n x

variable (D : P → V →L[ℝ] W)

/-- Pullback by the genuine coordinate derivative preserves coefficient regularity. -/
theorem pullbackMeanOperator_contDiff {n : ℕ∞ω}
    (hD : ContDiff ℝ n D) (hH : ContDiff ℝ n H) (hC : ContDiff ℝ n C) :
    ContDiff ℝ n (fun p => transportedOperator (D p) (meanOperator J R (H p) (C p))) :=
  ((realAdjoint (U := V) (E := W)).contDiff.comp hD).clm_comp
    ((meanOperator_contDiff J R H C hH hC).clm_comp hD)

/-- The full actual fixed-space mean operator obeys a polynomial factorial bound. -/
theorem pullbackMeanOperator_bound
    (hD : ContDiff ℝ ∞ D) (hH : ContDiff ℝ ∞ H) (hC : ContDiff ℝ ∞ C)
    (r CD CH CC : ℝ) (hr : 0 ≤ r) (hCD : 0 ≤ CD) (hCH : 0 ≤ CH) (hCC : 0 ≤ CC)
    (hDb : ∀ n x, ‖iteratedFDeriv ℝ n D x‖ ≤ CD * majorant r 0 n)
    (hHb : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH * majorant r 0 n)
    (hCb : ∀ n x, ‖iteratedFDeriv ℝ n C x‖ ≤ CC * majorant r 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p => transportedOperator (D p) (meanOperator J R (H p) (C p))) x‖ ≤
      (9*CD^2*baseAmplitude J R CH CC) * majorant r 0 n := by
  have hB := meanOperator_contDiff J R H C hH hC
  have hBb := meanOperator_bound J R H C hH hC r CH CC hr hCH hCC hHb hCb
  have hB0 := baseAmplitude_nonneg J R CH CC hCH hCC
  have hBD : ∀ k y,
      ‖iteratedFDeriv ℝ k (fun p => (meanOperator J R (H p) (C p)).comp (D p)) y‖ ≤
        (3*baseAmplitude J R CH CC*CD) * majorant r 0 k := by
    intro k y
    simpa only [Nat.zero_add] using clm_comp_bound
      (fun p => meanOperator J R (H p) (C p)) D hB hD r (baseAmplitude J R CH CC) CD
      hr hB0 hCD 0 0 hBb hDb k y
  have hDa := (realAdjoint (U := V) (E := W)).contDiff.comp hD
  have hDab := adjoint_bound D hD r CD hr hCD 0 hDb
  have h := clm_comp_bound (fun p => (D p).adjoint)
    (fun p => (meanOperator J R (H p) (C p)).comp (D p)) hDa (hB.clm_comp hD)
    r CD (3*baseAmplitude J R CH CC*CD) hr hCD (by positivity) 0 0 hDab hBD n x
  calc
    _ ≤ (3*CD*(3*baseAmplitude J R CH CC*CD)) * majorant r 0 n := by
      simpa only [transportedOperator, Nat.zero_add] using h
    _ = _ := by ring

/-- The genuine forcing pullback has the matching factorial shift. -/
theorem pullbackMeanForcing_bound (f : P → W) (hD : ContDiff ℝ ∞ D) (hf : ContDiff ℝ ∞ f)
    (r CD CF : ℝ) (hr : 0 ≤ r) (hCD : 0 ≤ CD) (hCF : 0 ≤ CF) (d : ℕ)
    (hDb : ∀ n x, ‖iteratedFDeriv ℝ n D x‖ ≤ CD * majorant r 0 n)
    (hfb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ CF * majorant r d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p => -((J.comp (D p)).adjoint (f p))) x‖ ≤
      (3*(‖J‖*CD)*CF) * majorant r d n := by
  have hK : ContDiff ℝ ∞ (fun p => J.comp (D p)) :=
    (show ContDiff ℝ ∞ (fun _ : P => J) from contDiff_const).clm_comp hD
  have hKb := clm_comp_const_left_bound J D hD r CD hr hCD 0 hDb
  have hKa := (realAdjoint (U := V) (E := W)).contDiff.comp hK
  have hKab := adjoint_bound (fun p => J.comp (D p)) hK r (‖J‖*CD) hr
    (mul_nonneg (norm_nonneg _) hCD) 0 hKb
  have happ : ∀ k y,
      ‖iteratedFDeriv ℝ k (fun p => (J.comp (D p)).adjoint (f p)) y‖ ≤
        (3*(‖J‖*CD)*CF) * majorant r d k := by
    intro k y
    simpa only [Nat.zero_add] using clm_apply_bound
      (fun p => (J.comp (D p)).adjoint) f hKa hf r (‖J‖*CD) CF hr
      (mul_nonneg (norm_nonneg _) hCD) hCF 0 d hKab hfb k y
  exact neg_bound (fun p => (J.comp (D p)).adjoint (f p)) r (3*(‖J‖*CD)*CF) d happ n x

end EulerMeanFormGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Quantitative genuine coefficient calculus for the fixed mean inverse

The actual fixed operator has a polynomial amplitude depending on the time
interval and coefficient bounds. The factorial radius and derivative shift
are preserved by the coefficient-to-time-operator constructions.
-/

noncomputable section

namespace EulerMeanFixedCoefficientGevrey

open Set ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive EulerMeanSolenoidal
  EulerMeanVariationalInverse EulerMeanFixedSpaceInverse EulerMeanFixedCoefficientRegularity
  EulerTimeLpCoefficientMap EulerTimeLpCoefficientGevrey EulerOperatorGevreyCalculus
  EulerMeanFormGevrey EulerGevrey EulerVolterraConvolution
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance

private theorem scalar_bound {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (f : P → E) (hf : ContDiff ℝ ∞ f)
    (r C : ℝ) (d : ℕ) (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ C*majorant r d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p => a • f p) x‖ ≤ (|a| *C)*majorant r d n := by
  calc
    _ = |a| *‖iteratedFDeriv ℝ n f x‖ := by
      rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le ENat.LEInfty.out), norm_smul, Real.norm_eq_abs]
    _ ≤ |a| *(C*majorant r d n) := mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg a)
    _ = _ := by ring

/-- The sharp terminal time bounds control the norm factors in the actual physical form. -/
theorem baseAmplitude_time_bound (T : ℝ) (hT : 0 ≤ T) (CH CC : ℝ)
    (hCH : 0 ≤ CH) (hCC : 0 ≤ CC) :
    baseAmplitude (primitiveTimeLp (E := L2) T hT) (initialTrace (E := L2) T hT) CH CC ≤
      1+(T^2/2)*CH+T*CC := by
  have hJ := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg (T^2/2))).2
    (primitiveTimeLp_norm_le (E := L2) T hT)
  have hR := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg T)).2
    (initialTrace_norm_le (E := L2) T hT)
  have hJ := hJ.trans_eq (Real.sq_sqrt (by positivity : 0 ≤ T^2/2))
  have hR := hR.trans_eq (Real.sq_sqrt hT)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hJ hCH))
    (mul_le_mul_of_nonneg_right hR hCC)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : P → C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (M0 A : P → L2 →L[ℝ] L2) (L : ℝ)

/-- Restriction to the actual solenoidal space does not enlarge any factorial bound. -/
theorem solenoidalFrame_bound (hF : ContDiff ℝ ∞ F)
    (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C*majorant r d n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p => solenoidalFrame T (F p)) x‖ ≤ C*majorant r d n :=
  contraction_bound (P := P) (E := C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (F := C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2))
    (framePathRestriction T) (framePathRestriction_norm T) F hF r C hr hC d hb n x

/-- The genuine fixed derivative map has only polynomial time cost. -/
theorem fixedMeanDerivative_bound (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁)
    (r CF CF₁ : ℝ) (hr : 0 ≤ r) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (d : ℕ)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ CF*majorant r d n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ CF₁*majorant r d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p => fixedMeanDerivative T hT (F p) (F₁ p)) x‖ ≤
      (T*CF₁+CF)*majorant r d n :=
  productDerivative_bound T hT (fun p => solenoidalFrame T (F p))
    (fun p => solenoidalFrame T (F₁ p)) (contDiff_solenoidalFrame T F hF)
    (contDiff_solenoidalFrame T F₁ hF₁) r CF CF₁ hr hCF hCF₁ d
    (solenoidalFrame_bound T F hF r CF hr hCF d hFb)
    (solenoidalFrame_bound T F₁ hF₁ r CF₁ hr hCF₁ d hF₁b) n x

/-- A fully explicit polynomial amplitude for actual derivatives of the entire fixed mean operator. -/
theorem fixedMeanOperator_bound
    (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁) (hH : ContDiff ℝ ∞ H)
    (hM0 : ContDiff ℝ ∞ M0) (hA : ContDiff ℝ ∞ A)
    (r CF CF₁ CH CM CA : ℝ) (hr : 0 ≤ r) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁)
    (hCH : 0 ≤ CH) (hCM : 0 ≤ CM) (hCA : 0 ≤ CA)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ CF*majorant r 0 n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ CF₁*majorant r 0 n)
    (hHb : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH*majorant r 0 n)
    (hMb : ∀ n x, ‖iteratedFDeriv ℝ n M0 x‖ ≤ CM*majorant r 0 n)
    (hAb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ CA*majorant r 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p => fixedMeanOperator T hT (F p) (F₁ p) (H p) (M0 p) (A p) L) x‖ ≤
      (9*(T*CF₁+CF)^2*(1+(T^2/2)*CH+T*(CM+|L| *CA))) * majorant r 0 n := by
  have hD := contDiff_fixedMeanDerivative T hT F F₁ hF hF₁
  have hDb := fixedMeanDerivative_bound T hT F F₁ hF hF₁ r CF CF₁ hr hCF hCF₁ 0 hFb hF₁b
  have hHC := contDiff_timeMultiplier T hT H hH
  have hHCb := timeMultiplier_bound T hT H hH r CH hr hCH 0 hHb
  have hC : ContDiff ℝ ∞ (fun p => M0 p+L • A p) := hM0.add (hA.const_smul L)
  have hCb := add_bound M0 (fun p => L • A p) hM0 (hA.const_smul L) r CM (|L| *CA) 0
    hMb (scalar_bound L A hA r CA 0 hAb)
  have hD0 : 0 ≤ T*CF₁+CF := add_nonneg (mul_nonneg hT hCF₁) hCF
  have hC0 : 0 ≤ CM+|L| *CA := add_nonneg hCM (mul_nonneg (abs_nonneg L) hCA)
  have hb := pullbackMeanOperator_bound
    (primitiveTimeLp (E := L2) T hT) (initialTrace (E := L2) T hT)
    (fun p => timeMultiplier T hT (H p)) (fun p => M0 p+L • A p)
    (fun p => fixedMeanDerivative T hT (F p) (F₁ p)) hD hHC hC
    r (T*CF₁+CF) CH (CM+|L| *CA) hr hD0 hCH hC0 hDb hHCb hCb n x
  have hb' : ‖iteratedFDeriv ℝ n
      (fun p => fixedMeanOperator T hT (F p) (F₁ p) (H p) (M0 p) (A p) L) x‖ ≤
      (9*(T*CF₁+CF)^2*baseAmplitude (primitiveTimeLp (E := L2) T hT)
        (initialTrace (E := L2) T hT) CH (CM+|L| *CA))*majorant r 0 n := hb
  exact hb'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (baseAmplitude_time_bound T hT CH (CM+|L| *CA) hCH hC0) (by positivity))
    (majorant_nonneg r hr 0 n))

/-- The actual force pullback preserves the forcing shift and has explicit polynomial amplitude. -/
theorem fixedMeanForcing_bound (f : P → TimeLp T L2)
    (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁) (hf : ContDiff ℝ ∞ f)
    (r CF CF₁ Cf : ℝ) (hr : 0 ≤ r) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf) (d : ℕ)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ CF*majorant r 0 n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ CF₁*majorant r 0 n)
    (hfb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ Cf*majorant r d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun p => -(fixedMeanPrimitive T hT (F p) (F₁ p)).adjoint (f p)) x‖ ≤
      (3*(T*(T*CF₁+CF))*Cf)*majorant r d n := by
  have hD0 : 0 ≤ T*CF₁+CF := add_nonneg (mul_nonneg hT hCF₁) hCF
  have hb := pullbackMeanForcing_bound (primitiveTimeLp (E := L2) T hT)
    (fun p => fixedMeanDerivative T hT (F p) (F₁ p)) f
    (contDiff_fixedMeanDerivative T hT F F₁ hF hF₁) hf r (T*CF₁+CF) Cf hr hD0 hCf d
    (fixedMeanDerivative_bound T hT F F₁ hF hF₁ r CF CF₁ hr hCF hCF₁ 0 hFb hF₁b) hfb n x
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (primitive_norm_le_time (E := L2) T hT) hD0) (by norm_num)) hCf)
    (majorant_nonneg r hr d n))

end EulerMeanFixedCoefficientGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine all-order spatial estimates for the translated mean inverse

The recurrence is proved for the actual coercive inverse. The translated
solution is identified with the real spatial translation orbit before its
iterated Fréchet derivatives are estimated. Coefficient and forcing amplitudes
enter through explicit polynomials, independently of derivative order.
-/

noncomputable section

namespace EulerMeanTranslatedGevrey

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerTimeLp
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanFixedSpaceInverse
  EulerMeanFixedTranslation EulerMeanTranslatedInverse EulerMeanFixedCoefficientRegularity
  EulerMeanFixedCoefficientGevrey EulerHilbertCoerciveGevrey EulerCoerciveProjection
  EulerGevrey EulerOperatorGevreyCalculus EulerTransverseGramInverse
open scoped ContDiff

-- Reuse the nested Hilbert-space instances in the translated inverse estimates.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

/-- The proved polynomial amplitude for the actual fixed mean operator. -/
def operatorAmplitude (T CF CF₁ CH CM CA L : ℝ) : ℝ :=
  9*(T*CF₁+CF)^2*(1+(T^2/2)*CH+T*(CM+|L| * CA))

/-- The proved polynomial amplitude of the actual forcing pullback. -/
def forcingAmplitude (T CF CF₁ Cf : ℝ) : ℝ := 3*(T*(T*CF₁+CF))*Cf

theorem operatorAmplitude_nonneg (T CF CF₁ CH CM CA L : ℝ)
    (hT : 0 ≤ T) (hCH : 0 ≤ CH) (hCM : 0 ≤ CM) (hCA : 0 ≤ CA) :
    0 ≤ operatorAmplitude T CF CF₁ CH CM CA L := by unfold operatorAmplitude; positivity

theorem forcingAmplitude_nonneg (T CF CF₁ Cf : ℝ)
    (hT : 0 ≤ T) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf) :
    0 ≤ forcingAmplitude T CF CF₁ Cf := by unfold forcingAmplitude; positivity

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L c : ℝ)
  (hc : 0 < c)
  (hcoercive : ∀ v, c*‖v‖^2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v,v⟫_ℝ)

/-- Every actual spatial derivative of the solved mean field satisfies the
factorial bound, with no assumed solution-jet recurrence. -/
theorem solution_translation_gevrey
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hH : ContDiff ℝ ∞ (fun a : Space => translatePath T a H))
    (hM0 : ContDiff ℝ ∞ (fun a : Space => translateOperator a M0))
    (hA : ContDiff ℝ ∞ (fun a : Space => translateOperator a A))
    (f : TimeLp T L2) (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f))
    (Rc R M CF CF₁ CH CM CA Cf : ℝ)
    (hRc : 0 ≤ Rc) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCH : 0 ≤ CH)
    (hCM : 0 ≤ CM) (hCA : 0 ≤ CA) (hCf : 0 ≤ Cf)
    (hM : 1 ≤ M)
    (hMC : c⁻¹*operatorAmplitude T CF CF₁ CH CM CA L ≤ M)
    (hMD : c⁻¹*forcingAmplitude T CF CF₁ Cf ≤ M)
    (hR : 2*M*(Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    (hHb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b H) a‖ ≤ CH*majorant Rc 0 n)
    (hMb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translateOperator b M0) a‖ ≤ CM*majorant Rc 0 n)
    (hAb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translateOperator b A) a‖ ≤ CA*majorant Rc 0 n)
    (d : ℕ) (hfb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b f) a‖ ≤ Cf*majorant R d n)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun a : Space => timeSolenoidalTranslation T a
      (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
        (-(fixedMeanPrimitive T hT F F₁).adjoint f))) x‖ ≤ majorant R (d+1) n := by
  have hRcR : Rc ≤ R := by nlinarith
  have hR0 : 0 ≤ R := hRc.trans hRcR
  have hFbr (k a) : ‖iteratedFDeriv ℝ k (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant R 0 k :=
    (hFb k a).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 k) hCF)
  have hF₁br (k a) : ‖iteratedFDeriv ℝ k (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant R 0 k :=
    (hF₁b k a).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 k) hCF₁)
  have hO : ContDiff ℝ ∞ (fun a : Space => translatedMeanOperator T hT a F F₁ H M0 A L) :=
    contDiff_fixedMeanOperator T hT (fun a => translatePath T a F) (fun a => translatePath T a F₁)
      (fun a => translatePath T a H) (fun a => translateOperator a M0) (fun a => translateOperator a A)
      L hF hF₁ hH hM0 hA
  have hJ : ContDiff ℝ ∞ (fun a : Space => translatedMeanPrimitive T hT a F F₁) :=
    contDiff_fixedMeanPrimitive T hT (fun a => translatePath T a F) (fun a => translatePath T a F₁) hF hF₁
  have hG : ContDiff ℝ ∞ (fun a : Space =>
      -(translatedMeanPrimitive T hT a F F₁).adjoint (timeTranslation T a f)) :=
    (((realAdjoint (U := TimeLp T solenoidalSpace) (E := TimeLp T L2)).contDiff.comp hJ).clm_apply hf).neg
  have hOb (j a) : ‖iteratedFDeriv ℝ (j+1)
      (fun b : Space => translatedMeanOperator T hT b F F₁ H M0 A L) a‖ ≤
      operatorAmplitude T CF CF₁ CH CM CA L*(Rc^(j+1)*((j+1).factorial : ℝ)^2) := by
    have h := fixedMeanOperator_bound T hT (fun a => translatePath T a F)
      (fun a => translatePath T a F₁) (fun a => translatePath T a H)
      (fun a => translateOperator a M0) (fun a => translateOperator a A) L hF hF₁ hH hM0 hA
      Rc CF CF₁ CH CM CA hRc hCF hCF₁ hCH hCM hCA hFb hF₁b hHb hMb hAb (j+1) a
    simpa only [translatedMeanOperator, operatorAmplitude, majorant, Nat.add_zero] using h
  have hGb (k a) : ‖iteratedFDeriv ℝ k (fun b : Space =>
      -(translatedMeanPrimitive T hT b F F₁).adjoint (timeTranslation T b f)) a‖ ≤
      forcingAmplitude T CF CF₁ Cf*majorant R d k :=
    fixedMeanForcing_bound T hT (fun a => translatePath T a F) (fun a => translatePath T a F₁)
      (fun a => timeTranslation T a f) hF hF₁ hf R CF CF₁ Cf hR0 hCF hCF₁ hCf d hFbr hF₁br hfb k a
  have hout := coerciveSolution_gevrey_amplitudes
    (fun a : Space => translatedMeanOperator T hT a F F₁ H M0 A L) (fun _ => c) (fun _ => hc)
    (fun a => translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive)
    (fun a : Space => -(translatedMeanPrimitive T hT a F F₁).adjoint (timeTranslation T a f)) hO hG
    c⁻¹ (operatorAmplitude T CF CF₁ CH CM CA L) (forcingAmplitude T CF CF₁ Cf) M Rc R
    (operatorAmplitude_nonneg T CF CF₁ CH CM CA L hT hCH hCM hCA)
    (forcingAmplitude_nonneg T CF CF₁ Cf hT hCF hCF₁ hCf) hM hMC hMD hRc hR (fun _ => le_rfl)
    hOb d hGb n x
  have heq : (fun a : Space => translatedMeanSolver T hT F F₁ H M0 A L c hc hcoercive a (timeTranslation T a f)) =
      (fun a : Space => timeSolenoidalTranslation T a
        (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
          (-(fixedMeanPrimitive T hT F F₁).adjoint f))) :=
    funext (fun a => translatedMeanSolver_covariance T hT F F₁ H M0 A L c hc hcoercive a f)
  exact (congrArg (fun g : Space → TimeLp T solenoidalSpace => ‖iteratedFDeriv ℝ n g x‖) heq.symm).trans_le hout

end EulerMeanTranslatedGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine all-order derivatives of the cutoff operators, with a fixed support-volume factor. -/

noncomputable section


namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanGradientTest
  EulerMeanCutoffCurl
open scoped ContDiff

/-- Differentiation of a smooth cutoff in one fixed direction has the expected tensor bound. -/
theorem Cutoff.norm_iteratedFDeriv_directional (χ : Cutoff) (v x : Space) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (χ.directional v).field x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n+1) χ.field x‖ := by
  have H := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ χ.field) (c := v) (n := n) (x := x)
    (χ.smooth.fderiv_right (m := ∞) (by simp)).contDiffAt ENat.LEInfty.out
  simpa only [Cutoff.directional, norm_iteratedFDeriv_fderiv] using H

section LinearCutoffOperation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every actual higher derivative moves one direction onto the cutoff itself. -/
theorem cutoffOperation_iteratedFDeriv_succ (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ)
    (χ : Cutoff) (a : Space) (n : ℕ) (m : Fin (n+1) → Space) :
    iteratedFDeriv ℝ (n+1) (fun b : Space => L (χ.translate b)) a m =
      iteratedFDeriv ℝ n
        (fun b : Space => L ((χ.directional (m (Fin.last n))).translate b)) a (Fin.init m) := by
  let F : Space → E := fun b => L (χ.translate b)
  have hF : ContDiff ℝ ∞ F := cutoffOperation_contDiff L hadd hsmul hsub hbound χ
  have hDF : fderiv ℝ F = fun b => cutoffDirectionalMap L hadd hsmul (χ.translate b) :=
    funext fun b => (cutoffOperation_hasFDerivAt L hadd hsmul hsub hbound χ b).fderiv
  have H := (ContinuousLinearMap.apply ℝ E (m (Fin.last n))).iteratedFDeriv_comp_left
    (hF.fderiv_right (m := ∞) (by simp)).contDiffAt (x := a) (i := n) ENat.LEInfty.out
  have He := congrArg (fun G => G (Fin.init m)) H
  change iteratedFDeriv ℝ n (fun b => fderiv ℝ F b (m (Fin.last n))) a (Fin.init m) =
    iteratedFDeriv ℝ n (fderiv ℝ F) a (Fin.init m) (m (Fin.last n)) at He
  change iteratedFDeriv ℝ (n+1) F a m = _
  rw [iteratedFDeriv_succ_apply_right, ← He, hDF]
  simp only [cutoffDirectionalMap_apply, Cutoff.directional_translate]

/-- Uniform pointwise bounds of orders n and n+1 control the actual operator-norm derivative.
The support-volume factor is independent of n. -/
theorem cutoffOperation_iteratedFDeriv_bound (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ)
    (n : ℕ) (χ : Cutoff) (R M₀ M₁ : ℝ) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (h₀ : ∀ x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ M₀)
    (h₁ : ∀ x, ‖iteratedFDeriv ℝ (n+1) χ.field x‖ ≤ M₁) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => L (χ.translate b)) a‖ ≤
      3 * cutoffCurlConstant *
        (M₀ + M₁ * (volume (Metric.closedBall (0 : Space) R)).toReal ^ (1/3 : ℝ)) := by
  induction n generalizing χ M₀ M₁ with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have H := (hbound (χ.translate a)).trans_eq (cutoffBound_translate χ a)
    apply H.trans
    apply cutoffBound_le_of_support χ R M₀ M₁ hM₀ hM₁ hs
    · simpa only [norm_iteratedFDeriv_zero] using h₀
    · intro x
      have hx := h₁ x
      change ‖iteratedFDeriv ℝ 1 χ.field x‖ ≤ M₁ at hx
      rwa [norm_iteratedFDeriv_one] at hx
  | succ n ih =>
    have hC : 0 ≤ 3 * cutoffCurlConstant := mul_nonneg (by norm_num) cutoffCurlConstant_pos.le
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    rw [cutoffOperation_iteratedFDeriv_succ L hadd hsmul hsub hbound]
    have H := ih (χ.directional (m (Fin.last n)))
      (‖m (Fin.last n)‖ * M₀) (‖m (Fin.last n)‖ * M₁)
      (mul_nonneg (norm_nonneg _) hM₀) (mul_nonneg (norm_nonneg _) hM₁)
      ((χ.directional_support _).trans hs)
      (fun x => (χ.norm_iteratedFDeriv_directional (m (Fin.last n)) x n).trans
        (mul_le_mul_of_nonneg_left (h₀ x) (norm_nonneg _)))
      (fun x => (χ.norm_iteratedFDeriv_directional (m (Fin.last n)) x (n+1)).trans
        (mul_le_mul_of_nonneg_left (h₁ x) (norm_nonneg _)))
    calc
      _ ≤ ‖iteratedFDeriv ℝ n
          (fun b : Space => L ((χ.directional (m (Fin.last n))).translate b)) a‖ *
            ∏ i, ‖(Fin.init m) i‖ :=
          (iteratedFDeriv ℝ n
            (fun b : Space => L ((χ.directional (m (Fin.last n))).translate b)) a).le_opNorm (Fin.init m)
      _ ≤ (3 * cutoffCurlConstant *
          (‖m (Fin.last n)‖ * M₀ + ‖m (Fin.last n)‖ * M₁ *
            (volume (Metric.closedBall (0 : Space) R)).toReal ^ (1/3 : ℝ))) *
          ∏ i, ‖(Fin.init m) i‖ := mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.init_def]
        ring

end LinearCutoffOperation

theorem cutoffCurl_iteratedFDeriv_bound (n : ℕ) (χ : Cutoff) (R M₀ M₁ : ℝ)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (h₀ : ∀ x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ M₀)
    (h₁ : ∀ x, ‖iteratedFDeriv ℝ (n+1) χ.field x‖ ≤ M₁) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => cutoffCurl (χ.translate b)) a‖ ≤
      3 * cutoffCurlConstant *
        (M₀ + M₁ * (volume (Metric.closedBall (0 : Space) R)).toReal ^ (1/3 : ℝ)) :=
  cutoffOperation_iteratedFDeriv_bound cutoffCurl cutoffCurl_add cutoffCurl_scale cutoffCurl_sub
    cutoffCurl_norm_le n χ R M₀ M₁ hM₀ hM₁ hs h₀ h₁ a

theorem weakPotential_iteratedFDeriv_bound (n : ℕ) (χ : Cutoff) (R M₀ M₁ : ℝ)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (h₀ : ∀ x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ M₀)
    (h₁ : ∀ x, ‖iteratedFDeriv ℝ (n+1) χ.field x‖ ≤ M₁) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => weakPotential (χ.translate b)) a‖ ≤
      3 * cutoffCurlConstant *
        (M₀ + M₁ * (volume (Metric.closedBall (0 : Space) R)).toReal ^ (1/3 : ℝ)) :=
  cutoffOperation_iteratedFDeriv_bound weakPotential weakPotential_add weakPotential_scale weakPotential_sub
    weakPotential_operatorNorm_le n χ R M₀ M₁ hM₀ hM₁ hs h₀ h₁ a

end EulerMeanBoundary
end
end EulerChunkUnit


