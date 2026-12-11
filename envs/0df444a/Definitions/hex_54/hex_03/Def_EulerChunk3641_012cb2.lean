-- Prove2me | Definitions.hex_54.hex_03.Def_EulerChunk3641_012cb2
-- name    : EulerChunk3641_012cb2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:15:08.07523+00:00
-- url     : https://prove2.me/theorems/540356f7-7470-5589-8845-34ee3fed5a59
-- title:
--   EulerChunk3641_012cb2
-- statement:
--   EulerChunk3641_012cb2 following gate159 restage off staged handoffs/euler/012cb/chunk_012cb.lean. Euler chunk 012cb successor in topo order after 012ca; predecessor EulerChunk3641_012ca2 is now published (job 69e206d7 PUBLISHED tid 333384b8-6e09-5182-9b74-5d95ebe00f1f, run159 GET-once). L1 import swapped Def_EulerChunk3641_012ca -> Def_EulerChunk3641_012ca2, remaining imports and body byte-identical. Sandbox-validated under Lean v4.33.1 (lake build EXIT0 run159).
-- source:
--   Local v4.33.1 port; see handoffs/euler/012cb2/chunk_012cb2.lean (gate run159).

import Definitions.hex_33.hex_33.Def_EulerChunk3641_012ca2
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
# Genuine spatial estimates for mean acceleration

The coordinate acceleration is recovered through the actual coercive Gram
inverse. Covariance identifies its parameterized solve with spatial
translation of the original field. Consequently the estimates below concern
the real spatial orbit, with no assumed derivatives of the inverse.
-/

noncomputable section

namespace EulerMeanAccelerationGevrey

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanTimeTranslation EulerMeanOperatorTranslation
  EulerMeanVariationalInverse EulerMeanGramTranslation EulerTimeLp EulerVolterraConvolution
  EulerMeanFixedCoefficientRegularity EulerMeanFixedCoefficientGevrey
  EulerTimeLpCoefficientMap EulerTimeLpCoefficientGevrey EulerTimeLpGramInverse
  EulerTimeLpGramGevrey EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
  (v : TimeLp T solenoidalSpace) (f : TimeLp T L2)

/-- The actual acceleration orbit is the actual translated Gram solve. -/
theorem meanAcceleration_orbit_eq :
    (fun a : Space => timeSolenoidalTranslation T a (meanAcceleration T hT F F₁ c hc hLower v f)) =
    fun a : Space => gramSolver T hT (solenoidalFrame T (translatePath T a F)) c hc
      (translatedFrame_lower T F c hLower a)
      (EulerTimeLpAccelerationForcing.forcing T hT
        (fun b => solenoidalFrame T (translatePath T b F))
        (fun b => solenoidalFrame T (translatePath T b F₁))
        (fun b => timeTranslation T b f) (fun b => timeSolenoidalTranslation T b v) a) :=
  funext (fun a => (meanAcceleration_translate T hT a F F₁ c hc hLower v f).symm)

/-- Actual spatial smoothness passes from the solved coordinate velocity to
the acceleration through the proved Gram inverse. -/
theorem meanAcceleration_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : Space => timeSolenoidalTranslation T a v))
    (hf : ContDiff ℝ n (fun a : Space => timeTranslation T a f)) :
    ContDiff ℝ n (fun a : Space =>
      timeSolenoidalTranslation T a (meanAcceleration T hT F F₁ c hc hLower v f)) := by
  let Q := fun a : Space => solenoidalFrame T (translatePath T a F)
  let Q₁ := fun a : Space => solenoidalFrame T (translatePath T a F₁)
  have hQ : ContDiff ℝ n Q := contDiff_solenoidalFrame T (fun a => translatePath T a F) hF
  have hQ₁ : ContDiff ℝ n Q₁ := contDiff_solenoidalFrame T (fun a => translatePath T a F₁) hF₁
  have hg := EulerTimeLpAccelerationForcing.forcing_contDiff T hT Q Q₁
    (fun a => timeTranslation T a f) (fun a => timeSolenoidalTranslation T a v) hQ hQ₁ hf hv
  have hs := gramSolution_contDiff T hT Q c hc (translatedFrame_lower T F c hLower)
    (EulerTimeLpAccelerationForcing.forcing T hT Q Q₁
      (fun a => timeTranslation T a f) (fun a => timeSolenoidalTranslation T a v)) hQ hg
  exact Eq.mpr (congrArg (fun g : Space → TimeLp T solenoidalSpace => ContDiff ℝ n g)
    (meanAcceleration_orbit_eq T hT F F₁ c hc hLower v f)) hs

/-- The genuine acceleration gains one factorial shift relative to its
velocity and forcing inputs, with an explicit polynomial radius condition. -/
theorem meanAcceleration_translation_gevrey
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a v))
    (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f))
    (Rc R CF CF₁ Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hR : 0 ≤ R) (hRcR : Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hstrong : 2*gramCost c CF (3*CF*(Cf+6*CF₁*Cv))*(Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    (d : ℕ)
    (hfb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b f) a‖ ≤ Cf*majorant R d n)
    (hvb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b v) a‖ ≤ Cv*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space =>
      timeSolenoidalTranslation T b (meanAcceleration T hT F F₁ c hc hLower v f)) a‖ ≤
        majorant R (d+1) n := by
  let Q := fun b : Space => solenoidalFrame T (translatePath T b F)
  let Q₁ := fun b : Space => solenoidalFrame T (translatePath T b F₁)
  have hQ : ContDiff ℝ ∞ Q := contDiff_solenoidalFrame T (fun b => translatePath T b F) hF
  have hQ₁ : ContDiff ℝ ∞ Q₁ := contDiff_solenoidalFrame T (fun b => translatePath T b F₁) hF₁
  have hbQ : ∀ k b, ‖iteratedFDeriv ℝ k Q b‖ ≤ CF*majorant Rc 0 k :=
    solenoidalFrame_bound T (fun b => translatePath T b F) hF Rc CF hRc hCF 0 hFb
  have hbQ₁ : ∀ k b, ‖iteratedFDeriv ℝ k Q₁ b‖ ≤ CF₁*majorant Rc 0 k :=
    solenoidalFrame_bound T (fun b => translatePath T b F₁) hF₁ Rc CF₁ hRc hCF₁ 0 hF₁b
  have hbQR (k b) : ‖iteratedFDeriv ℝ k Q b‖ ≤ CF*majorant R 0 k :=
    (hbQ k b).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 k) hCF)
  have hbQ₁R (k b) : ‖iteratedFDeriv ℝ k Q₁ b‖ ≤ CF₁*majorant R 0 k :=
    (hbQ₁ k b).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono Rc R hRc hRcR 0 k) hCF₁)
  let g := EulerTimeLpAccelerationForcing.forcing T hT Q Q₁
    (fun b => timeTranslation T b f) (fun b => timeSolenoidalTranslation T b v)
  have hg : ContDiff ℝ ∞ g := EulerTimeLpAccelerationForcing.forcing_contDiff T hT Q Q₁
    (fun b => timeTranslation T b f) (fun b => timeSolenoidalTranslation T b v) hQ hQ₁ hf hv
  have hgb : ∀ k b, ‖iteratedFDeriv ℝ k g b‖ ≤ (3*CF*(Cf+6*CF₁*Cv))*majorant R d k :=
    EulerTimeLpAccelerationForcing.forcing_bound T hT Q Q₁
      (fun b => timeTranslation T b f) (fun b => timeSolenoidalTranslation T b v)
      hQ hQ₁ hf hv R CF CF₁ Cf Cv hR hCF hCF₁ hCf hCv d hbQR hbQ₁R hfb hvb
  have hs := gramSolution_gevrey T hT Q c hc (translatedFrame_lower T F c hLower) hQ
    Rc CF hRc hCF hbQ g hg (3*CF*(Cf+6*CF₁*Cv)) R (by positivity) hstrong d hgb n a
  exact (congrArg (fun g : Space → TimeLp T solenoidalSpace => ‖iteratedFDeriv ℝ n g a‖)
    (meanAcceleration_orbit_eq T hT F F₁ c hc hLower v f)).trans_le hs

end EulerMeanAccelerationGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Spatial orbit estimates for the actual physical mean fields

Frame multiplication preserves genuine translation regularity and factorial
bounds. These identities apply to the physical velocity, its actual time
derivative, and the pressure residual constructed by the strong mean solve.
-/

noncomputable section

namespace EulerMeanPhysicalTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanTimeTranslation EulerMeanOperatorTranslation
  EulerMeanVariationalInverse EulerTimeLp EulerVolterraConvolution
  EulerMeanFixedCoefficientRegularity EulerMeanFixedCoefficientGevrey
  EulerTimeLpCoefficientMap EulerTimeLpCoefficientGevrey EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)

/-- The actual spatial orbit of a frame product. -/
theorem frameApply_orbit_eq (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (v : TimeLp T solenoidalSpace) :
    (fun a : Space => timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) v)) =
      fun a : Space => timeMultiplier T hT (solenoidalFrame T (translatePath T a F))
        (timeSolenoidalTranslation T a v) :=
  funext (fun a => (frameMultiplier_translate T hT a F v).symm)

/-- Genuine spatial regularity survives multiplication by the actual frame. -/
theorem frameApply_translation_contDiff (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (v : TimeLp T solenoidalSpace) {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : Space => translatePath T a F))
    (hv : ContDiff ℝ n (fun a : Space => timeSolenoidalTranslation T a v)) :
    ContDiff ℝ n (fun a : Space =>
      timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) v)) := by
  have hQ := contDiff_solenoidalFrame T (fun a : Space => translatePath T a F) hF
  have hp := (contDiff_timeMultiplier T hT
    (fun a : Space => solenoidalFrame T (translatePath T a F)) hQ).clm_apply hv
  exact Eq.mpr (congrArg (fun g : Space → TimeLp T L2 => ContDiff ℝ n g)
    (frameApply_orbit_eq T hT F v)) hp

/-- Frame multiplication has one fixed factorial amplitude, independent of order. -/
theorem frameApply_translation_gevrey (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (v : TimeLp T solenoidalSpace)
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hv : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a v))
    (R CF Cv : ℝ) (hR : 0 ≤ R) (hCF : 0 ≤ CF) (hCv : 0 ≤ Cv) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant R 0 n)
    (hvb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b v) a‖ ≤ Cv*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space =>
      timeTranslation T b (timeMultiplier T hT (solenoidalFrame T F) v)) a‖ ≤
        (3*CF*Cv)*majorant R d n := by
  let Q := fun b : Space => solenoidalFrame T (translatePath T b F)
  have hQ : ContDiff ℝ ∞ Q := contDiff_solenoidalFrame T (fun b => translatePath T b F) hF
  have hbQ : ∀ k b, ‖iteratedFDeriv ℝ k Q b‖ ≤ CF*majorant R 0 k :=
    solenoidalFrame_bound T (fun b => translatePath T b F) hF R CF hR hCF 0 hFb
  have hp := clm_apply_bound (fun b => timeMultiplier T hT (Q b))
    (fun b => timeSolenoidalTranslation T b v) (contDiff_timeMultiplier T hT Q hQ) hv
    R CF Cv hR hCF hCv 0 d (timeMultiplier_bound T hT Q hQ R CF hR hCF 0 hbQ) hvb n a
  have hp' : ‖iteratedFDeriv ℝ n (fun b : Space =>
      timeMultiplier T hT (Q b) (timeSolenoidalTranslation T b v)) a‖ ≤
      (3*CF*Cv)*majorant R d n := by simpa only [Nat.zero_add] using hp
  exact (congrArg (fun g : Space → TimeLp T L2 => ‖iteratedFDeriv ℝ n g a‖)
    (frameApply_orbit_eq T hT F v)).trans_le hp'

end EulerMeanPhysicalTranslation

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanPhysicalTranslation
  EulerTimeLp EulerVolterraConvolution EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

theorem velocityDerivative_orbit_eq :
    (fun a : Space => timeTranslation T a s.velocityDerivative) =
      fun a : Space => timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp) +
        timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) s.acceleration) :=
  funext (fun a => (timeTranslation T a).map_add _ _)

theorem pressureResidual_orbit_eq :
    (fun a : Space => timeTranslation T a s.pressureResidual) =
      fun a : Space => timeTranslation T a f -
        timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) s.acceleration) -
        (2 : ℝ) • timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp) := by
  funext a
  change timeTranslation T a (f-timeMultiplier T hT (solenoidalFrame T F) s.acceleration-
    (2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp) = _
  exact ((timeTranslation T a).map_sub _ _).trans
    (congrArg₂ (fun x y : TimeLp T L2 => x-y)
      ((timeTranslation T a).map_sub _ _)
      ((timeTranslation T a).map_smul (2 : ℝ) _))

/-- The physical velocity has the genuine spatial regularity of the coordinate velocity. -/
theorem velocityField_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : Space => translatePath T a F))
    (hv : ContDiff ℝ n (fun a : Space => timeSolenoidalTranslation T a s.velocityLp)) :
    ContDiff ℝ n (fun a : Space => timeTranslation T a s.velocityField) :=
  frameApply_translation_contDiff T hT F s.velocityLp hF hv

/-- This is spatial regularity of the actual time derivative B_t. -/
theorem velocityDerivative_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : Space => timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ n (fun a : Space => timeSolenoidalTranslation T a s.acceleration)) :
    ContDiff ℝ n (fun a : Space => timeTranslation T a s.velocityDerivative) :=
  Eq.mpr (congrArg (fun g : Space → TimeLp T L2 => ContDiff ℝ n g) s.velocityDerivative_orbit_eq)
    ((frameApply_translation_contDiff T hT F₁ s.velocityLp hF₁ hv).add
      (frameApply_translation_contDiff T hT F s.acceleration hF ha))

/-- The actual gradient residual inherits the spatial regularity of the solved fields. -/
theorem pressureResidual_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : Space => timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ n (fun a : Space => timeSolenoidalTranslation T a s.acceleration))
    (hf : ContDiff ℝ n (fun a : Space => timeTranslation T a f)) :
    ContDiff ℝ n (fun a : Space => timeTranslation T a s.pressureResidual) :=
  Eq.mpr (congrArg (fun g : Space → TimeLp T L2 => ContDiff ℝ n g) s.pressureResidual_orbit_eq)
    ((hf.sub (frameApply_translation_contDiff T hT F s.acceleration hF ha)).sub
      ((frameApply_translation_contDiff T hT F₁ s.velocityLp hF₁ hv).const_smul (2 : ℝ)))

/-- A genuine all-order bound for the physical mean velocity. -/
theorem velocityField_translation_gevrey
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hv : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.velocityLp))
    (R CF Cv : ℝ) (hR : 0 ≤ R) (hCF : 0 ≤ CF) (hCv : 0 ≤ Cv) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant R 0 n)
    (hvb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b s.velocityLp) a‖ ≤ Cv*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b s.velocityField) a‖ ≤
      (3*CF*Cv)*majorant R d n :=
  frameApply_translation_gevrey T hT F s.velocityLp hF hv R CF Cv hR hCF hCv d hFb hvb n a

/-- The actual B_t has a fixed polynomial factorial amplitude. -/
theorem velocityDerivative_translation_gevrey
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.acceleration))
    (R CF CF₁ Cv Ca : ℝ) (hR : 0 ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant R 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant R 0 n)
    (hvb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b s.velocityLp) a‖ ≤ Cv*majorant R d n)
    (hab : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b s.acceleration) a‖ ≤ Ca*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b s.velocityDerivative) a‖ ≤
      (3*(CF₁*Cv+CF*Ca))*majorant R d n := by
  have hvreg := frameApply_translation_contDiff T hT F₁ s.velocityLp hF₁ hv
  have hareg := frameApply_translation_contDiff T hT F s.acceleration hF ha
  have hvb' := frameApply_translation_gevrey T hT F₁ s.velocityLp hF₁ hv
    R CF₁ Cv hR hCF₁ hCv d hF₁b hvb
  have hab' := frameApply_translation_gevrey T hT F s.acceleration hF ha
    R CF Ca hR hCF hCa d hFb hab
  have hs := add_bound
    (fun b : Space => timeTranslation T b (timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp))
    (fun b : Space => timeTranslation T b (timeMultiplier T hT (solenoidalFrame T F) s.acceleration))
    hvreg hareg R (3*CF₁*Cv) (3*CF*Ca) d hvb' hab' n a
  exact ((congrArg (fun g : Space → TimeLp T L2 => ‖iteratedFDeriv ℝ n g a‖)
    s.velocityDerivative_orbit_eq).trans_le hs).trans_eq (by ring)

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Uniform-time spatial bounds for the actual mean velocity

The continuous velocity is reconstructed from its actual L² value and actual
L² time derivative. Terminal-primitive uniqueness identifies this path with
the physical velocity already constructed by the strong mean inverse.
-/

noncomputable section

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerMeanTimeContinuousTranslation EulerTimeH1Reconstruction
  EulerTimeLp EulerVolterraConvolution EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The continuous time path constructed from the actual B and B_t. -/
def continuousVelocity : C(Icc (0 : ℝ) T, L2) :=
  reconstruction T hT (s.velocityField, s.velocityDerivative)

/-- This reconstruction is exactly the physical representative, at every time. -/
theorem continuousVelocity_eq_physicalPath (hTpos : 0 < T)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) : s.continuousVelocity t = s.physicalPath t := by
  have hh := s.physical_h1 hF
  exact reconstruction_eq_path T hTpos s.velocityField s.velocityDerivative s.physicalPath
    hh.1 hh.2.1 hh.2.2 t

/-- The actual continuous velocity inherits spatial regularity uniformly in time. -/
theorem continuousVelocity_translation_contDiff {n : ℕ∞ω}
    (hB : ContDiff ℝ n (fun a : Space => timeTranslation T a s.velocityField))
    (hBt : ContDiff ℝ n (fun a : Space => timeTranslation T a s.velocityDerivative)) :
    ContDiff ℝ n (fun a : Space => pathTranslation T a s.continuousVelocity) :=
  reconstruction_translation_contDiff T hT s.velocityField s.velocityDerivative hB hBt

/-- The actual spatial orbit of B(t) is regular for every t, including both endpoints. -/
theorem physicalPath_translation_contDiff (hTpos : 0 < T)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    {n : ℕ∞ω}
    (hB : ContDiff ℝ n (fun a : Space => timeTranslation T a s.velocityField))
    (hBt : ContDiff ℝ n (fun a : Space => timeTranslation T a s.velocityDerivative))
    (t : Icc (0 : ℝ) T) :
    ContDiff ℝ n (fun a : Space => translation a (s.physicalPath t)) := by
  have hp := pathTranslation_evaluation_contDiff T s.continuousVelocity
    (s.continuousVelocity_translation_contDiff hB hBt) t
  have heq : (fun a : Space => translation a (s.continuousVelocity t)) =
      fun a : Space => translation a (s.physicalPath t) :=
    funext (fun a => congrArg (translation a) (s.continuousVelocity_eq_physicalPath hTpos hF t))
  exact Eq.mp (congrArg (fun g : Space → L2 => ContDiff ℝ n g) heq) hp

/-- The actual uniform-time velocity has the explicit H¹ trace amplitude. -/
theorem continuousVelocity_translation_gevrey (hTpos : 0 < T)
    (hB : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a s.velocityField))
    (hBt : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a s.velocityDerivative))
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (d : ℕ)
    (hBb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b s.velocityField) a‖ ≤ C*majorant R d n)
    (hBtb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b s.velocityDerivative) a‖ ≤ D*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => pathTranslation T b s.continuousVelocity) a‖ ≤
      ((T⁻¹*Real.sqrt T)*C+(2*Real.sqrt T)*D)*majorant R d n :=
  reconstruction_translation_gevrey T hTpos s.velocityField s.velocityDerivative
    hB hBt R C D hR hC hD d hBb hBtb n a

/-- Every actual time slice obeys the same bound, with no extra spatial derivative loss. -/
theorem physicalPath_translation_gevrey (hTpos : 0 < T)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hB : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a s.velocityField))
    (hBt : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a s.velocityDerivative))
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (d : ℕ)
    (hBb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b s.velocityField) a‖ ≤ C*majorant R d n)
    (hBtb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b s.velocityDerivative) a‖ ≤ D*majorant R d n)
    (t : Icc (0 : ℝ) T) (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => translation b (s.physicalPath t)) a‖ ≤
      ((T⁻¹*Real.sqrt T)*C+(2*Real.sqrt T)*D)*majorant R d n := by
  have hpath := s.continuousVelocity_translation_contDiff hB hBt
  have hpathb := s.continuousVelocity_translation_gevrey hTpos hB hBt
    R C D hR hC hD d hBb hBtb
  have ht := pathTranslation_evaluation_gevrey T s.continuousVelocity hpath
    R ((T⁻¹*Real.sqrt T)*C+(2*Real.sqrt T)*D) hR (by positivity) d hpathb t n a
  have heq : (fun b : Space => translation b (s.physicalPath t)) =
      fun b : Space => translation b (s.continuousVelocity t) :=
    funext (fun b => congrArg (translation b) (s.continuousVelocity_eq_physicalPath hTpos hF t).symm)
  exact (congrArg (fun g : Space → L2 => ‖iteratedFDeriv ℝ n g a‖) heq).trans_le ht

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Spatial regularity of the actual source mean inverse

Every strong realization of the constructed source solver has the same fixed
coordinate velocity. Its spatial regularity is therefore supplied by the
actual variational inverse, then passed through the proved Gram inverse and
physical frame. No spatial regularity of the unknown fields is assumed.
-/

noncomputable section

namespace EulerMeanSourceSpatialRegularity

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanCoefficients EulerMeanBoundary EulerMeanHarmonic EulerMeanSourceInverse
  EulerMeanVariationalInverse EulerMeanSourceFixedInverse EulerMeanSourceGevrey
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanTimeContinuousTranslation
  EulerMeanGramTranslation EulerMeanAccelerationGevrey EulerTimeLp EulerVolterraConvolution
open scoped NNReal ContDiff

variable (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ)
  (F F₁ H : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (M0 : BoundedSmoothField (Space →L[ℝ] Space)) (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
  (hL : boundaryLocalizationC1*Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4)
  (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : Space, -Be*‖v‖^2 ≤ ⟪M0.field x v,v⟫_ℝ)
  (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v : Space, -Bc*‖v‖^2 ≤ ⟪M0.field x v,v⟫_ℝ)
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (operatorPath T F.field t x) = x)
  (hF : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT (operatorPath T F.field))
      (operatorPath T F₁.field t) (Icc (0 : ℝ) T) t)
  (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), operatorPath T F.field t (FInv t x) = x)
  (K : ℝ) (hK : 0 ≤ K)
  (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t x v, ⟪H.field t x v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2)+Be*T+boundaryLocalizationC2*Bc*r^3*T ≤ 1/2)
  (f : TimeLp T L2)
  (s : StrongMeanEvolution T hT FInv (operatorPath T F.field) (operatorPath T F₁.field)
    (boundaryOperator (scaledCutoff ℓ hℓ)) L
    (sourceMeanSolver T hT ℓ hℓ M0.field M0.field.continuous.aestronglyMeasurable
      ‖M0.field‖₊ M0.field.norm_coe_le_norm Be Bc L r hBe hBc hL hr hrquarter hext hcore
      FInv (operatorPath T H.field) K hK hF0 (operatorPath_quadratic_upper T H.field K hH) hsmall f) f)

include hInv hF hRight

/-- The actual strong velocity is the constructed fixed-coordinate source solve. -/
theorem velocity_eq_sourceCoordinates :
    s.velocityLp = sourceCoordinateSolver T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
      hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall f := by
  have hs := StrongMeanEvolution.velocityLp_eq_meanBackward T hT FInv
    (operatorPath T F.field) (operatorPath T F₁.field) (boundaryOperator (scaledCutoff ℓ hℓ)) L
    (sourceMeanSolver T hT ℓ hℓ M0.field M0.field.continuous.aestronglyMeasurable
      ‖M0.field‖₊ M0.field.norm_coe_le_norm Be Bc L r hBe hBc hL hr hrquarter hext hcore
      FInv (operatorPath T H.field) K hK hF0 (operatorPath_quadratic_upper T H.field K hH) hsmall f)
    f s hInv hF hRight
  exact hs.trans (sourceCoordinateSolver_eq_mean T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
    hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall hRight f).symm

/-- Actual coordinate-velocity spatial regularity follows from the source assumptions. -/
theorem velocity_translation_contDiff
    (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.velocityLp) := by
  have heq := velocity_eq_sourceCoordinates T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
    hBe hBc hL hr hrquarter hext hcore hInv hF hRight K hK hF0 hH hsmall f s
  have horbit : (fun a : Space => timeSolenoidalTranslation T a s.velocityLp) =
      fun a : Space => timeSolenoidalTranslation T a
        (sourceCoordinateSolver T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
          hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall f) :=
    funext (fun a => congrArg (timeSolenoidalTranslation T a) heq)
  exact Eq.mpr (congrArg (fun g : Space → TimeLp T solenoidalSpace => ContDiff ℝ ∞ g) horbit)
    (sourceCoordinateSolver_translation_contDiff T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
      hBe hBc hL hr hrquarter hext hcore hInv hF K hK hF0 hH hsmall f hf)

/-- The actual acceleration has genuine spatial regularity, supplied by the
uniformly coercive translated Gram solve. -/
theorem acceleration_translation_contDiff
    (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.acceleration) := by
  have hFr : ContDiff ℝ ∞ (fun a : Space => translatePath T a (operatorPath T F.field)) := by
    simpa only [translatePath_operatorPath] using operatorPathTranslation_contDiff T F
  have hF₁r : ContDiff ℝ ∞ (fun a : Space => translatePath T a (operatorPath T F₁.field)) := by
    simpa only [translatePath_operatorPath] using operatorPathTranslation_contDiff T F₁
  have hv := velocity_translation_contDiff T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
    hBe hBc hL hr hrquarter hext hcore hInv hF hRight K hK hF0 hH hsmall f s hf
  have heq := s.acceleration_eq_meanAcceleration (meanFrameCoercivity T FInv)
    (meanFrameCoercivity_pos T FInv) (solenoidalFrame_lower T FInv (operatorPath T F.field) hInv)
  have horbit := congrArg (fun v : TimeLp T solenoidalSpace =>
    fun a : Space => timeSolenoidalTranslation T a v) heq
  exact Eq.mpr (congrArg (fun g : Space → TimeLp T solenoidalSpace => ContDiff ℝ ∞ g) horbit)
    (meanAcceleration_translation_contDiff T hT (operatorPath T F.field) (operatorPath T F₁.field)
      (meanFrameCoercivity T FInv) (meanFrameCoercivity_pos T FInv)
      (solenoidalFrame_lower T FInv (operatorPath T F.field) hInv) s.velocityLp f hFr hF₁r hv hf)

/-- Both actual physical fields B and B_t, and their pressure residual, have
smooth spatial translation orbits. -/
theorem physical_translation_contDiff
    (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : Space => timeTranslation T a s.velocityField) ∧
      ContDiff ℝ ∞ (fun a : Space => timeTranslation T a s.velocityDerivative) ∧
      ContDiff ℝ ∞ (fun a : Space => timeTranslation T a s.pressureResidual) := by
  have hFr : ContDiff ℝ ∞ (fun a : Space => translatePath T a (operatorPath T F.field)) := by
    simpa only [translatePath_operatorPath] using operatorPathTranslation_contDiff T F
  have hF₁r : ContDiff ℝ ∞ (fun a : Space => translatePath T a (operatorPath T F₁.field)) := by
    simpa only [translatePath_operatorPath] using operatorPathTranslation_contDiff T F₁
  have hv := velocity_translation_contDiff T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
    hBe hBc hL hr hrquarter hext hcore hInv hF hRight K hK hF0 hH hsmall f s hf
  have ha := acceleration_translation_contDiff T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
    hBe hBc hL hr hrquarter hext hcore hInv hF hRight K hK hF0 hH hsmall f s hf
  exact ⟨s.velocityField_translation_contDiff hFr hv,
    s.velocityDerivative_translation_contDiff hFr hF₁r hv ha,
    s.pressureResidual_translation_contDiff hFr hF₁r hv ha hf⟩

/-- The actual reconstructed velocity has a smooth spatial orbit uniformly in time. -/
theorem continuousVelocity_translation_contDiff
    (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : Space => pathTranslation T a s.continuousVelocity) := by
  have hp := physical_translation_contDiff T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
    hBe hBc hL hr hrquarter hext hcore hInv hF hRight K hK hF0 hH hsmall f s hf
  exact s.continuousVelocity_translation_contDiff hp.1 hp.2.1

/-- Every actual time slice, including the initial slice, has a smooth spatial
translation orbit. -/
theorem physicalPath_translation_contDiff (hTpos : 0 < T)
    (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f)) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (fun a : Space => translation a (s.physicalPath t)) := by
  have hp := physical_translation_contDiff T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
    hBe hBc hL hr hrquarter hext hcore hInv hF hRight K hK hF0 hH hsmall f s hf
  exact s.physicalPath_translation_contDiff hTpos hF hp.1 hp.2.1 t

/-- Each physical time slice has a genuine smooth representative on ordinary R³. -/
theorem physicalPath_smooth_representative (hTpos : 0 < T)
    (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f)) (t : Icc (0 : ℝ) T) :
    ∃ b : Space → Space, ContDiff ℝ ∞ b ∧ (s.physicalPath t : Space → Space) =ᵐ[volume] b :=
  EulerMeanSmoothRepresentative.exists_smooth_representative (s.physicalPath t)
    (physicalPath_translation_contDiff T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r
      hBe hBc hL hr hrquarter hext hcore hInv hF hRight K hK hF0 hH hsmall f s hTpos hf t)

end EulerMeanSourceSpatialRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Ordinary spatial covariance of the mean Gram inverse

These identities act at one actual time slice in ordinary solenoidal L².
They identify the continuous acceleration family with translation of the
original acceleration, including endpoint time values.
-/

noncomputable section

namespace EulerMeanPointwiseGramTranslation

open InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerTransverseGramInverse

private theorem eq_of_translated_inner (a : Space) (x y : solenoidalSpace)
    (h : ∀ v, ⟪x,solenoidalTranslation a v⟫_ℝ = ⟪y,solenoidalTranslation a v⟫_ℝ) : x = y := by
  apply ext_inner_right ℝ
  intro v
  simpa only [solenoidalTranslation_add, add_neg_cancel, solenoidalTranslation_zero] using
    h (solenoidalTranslation (-a) v)

theorem frame_translation (a : Space) (F : L2 →L[ℝ] L2) (v : solenoidalSpace) :
    ((translateOperator a F).comp solenoidalSpace.subtypeL) (solenoidalTranslation a v) =
      translation a ((F.comp solenoidalSpace.subtypeL) v) :=
  translateOperator_translation a F (v : L2)

theorem frameAdjoint_translation (a : Space) (F : L2 →L[ℝ] L2) (f : L2) :
    ((translateOperator a F).comp solenoidalSpace.subtypeL).adjoint (translation a f) =
      solenoidalTranslation a ((F.comp solenoidalSpace.subtypeL).adjoint f) := by
  apply eq_of_translated_inner a
  intro v
  exact (adjoint_inner_left ((translateOperator a F).comp solenoidalSpace.subtypeL)
      (solenoidalTranslation a v) (translation a f)).trans
    ((congrArg (fun z : L2 => ⟪translation a f,z⟫_ℝ) (frame_translation a F v)).trans
      (((translation a).inner_map_map f ((F.comp solenoidalSpace.subtypeL) v)).trans
        ((adjoint_inner_left (F.comp solenoidalSpace.subtypeL) v f).symm.trans
          ((solenoidalTranslation a).inner_map_map ((F.comp solenoidalSpace.subtypeL).adjoint f) v).symm)))

theorem gram_translation (a : Space) (F : L2 →L[ℝ] L2) (v : solenoidalSpace) :
    gram ((translateOperator a F).comp solenoidalSpace.subtypeL) (solenoidalTranslation a v) =
      solenoidalTranslation a (gram (F.comp solenoidalSpace.subtypeL) v) :=
  (congrArg ((translateOperator a F).comp solenoidalSpace.subtypeL).adjoint
    (frame_translation a F v)).trans
      (frameAdjoint_translation a F ((F.comp solenoidalSpace.subtypeL) v))

theorem translated_lower (a : Space) (F : L2 →L[ℝ] L2) (c : ℝ)
    (hF : ∀ v : solenoidalSpace, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    (v : solenoidalSpace) :
    c*‖v‖^2 ≤ ‖((translateOperator a F).comp solenoidalSpace.subtypeL) v‖^2 := by
  have h := hF (solenoidalTranslation (-a) v)
  change c*‖solenoidalTranslation (-a) v‖^2 ≤ ‖F (translation (-a) (v : L2))‖^2 at h
  change c*‖v‖^2 ≤ ‖translation a (F (translation (-a) (v : L2)))‖^2
  simpa only [LinearIsometry.norm_map] using h

theorem gramInverse_translation (a : Space) (F : L2 →L[ℝ] L2) (c : ℝ) (hc : 0 < c)
    (hF : ∀ v : solenoidalSpace, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    (g : solenoidalSpace) :
    gramInverse ((translateOperator a F).comp solenoidalSpace.subtypeL) c hc
        (translated_lower a F c hF) (solenoidalTranslation a g) =
      solenoidalTranslation a (gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF g) := by
  have he := (gram_translation a F (gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF g)).trans
    (congrArg (solenoidalTranslation a) (gram_inverse_apply (F.comp solenoidalSpace.subtypeL) c hc hF g))
  have hi := congrArg (gramInverse ((translateOperator a F).comp solenoidalSpace.subtypeL)
    c hc (translated_lower a F c hF)) he
  exact hi.symm.trans (inverse_gram_apply ((translateOperator a F).comp solenoidalSpace.subtypeL)
    c hc (translated_lower a F c hF)
    (solenoidalTranslation a (gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF g)))

/-- The actual one-time acceleration operator from the strong mean equation. -/
def acceleration (F F₁ : L2 →L[ℝ] L2) (c : ℝ) (hc : 0 < c)
    (hF : ∀ v : solenoidalSpace, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    (v : solenoidalSpace) (f : L2) : solenoidalSpace :=
  gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF
    ((F.comp solenoidalSpace.subtypeL).adjoint (f-(2 : ℝ) • F₁ (v : L2)))

/-- Simultaneously translating all data gives the actual translated acceleration. -/
theorem acceleration_translation (a : Space) (F F₁ : L2 →L[ℝ] L2) (c : ℝ) (hc : 0 < c)
    (hF : ∀ v : solenoidalSpace, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    (v : solenoidalSpace) (f : L2) :
    acceleration (translateOperator a F) (translateOperator a F₁) c hc
        (translated_lower a F c hF) (solenoidalTranslation a v) (translation a f) =
      solenoidalTranslation a (acceleration F F₁ c hc hF v f) := by
  have hr : translation a f-(2 : ℝ) • translateOperator a F₁ (solenoidalTranslation a v : L2) =
      translation a (f-(2 : ℝ) • F₁ (v : L2)) := by
    exact (congrArg (fun z : L2 => translation a f-(2 : ℝ) • z)
      (translateOperator_translation a F₁ (v : L2))).trans
        (((translation a).map_sub f ((2 : ℝ) • F₁ (v : L2))).trans
          (congrArg (fun z : L2 => translation a f-z) ((translation a).map_smul (2 : ℝ) _))).symm
  have hg := (congrArg ((translateOperator a F).comp solenoidalSpace.subtypeL).adjoint hr).trans
    (frameAdjoint_translation a F (f-(2 : ℝ) • F₁ (v : L2)))
  exact (congrArg (gramInverse ((translateOperator a F).comp solenoidalSpace.subtypeL)
      c hc (translated_lower a F c hF)) hg).trans
    (gramInverse_translation a F c hc hF ((F.comp solenoidalSpace.subtypeL).adjoint (f-(2 : ℝ) • F₁ (v : L2))))

end EulerMeanPointwiseGramTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Continuous acceleration from the genuine Gram inverse

A continuous velocity and continuous forcing give an actual continuous
acceleration path through the previously constructed positive Gram inverse.
Its norm and its identification with the strong L² acceleration are proved
directly, for arbitrary complete real Hilbert coefficient spaces.
-/

noncomputable section

namespace EulerContinuousGramAcceleration

open Set MeasureTheory ContinuousLinearMap EulerTimeLp EulerVolterraConvolution
  EulerTransverseGramInverse EulerTransverseGramPath EulerTransverseStrongEstimates

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2)

/-- The actual continuous acceleration recovered from velocity and forcing. -/
def accelerationPath (v : C(Icc (0 : ℝ) T, U)) (f : C(Icc (0 : ℝ) T, E)) :
    C(Icc (0 : ℝ) T, U) :=
  ⟨fun t => gramInverse (Q t) c hc (hQ t)
      ((Q t).adjoint (f t-(2 : ℝ) • Q₁ t (v t))),
    (gramInversePath T Q c hc hQ).continuous.clm_apply
      ((adjointPath T Q).continuous.clm_apply
        (f.continuous.sub ((Q₁.continuous.clm_apply v.continuous).const_smul (2 : ℝ))))⟩

@[simp] theorem accelerationPath_apply (v : C(Icc (0 : ℝ) T, U))
    (f : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    accelerationPath T Q Q₁ c hc hQ v f t =
      gramInverse (Q t) c hc (hQ t) ((Q t).adjoint (f t-(2 : ℝ) • Q₁ t (v t))) := rfl

/-- The strong projected equation holds at every time for this path. -/
theorem accelerationPath_equation (v : C(Icc (0 : ℝ) T, U))
    (f : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    gram (Q t) (accelerationPath T Q Q₁ c hc hQ v f t) =
      (Q t).adjoint (f t-(2 : ℝ) • Q₁ t (v t)) :=
  gram_inverse_apply (Q t) c hc (hQ t) _

/-- The continuous acceleration has the same explicit coefficient bound as the L² inverse. -/
theorem accelerationPath_norm (v : C(Icc (0 : ℝ) T, U))
    (f : C(Icc (0 : ℝ) T, E)) :
    ‖accelerationPath T Q Q₁ c hc hQ v f‖ ≤
      c⁻¹*‖Q‖*(‖f‖+2*‖Q₁‖*‖v‖) := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  have hQv : ‖Q₁ t (v t)‖ ≤ ‖Q₁‖*‖v‖ :=
    ((Q₁ t).le_opNorm _).trans
      (mul_le_mul (Q₁.norm_coe_le_norm t) (v.norm_coe_le_norm t) (norm_nonneg (v t)) (norm_nonneg Q₁))
  have hr : ‖f t-(2 : ℝ) • Q₁ t (v t)‖ ≤ ‖f‖+2*‖Q₁‖*‖v‖ := by
    calc
      _ ≤ ‖f t‖+‖(2 : ℝ) • Q₁ t (v t)‖ := norm_sub_le _ _
      _ = ‖f t‖+2*‖Q₁ t (v t)‖ := by norm_num only [norm_smul, Real.norm_ofNat]
      _ ≤ ‖f‖+2*(‖Q₁‖*‖v‖) :=
        add_le_add (f.norm_coe_le_norm t) (mul_le_mul_of_nonneg_left hQv (by norm_num))
      _ = _ := by ring
  have hAdj : ‖(Q t).adjoint‖ ≤ ‖Q‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using Q.norm_coe_le_norm t
  calc
    _ ≤ ‖gramInverse (Q t) c hc (hQ t)‖ *
        ‖(Q t).adjoint (f t-(2 : ℝ) • Q₁ t (v t))‖ :=
      (gramInverse (Q t) c hc (hQ t)).le_opNorm _
    _ ≤ c⁻¹*(‖Q‖*‖f t-(2 : ℝ) • Q₁ t (v t)‖) :=
      mul_le_mul (gramInverse_norm (Q t) c hc (hQ t))
        (((Q t).adjoint.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hAdj (norm_nonneg _)))
        (norm_nonneg _) (inv_nonneg.mpr hc.le)
    _ ≤ c⁻¹*(‖Q‖*(‖f‖+2*‖Q₁‖*‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (norm_nonneg Q)) (inv_nonneg.mpr hc.le)
    _ = _ := by ring

/-- Every genuine L² strong acceleration with the given continuous data is
almost everywhere this constructed continuous path. -/
theorem accelerationPath_ae (hT : 0 ≤ T) (v a : TimeLp T U) (f : TimeLp T E)
    (vC : C(Icc (0 : ℝ) T, U)) (fC : C(Icc (0 : ℝ) T, E))
    (hv : (v : ℝ → U) =ᵐ[timeMeasure T] extendPath T hT vC)
    (hf : (f : ℝ → E) =ᵐ[timeMeasure T] extendPath T hT fC)
    (heq : ∀ᵐ t ∂timeMeasure T, gram (extendPath T hT Q t) (a t) =
      (extendPath T hT Q t).adjoint (f t-(2 : ℝ) • extendPath T hT Q₁ t (v t))) :
    (a : ℝ → U) =ᵐ[timeMeasure T] extendPath T hT (accelerationPath T Q Q₁ c hc hQ vC fC) := by
  filter_upwards [heq, hv, hf] with t ht hvt hft
  dsimp only [extendPath] at ht hvt hft ⊢
  have hi := congrArg (gramInverse (Q (projIcc 0 T hT t)) c hc (hQ _)) ht
  rw [inverse_gram_apply, hvt, hft] at hi
  exact hi

end EulerContinuousGramAcceleration
end
end EulerChunkUnit


