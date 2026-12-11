-- Prove2me | Definitions.hex_54.hex_b8.Def_EulerChunk3641_012db2
-- name    : EulerChunk3641_012db2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:23:05.362757+00:00
-- url     : https://prove2.me/theorems/54b8ea7d-0ccb-5079-a196-cbdebeb83b66
-- title:
--   EulerChunk3641_012db2
-- statement:
--   EulerChunk3641_012db2 following gate163 restage off staged handoffs/euler/012db/chunk_012db.lean. Euler chunk 012db successor in topo order after 012da; predecessor EulerChunk3641_012da2 is now published (job 2fd72e31 PUBLISHED tid d38904bb-0c61-574c-98de-af14c8658d7c, run163 GET-once). L1 import swapped Def_EulerChunk3641_012da -> Def_EulerChunk3641_012da2, remaining imports and body byte-identical. Sandbox-validated under Lean v4.33.1 (lake build EXIT0 run163).
-- source:
--   Local v4.33.1 port; see handoffs/euler/012db2/chunk_012db2.lean (gate run163).

import Definitions.hex_d3.hex_89.Def_EulerChunk3641_012da2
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
# Actual spatial orbits of continuous mean acceleration

The ordinary solenoidal Gram inverse commutes with simultaneous translation
of its data. This identifies the parameterized continuous solve with the
genuine spatial orbit of the acceleration, including endpoint times.
-/

noncomputable section

namespace EulerMeanContinuousAcceleration

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanVariationalInverse
  EulerMeanTimeContinuousTranslation EulerMeanCoordinatePath EulerMeanGramTranslation
  EulerMeanFixedCoefficientRegularity EulerMeanFixedCoefficientGevrey
  EulerContinuousGramAcceleration EulerContinuousAccelerationGevrey
  EulerTimeLpGramGevrey EulerGevrey
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) := inferInstance

variable (T : ℝ) (F F₁ : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2))
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
  (v : C(Icc (0 : ℝ) T,solenoidalSpace)) (f : C(Icc (0 : ℝ) T,L2))

/-- The continuous mean acceleration constructed at each actual time. -/
def meanAccelerationPath : C(Icc (0 : ℝ) T,solenoidalSpace) :=
  accelerationPath T (solenoidalFrame T F) (solenoidalFrame T F₁) c hc hLower v f

/-- The genuine spatial orbit equals the actual solve with translated data. -/
theorem meanAccelerationPath_orbit_eq :
    (fun a : Space => coordinatePathTranslation T a (meanAccelerationPath T F F₁ c hc hLower v f)) =
      fun a : Space => accelerationPath T (solenoidalFrame T (translatePath T a F))
        (solenoidalFrame T (translatePath T a F₁)) c hc (translatedFrame_lower T F c hLower a)
        (coordinatePathTranslation T a v) (pathTranslation T a f) := by
  funext a
  apply ContinuousMap.ext
  intro t
  exact (EulerMeanPointwiseGramTranslation.acceleration_translation a (F t) (F₁ t)
    c hc (hLower t) (v t) (f t)).symm

/-- Smooth coefficient and data orbits give the actual continuous acceleration orbit. -/
theorem meanAccelerationPath_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : Space => coordinatePathTranslation T a v))
    (hf : ContDiff ℝ n (fun a : Space => pathTranslation T a f)) :
    ContDiff ℝ n (fun a : Space =>
      coordinatePathTranslation T a (meanAccelerationPath T F F₁ c hc hLower v f)) := by
  have hs := acceleration_contDiff T
    (fun a : Space => solenoidalFrame T (translatePath T a F))
    (fun a : Space => solenoidalFrame T (translatePath T a F₁))
    c hc (translatedFrame_lower T F c hLower)
    (fun a : Space => coordinatePathTranslation T a v) (fun a : Space => pathTranslation T a f)
    (contDiff_solenoidalFrame T (fun a => translatePath T a F) hF)
    (contDiff_solenoidalFrame T (fun a => translatePath T a F₁) hF₁) hv hf
  exact Eq.mpr (congrArg (fun g : Space → C(Icc (0 : ℝ) T,solenoidalSpace) => ContDiff ℝ n g)
    (meanAccelerationPath_orbit_eq T F F₁ c hc hLower v f)) hs

/-- All actual spatial acceleration derivatives have a uniform-time bound
with one factorial shift and an explicit polynomial radius condition. -/
theorem meanAccelerationPath_translation_gevrey
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a v))
    (hf : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a f))
    (Rc R CF CF₁ Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hR : 0 ≤ R) (hRcR : Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hstrong : 2*gramCost c CF (3*CF*(Cf+6*CF₁*Cv))*(Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    (d : ℕ)
    (hfb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => pathTranslation T b f) a‖ ≤ Cf*majorant R d n)
    (hvb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => coordinatePathTranslation T b v) a‖ ≤ Cv*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space =>
      coordinatePathTranslation T b (meanAccelerationPath T F F₁ c hc hLower v f)) a‖ ≤
      majorant R (d+1) n := by
  have hs := acceleration_gevrey T
    (fun a : Space => solenoidalFrame T (translatePath T a F))
    (fun a : Space => solenoidalFrame T (translatePath T a F₁))
    c hc (translatedFrame_lower T F c hLower)
    (fun a : Space => coordinatePathTranslation T a v) (fun a : Space => pathTranslation T a f)
    (contDiff_solenoidalFrame T (fun a => translatePath T a F) hF)
    (contDiff_solenoidalFrame T (fun a => translatePath T a F₁) hF₁) hv hf
    Rc R CF CF₁ Cf Cv hRc hR hRcR hCF hCF₁ hCf hCv hstrong
    (solenoidalFrame_bound T (fun b => translatePath T b F) hF Rc CF hRc hCF 0 hFb)
    (solenoidalFrame_bound T (fun b => translatePath T b F₁) hF₁ Rc CF₁ hRc hCF₁ 0 hF₁b)
    d hfb hvb n a
  exact (congrArg (fun g : Space → C(Icc (0 : ℝ) T,solenoidalSpace) => ‖iteratedFDeriv ℝ n g a‖)
    (meanAccelerationPath_orbit_eq T F F₁ c hc hLower v f)).trans_le hs

end EulerMeanContinuousAcceleration
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Uniform-time spatial calculus for the actual physical mean derivative

Multiplication by the actual mean frame commutes with spatial translation.
The continuous physical derivative is the sum of the two actual frame
products, so its smoothness and bounds follow without a new regularity
assumption on the solution.
-/

noncomputable section

namespace EulerMeanContinuousPhysical

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanOperatorTranslation EulerMeanVariationalInverse
  EulerMeanTimeContinuousTranslation EulerMeanCoordinatePath
  EulerMeanFixedCoefficientRegularity EulerMeanFixedCoefficientGevrey
  EulerContinuousTimeIntegral EulerContinuousPathCalculus EulerGevrey
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) := inferInstance

variable (T : ℝ) (F : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2))
  (v : C(Icc (0 : ℝ) T,solenoidalSpace))

/-- The actual continuous frame product has the exact translated product orbit. -/
theorem framePathApply_orbit_eq :
    (fun a : Space => pathTranslation T a (multiplier (solenoidalFrame T F) v)) =
      fun a : Space => multiplier (solenoidalFrame T (translatePath T a F))
        (coordinatePathTranslation T a v) := by
  funext a
  apply ContinuousMap.ext
  intro t
  exact (EulerMeanPointwiseGramTranslation.frame_translation a (F t) (v t)).symm

theorem framePathApply_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : Space => translatePath T a F))
    (hv : ContDiff ℝ n (fun a : Space => coordinatePathTranslation T a v)) :
    ContDiff ℝ n (fun a : Space => pathTranslation T a (multiplier (solenoidalFrame T F) v)) :=
  Eq.mpr (congrArg (fun g : Space → C(Icc (0 : ℝ) T,L2) => ContDiff ℝ n g)
    (framePathApply_orbit_eq T F v))
    (contDiff_apply (fun a => solenoidalFrame T (translatePath T a F))
      (fun a => coordinatePathTranslation T a v)
      (contDiff_solenoidalFrame T (fun a => translatePath T a F) hF) hv)

theorem framePathApply_translation_gevrey
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hv : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a v))
    (R CF Cv : ℝ) (hR : 0 ≤ R) (hCF : 0 ≤ CF) (hCv : 0 ≤ Cv) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant R 0 n)
    (hvb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => coordinatePathTranslation T b v) a‖ ≤ Cv*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => pathTranslation T b (multiplier (solenoidalFrame T F) v)) a‖ ≤
      (3*CF*Cv)*majorant R d n := by
  have h := apply_bound (fun b : Space => solenoidalFrame T (translatePath T b F))
    (fun b : Space => coordinatePathTranslation T b v)
    (contDiff_solenoidalFrame T (fun b => translatePath T b F) hF) hv
    R CF Cv hR hCF hCv 0 d
    (solenoidalFrame_bound T (fun b => translatePath T b F) hF R CF hR hCF 0 hFb) hvb n a
  exact (congrArg (fun g : Space → C(Icc (0 : ℝ) T,L2) => ‖iteratedFDeriv ℝ n g a‖)
    (framePathApply_orbit_eq T F v)).trans_le (by simpa only [Nat.zero_add] using h)

end EulerMeanContinuousPhysical

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanOperatorTranslation EulerMeanTimeContinuousTranslation EulerMeanCoordinatePath
  EulerMeanContinuousPhysical EulerMeanContinuousAcceleration EulerContinuousTimeIntegral
  EulerOperatorGevreyCalculus EulerTimeLp EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
  (fC : C(Icc (0 : ℝ) T,L2))

/-- The original continuous physical derivative is exactly its two frame products. -/
theorem classicalPhysicalDerivative_eq_products :
    s.classicalPhysicalDerivative c hc hLower fC =
      multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath +
      multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC) := by
  apply ContinuousMap.ext
  intro t
  rfl

/-- The actual continuous coordinate acceleration has a smooth spatial orbit. -/
theorem classicalAcceleration_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : Space => coordinatePathTranslation T a s.coordinateVelocityPath))
    (hf : ContDiff ℝ n (fun a : Space => pathTranslation T a fC)) :
    ContDiff ℝ n (fun a : Space => coordinatePathTranslation T a (s.classicalAcceleration c hc hLower fC)) :=
  meanAccelerationPath_translation_contDiff T F F₁ c hc hLower s.coordinateVelocityPath fC hF hF₁ hv hf

/-- The actual continuous B_t has a smooth spatial orbit, derived from the constructed acceleration. -/
theorem classicalPhysicalDerivative_translation_contDiff {n : ℕ∞ω}
    (hF : ContDiff ℝ n (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a : Space => coordinatePathTranslation T a s.coordinateVelocityPath))
    (hf : ContDiff ℝ n (fun a : Space => pathTranslation T a fC)) :
    ContDiff ℝ n (fun a : Space => pathTranslation T a (s.classicalPhysicalDerivative c hc hLower fC)) := by
  have he : (fun a : Space => pathTranslation T a (s.classicalPhysicalDerivative c hc hLower fC)) =
      fun a : Space =>
        pathTranslation T a (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath) +
        pathTranslation T a (multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC)) := by
    funext a
    exact (congrArg (pathTranslation T a) (s.classicalPhysicalDerivative_eq_products c hc hLower fC)).trans
      ((pathTranslation T a).map_add _ _)
  exact Eq.mpr (congrArg (fun g : Space → C(Icc (0 : ℝ) T,L2) => ContDiff ℝ n g) he)
    ((framePathApply_translation_contDiff T F₁ s.coordinateVelocityPath hF₁ hv).add
      (framePathApply_translation_contDiff T F (s.classicalAcceleration c hc hLower fC) hF
        (s.classicalAcceleration_translation_contDiff c hc hLower fC hF hF₁ hv hf)))

/-- Uniform-time derivative estimates pay only the two actual frame-product factors. -/
theorem classicalPhysicalDerivative_translation_gevrey
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a s.coordinateVelocityPath))
    (ha : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation T a (s.classicalAcceleration c hc hLower fC)))
    (R CF CF₁ Cv Ca : ℝ) (hR : 0 ≤ R) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁)
    (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant R 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant R 0 n)
    (hvb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => coordinatePathTranslation T b s.coordinateVelocityPath) a‖ ≤ Cv*majorant R d n)
    (hab : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => coordinatePathTranslation T b (s.classicalAcceleration c hc hLower fC)) a‖ ≤ Ca*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => pathTranslation T b (s.classicalPhysicalDerivative c hc hLower fC)) a‖ ≤
      (3*(CF₁*Cv+CF*Ca))*majorant R d n := by
  have he : (fun b : Space => pathTranslation T b (s.classicalPhysicalDerivative c hc hLower fC)) =
      fun b : Space =>
        pathTranslation T b (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath) +
        pathTranslation T b (multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC)) := by
    funext b
    exact (congrArg (pathTranslation T b) (s.classicalPhysicalDerivative_eq_products c hc hLower fC)).trans
      ((pathTranslation T b).map_add _ _)
  have hb := add_bound
    (fun b : Space => pathTranslation T b (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath))
    (fun b : Space => pathTranslation T b (multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC)))
    (framePathApply_translation_contDiff T F₁ s.coordinateVelocityPath hF₁ hv)
    (framePathApply_translation_contDiff T F (s.classicalAcceleration c hc hLower fC) hF ha)
    R (3*CF₁*Cv) (3*CF*Ca) d
    (framePathApply_translation_gevrey T F₁ s.coordinateVelocityPath hF₁ hv R CF₁ Cv hR hCF₁ hCv d hF₁b hvb)
    (framePathApply_translation_gevrey T F (s.classicalAcceleration c hc hLower fC) hF ha R CF Ca hR hCF hCa d hFb hab) n a
  have hcst : 3*CF₁*Cv+3*CF*Ca = 3*(CF₁*Cv+CF*Ca) := by ring
  exact (congrArg (fun g : Space → C(Icc (0 : ℝ) T,L2) => ‖iteratedFDeriv ℝ n g a‖) he).trans_le
    (by simpa only [hcst] using hb)

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# One-time coefficient absorption for a genuine fixed-Sobolev inverse

Only the given operator coefficients use tensor bounds. Forcing and solved
fields retain their literal fixed-base ordered-word blocks at the same radius.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap EulerGevrey
open scoped ContDiff

/-- For fixed q this is an explicit polynomial in the original inverse,
coefficient, and forcing constants. It has no grade dependence. -/
def inverseBlockCost (ι : Type*) [Fintype ι] (q : ℕ) (I Rc C D : ℝ) : ℝ :=
  1+sobolevInverseCost I (sobolevCoefficientAmplitude ι q Rc C) q*
    (sobolevCoefficientAmplitude ι q Rc C+D)

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The source radius is chosen once from coefficient data; each inverse
application increases the grade by one without changing that radius. -/
theorem inverse_block_gevrey_of_tensor (directions : ι → P)
    (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (A : P → E →L[ℝ] E) (u f : P → E)
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ y, A y (u y) = f y)
    (inverse : P → E →L[ℝ] E) (hleft : ∀ x v, inverse x (A x v) = v)
    (I Rc C D R : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hinv : ∀ x, ‖inverse x‖ ≤ I)
    (hcoeff : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant Rc 0 n)
    (hR : 2*inverseBlockCost ι q I Rc C D*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (d : ℕ) (hforce : ∀ n x, block directions q f n x ≤ D*majorant R d n)
    (n : ℕ) (x : P) : block directions q u n x ≤ majorant R (d+1) n := by
  have hI : 0 ≤ I := (norm_nonneg (inverse x)).trans (hinv x)
  have hB : 0 ≤ sobolevCoefficientAmplitude ι q Rc C :=
    sobolevCoefficientAmplitude_nonneg q Rc C hRc hC
  have hcost := sobolevInverseCost_nonneg I _ hI hB q
  have hM : 1 ≤ inverseBlockCost ι q I Rc C D := by
    unfold inverseBlockCost
    linarith [mul_nonneg hcost (add_nonneg hB hD)]
  have hMC : sobolevInverseCost I (sobolevCoefficientAmplitude ι q Rc C) q*
      sobolevCoefficientAmplitude ι q Rc C ≤ inverseBlockCost ι q I Rc C D := by
    unfold inverseBlockCost
    nlinarith
  have hMD : sobolevInverseCost I (sobolevCoefficientAmplitude ι q Rc C) q*D ≤
      inverseBlockCost ι q I Rc C D := by
    unfold inverseBlockCost
    nlinarith
  apply block_inverse_gevrey directions q A u f hA hu hf heq inverse hleft
    I (sobolevCoefficientAmplitude ι q Rc C) (sobolevCoefficientAmplitude ι q Rc C) D
    (inverseBlockCost ι q I Rc C D) (sobolevCoefficientRadius ι Rc) R
    hB hD hM hMC hMD (sobolevCoefficientRadius_nonneg Rc hRc) hR hinv
    (baseSize_of_tensor_bound directions hd q A hA Rc C hRc hC hcoeff) _ d hforce n x
  intro j y
  simpa only [majorant, Nat.add_zero] using
    coefficientBlock_of_tensor_bound directions hd q A hA Rc C hRc hC hcoeff (j+1) y

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The genuine Bochner Gram inverse in fixed Sobolev word blocks

The coefficient family alone pays a fixed Sobolev cost. The actual right
side and solution are measured in the identical ordered-word blocks.
-/

noncomputable section

namespace EulerTimeLpGramSobolev

open Set InnerProductSpace ContinuousLinearMap EulerTimeLp EulerCoerciveProjection
  EulerTimeLpGramInverse EulerTimeLpGramGevrey EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

/-- Polynomial cost of the actual Gram inverse at one fixed Sobolev order. -/
def gramBlockCost (ι : Type*) [Fintype ι] (q : ℕ) (c Rc C D : ℝ) : ℝ :=
  inverseBlockCost ι q c⁻¹ Rc (3*C^2) D

variable {P U E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

/-- One actual fixed-Hq inverse application spends one shift at the original
radius, uniformly in the input grade and external derivative order. -/
theorem gramSolution_block_gevrey (directions : ι → P)
    (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (Q : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
    (hQ : ContDiff ℝ ∞ Q)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant Rc 0 n)
    (f : P → TimeLp T U) (hf : ContDiff ℝ ∞ f)
    (D R : ℝ) (hD : 0 ≤ D)
    (hR : 2*gramBlockCost ι q c Rc C D*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (d : ℕ) (hbf : ∀ n x, block directions q f n x ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (fun y => gramSolver T hT (Q y) c hc (hLower y) (f y)) n x ≤
      majorant R (d+1) n :=
  inverse_block_gevrey_of_tensor directions hd q (fun y => gramOperator T hT (Q y))
    (fun y => gramSolver T hT (Q y) c hc (hLower y) (f y)) f
    (gramOperator_contDiff T hT Q hQ)
    (gramSolution_contDiff T hT Q c hc hLower f hQ hf) hf
    (fun y => operator_inverse_apply _ c hc (gramOperator_coercive T hT (Q y) c (hLower y)) (f y))
    (fun y => gramSolver T hT (Q y) c hc (hLower y))
    (fun y v => inverse_operator_apply _ c hc (gramOperator_coercive T hT (Q y) c (hLower y)) v)
    c⁻¹ Rc (3*C^2) D R hRc (by positivity) hD
    (fun y => gramSolver_norm T hT (Q y) c hc (hLower y))
    (gramOperator_bound T hT Q hQ Rc C hRc hC hbQ) hR d hbf n x

end EulerTimeLpGramSobolev
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual uniform-time Gram inverse in fixed Sobolev word blocks. -/

noncomputable section

namespace EulerContinuousGramSobolev

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousPathCalculus
  EulerContinuousPathComposition EulerTransverseGramPath EulerContinuousGramPath EulerTimeLpGramSobolev
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {P U E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

/-- The continuous Gram solve is bounded in the same fixed Sobolev order and
external radius as its input, with one factorial shift and a fixed cost. -/
theorem solution_block_gevrey (directions : ι → P)
    (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ) (T : ℝ)
    (Q : P → C(Icc (0 : ℝ) T,U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
    (hQ : ContDiff ℝ ∞ Q)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant Rc 0 n)
    (f : P → C(Icc (0 : ℝ) T,U)) (hf : ContDiff ℝ ∞ f)
    (D R : ℝ) (hD : 0 ≤ D)
    (hR : 2*gramBlockCost ι q c Rc C D*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (d : ℕ) (hbf : ∀ n x, block directions q f n x ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (fun y => solve T (Q y) c hc (hLower y) (f y)) n x ≤
      majorant R (d+1) n := by
  let A := fun y => multiplier (gramPath T (Q y))
  let V := fun y => solve T (Q y) c hc (hLower y) (f y)
  let I := fun y => solve T (Q y) c hc (hLower y)
  have hB := gramPath_contDiff T Q hQ
  have hA : ContDiff ℝ ∞ A := contDiff_multiplier (fun y => gramPath T (Q y)) hB
  have hV : ContDiff ℝ ∞ V := solve_contDiff T c hc Q hLower f hQ hf
  have hAall := multiplier_bound (fun y => gramPath T (Q y)) hB Rc (3*C^2) hRc
    (by positivity) 0 (gramPath_bound T Q hQ Rc C hRc hC hbQ)
  exact inverse_block_gevrey_of_tensor directions hd q A V f hA hV hf
    (fun y => solve_equation T (Q y) c hc (hLower y) (f y)) I
    (fun y => solve_left_inverse T (Q y) c hc (hLower y))
    c⁻¹ Rc (3*C^2) D R hRc (by positivity) hD
    (fun y => solve_norm T (Q y) c hc (hLower y)) hAall hR d hbf n x

end EulerContinuousGramSobolev
end
end EulerChunkUnit

section EulerChunkUnit

/-! Coefficient-only Sobolev costs for the actual acceleration right side. -/

noncomputable section

namespace EulerParameterWordGevrey

open EulerGevrey
open scoped ContDiff

def accelerationBlockAmplitude (ι : Type*) [Fintype ι] (q : ℕ)
    (Rc CA CB Cf Cv : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q Rc CA*
    (Cf+6*sobolevCoefficientAmplitude ι q Rc CB*Cv)

theorem accelerationBlockAmplitude_nonneg {ι : Type*} [Fintype ι] (q : ℕ)
    (Rc CA CB Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv) :
    0 ≤ accelerationBlockAmplitude ι q Rc CA CB Cf Cv := by
  have ha := sobolevCoefficientAmplitude_nonneg (ι := ι) q Rc CA hRc hCA
  have hb := sobolevCoefficientAmplitude_nonneg (ι := ι) q Rc CB hRc hCB
  unfold accelerationBlockAmplitude
  positivity

variable {P E F G ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]

/-- Only coefficient tensors are converted to fixed Sobolev blocks. Neither
the forcing nor velocity radius changes. -/
theorem block_acceleration_forcing_of_tensor (directions : ι → P)
    (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (A : P → E →L[ℝ] F) (B : P → G →L[ℝ] E) (f : P → E) (v : P → G)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (Rc R CA CB Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hbA : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ CA*majorant Rc 0 n)
    (hbB : ∀ n x, ‖iteratedFDeriv ℝ n B x‖ ≤ CB*majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n x, block directions q f n x ≤ Cf*majorant R d n)
    (hbv : ∀ n x, block directions q v n x ≤ Cv*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (fun y => A y (f y-(2 : ℝ) • B y (v y))) n x ≤
      accelerationBlockAmplitude ι q Rc CA CB Cf Cv*majorant R d n :=
  block_acceleration_forcing_gevrey directions q A B f v hA hB hf hv
    (sobolevCoefficientRadius ι Rc) R
    (sobolevCoefficientAmplitude ι q Rc CA) (sobolevCoefficientAmplitude ι q Rc CB)
    Cf Cv (sobolevCoefficientRadius_nonneg Rc hRc) hRcR
    (sobolevCoefficientAmplitude_nonneg q Rc CA hRc hCA)
    (sobolevCoefficientAmplitude_nonneg q Rc CB hRc hCB) hCf hCv
    (coefficientBlock_of_tensor_bound directions hd q A hA Rc CA hRc hCA hbA)
    (coefficientBlock_of_tensor_bound directions hd q B hB Rc CB hRc hCB hbB)
    d hbf hbv n x

end EulerParameterWordGevrey
end
end EulerChunkUnit


