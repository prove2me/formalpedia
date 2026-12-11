-- Prove2me | Definitions.hex_ba.hex_f4.Def_EulerChunk3641_013a2
-- name    : EulerChunk3641_013a2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:07:55.707254+00:00
-- url     : https://prove2.me/theorems/baf40f0b-ee1e-529d-a356-142170aadc66
-- title:
--   EulerChunk3641_013a2
-- statement:
--   EulerChunk3641_013a2 is the next chunk in the Euler comparator development, following the published chunk 012f2. It continues the analytic construction with the same statements and proofs as the staged chunk 013a apart from the updated predecessor import to 012f2.
-- source:
--   Local v4.33.1 port; see handoffs/euler/013a2/chunk_013a2.lean (gate run172).

import Definitions.hex_7e.hex_25.Def_EulerChunk3641_012f2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

section EulerChunkUnit

/-! Genuine time derivatives pass through the reconstructed ordinary spatial representatives. -/

noncomputable section


namespace EulerMeanSmoothRepresentative

open MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerMeanOrdinaryLift
  EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevPointEvaluation
open scoped ContDiff

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem hasDerivAt_submodule_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (f : ℝ → S) (v : S) (t : ℝ) :
    HasDerivAt f v t ↔ HasDerivAt (fun s => (f s : E)) (v : E) t := by
  rw [hasDerivAt_iff_tendsto, hasDerivAt_iff_tendsto]
  rfl

private theorem hasDerivWithinAt_submodule_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (f : ℝ → S) (v : S) (U : Set ℝ) (t : ℝ) :
    HasDerivWithinAt f v U t ↔ HasDerivWithinAt (fun s => (f s : E)) (v : E) U t := by
  rw [hasDerivWithinAt_iff_tendsto, hasDerivWithinAt_iff_tendsto]
  rfl

/-- The derivative of the complete Sobolev array is fixed by the actual finite L² derivative tensors. -/
theorem ordinarySobolev_hasDerivAt (q : ℕ) (u : ℝ → EulerMeanSolenoidal.L2)
    (hu : ∀ t, SmoothOrbit (u t)) (v : EulerMeanSolenoidal.L2) (hv : SmoothOrbit v) (t : ℝ)
    (hjet : ∀ n ≤ q, HasDerivAt
      (fun s => iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a (u s)) 0)
      (iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a v) 0) t) :
    HasDerivAt (fun s => ordinarySobolev q (u s) (hu s)) (ordinarySobolev q v hv) t := by
  apply (hasDerivAt_submodule_iff (sobolevSubspace 1 q).toSubmodule _ _ _).mpr
  apply hasDerivAt_pi.mpr
  intro w
  change HasDerivAt (fun s => (ordinarySobolev q (u s) (hu s)).val w)
    ((ordinarySobolev q v hv).val w) t
  simp_rw [ordinarySobolev_coordinate]
  let L := ordinaryLift.toContinuousLinearMap.comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.1.val => Space) EulerMeanSolenoidal.L2
      (coordinateTuple w.2))
  exact L.hasFDerivAt.comp_hasDerivAt t (hjet w.1.val (Nat.le_of_lt_succ w.1.isLt))

theorem ordinarySobolev_hasDerivWithinAt (q : ℕ) (u : ℝ → EulerMeanSolenoidal.L2)
    (hu : ∀ t, SmoothOrbit (u t)) (v : EulerMeanSolenoidal.L2) (hv : SmoothOrbit v)
    (U : Set ℝ) (t : ℝ)
    (hjet : ∀ n ≤ q, HasDerivWithinAt
      (fun s => iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a (u s)) 0)
      (iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a v) 0) U t) :
    HasDerivWithinAt (fun s => ordinarySobolev q (u s) (hu s)) (ordinarySobolev q v hv) U t := by
  apply (hasDerivWithinAt_submodule_iff (sobolevSubspace 1 q).toSubmodule _ _ _ _).mpr
  apply hasDerivWithinAt_pi.mpr
  intro w
  change HasDerivWithinAt (fun s => (ordinarySobolev q (u s) (hu s)).val w)
    ((ordinarySobolev q v hv).val w) U t
  simp_rw [ordinarySobolev_coordinate]
  let L := ordinaryLift.toContinuousLinearMap.comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.1.val => Space) EulerMeanSolenoidal.L2
      (coordinateTuple w.2))
  exact L.hasFDerivAt.comp_hasDerivWithinAt t (hjet w.1.val (Nat.le_of_lt_succ w.1.isLt))

/-- The actual pointwise time derivative equals the smooth representative of the L² derivative. -/
theorem representative_hasDerivAt (u : ℝ → EulerMeanSolenoidal.L2) (hu : ∀ t, SmoothOrbit (u t))
    (v : EulerMeanSolenoidal.L2) (hv : SmoothOrbit v) (t : ℝ)
    (hjet : ∀ n ≤ 3, HasDerivAt
      (fun s => iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a (u s)) 0)
      (iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a v) 0) t)
    (x : Space) :
    HasDerivAt (fun s => representative (u s) (hu s) x) (representative v hv x) t := by
  have H := (pointEvaluation 1 (x, 0)).hasFDerivAt.comp_hasDerivAt t
    (ordinarySobolev_hasDerivAt 3 u hu v hv t hjet)
  simpa only [Function.comp_def, pointEvaluation_ordinary] using H

theorem representative_hasDerivWithinAt (u : ℝ → EulerMeanSolenoidal.L2)
    (hu : ∀ t, SmoothOrbit (u t)) (v : EulerMeanSolenoidal.L2) (hv : SmoothOrbit v)
    (U : Set ℝ) (t : ℝ)
    (hjet : ∀ n ≤ 3, HasDerivWithinAt
      (fun s => iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a (u s)) 0)
      (iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a v) 0) U t)
    (x : Space) :
    HasDerivWithinAt (fun s => representative (u s) (hu s) x) (representative v hv x) U t := by
  have H := (pointEvaluation 1 (x, 0)).hasFDerivAt.comp_hasDerivWithinAt t
    (ordinarySobolev_hasDerivWithinAt 3 u hu v hv U t hjet)
  simpa only [Function.comp_def, pointEvaluation_ordinary] using H

end EulerMeanSmoothRepresentative
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Commuting actual spatial derivatives with the time derivative

The time integral is a fixed bounded linear map on continuous L² paths.
Differentiating its exact identity in the translation parameter therefore
commutes every spatial jet with the time integral. The resulting finite
Sobolev arrays transfer the actual time derivative to the smooth spatial
representatives.
-/

noncomputable section

namespace EulerMeanPathTimeDerivative

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeContinuousTranslation EulerContinuousTimeIntegral EulerVolterraConvolution
  EulerMeanSmoothRepresentative EulerMeanOrdinaryLift EulerCylinderSobolevSpace
  EulerSobolevPointEvaluation
open scoped ContDiff

private local instance : NormedAddCommGroup L2 := inferInstance
private local instance : NormedSpace ℝ L2 := inferInstance
private local instance : AddCommGroup L2 := (inferInstance : NormedAddCommGroup L2).toAddCommGroup
private local instance : Module ℝ L2 := (inferInstance : NormedSpace ℝ L2).toModule
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2) := inferInstance

/-- The constant path with the same initial value, as an actual bounded linear map. -/
def initialValueMap (T : ℝ) (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T,L2) →L[ℝ] C(Icc (0 : ℝ) T,L2) :=
  (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)).comp
    (ContinuousMap.evalCLM ℝ (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T))

variable (T : ℝ) (hT : 0 ≤ T) (p q : C(Icc (0 : ℝ) T,L2))
  (hder : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)

include hder in
/-- The exact time-integral identity holds after every actual spatial translation. -/
theorem path_integral_identity (a : Space) :
    pathTranslation T a p = initialValueMap T hT (pathTranslation T a p) +
      integral T hT (pathTranslation T a q) := by
  have hd (t : Icc (0 : ℝ) T) :
      HasDerivWithinAt (extendPath T hT (pathTranslation T a p))
        (pathTranslation T a q t) (Icc (0 : ℝ) T) t :=
    (translation a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (hder t)
  apply ContinuousMap.ext
  intro t
  have h := eq_initial_add_integral T hT (pathTranslation T a q)
    (extendPath T hT (pathTranslation T a p)) hd t
  change pathTranslation T a p t = pathTranslation T a p ⟨0, le_rfl, hT⟩ +
    integral T hT (pathTranslation T a q) t
  simpa only [extendPath, projIcc_of_mem hT t.property,
    projIcc_of_mem hT ⟨le_rfl, hT⟩] using h

variable (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p))
  (hq : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a q))

include hder hp hq in
/-- Every genuine spatial jet satisfies the same exact bounded time-integral identity. -/
theorem spatialJetPath_integral_identity (n : ℕ) (v : Fin n → Space) :
    iteratedFDeriv ℝ n (fun a : Space => pathTranslation T a p) 0 v =
      initialValueMap T hT (iteratedFDeriv ℝ n (fun a : Space => pathTranslation T a p) 0 v) +
      integral T hT (iteratedFDeriv ℝ n (fun a : Space => pathTranslation T a q) 0 v) := by
  let P := fun a : Space => pathTranslation T a p
  let Q := fun a : Space => pathTranslation T a q
  let K := initialValueMap T hT
  let J := integral (E := L2) T hT
  have hKP : ContDiff ℝ ∞ (K ∘ P) := K.contDiff.comp hp
  have hJQ : ContDiff ℝ ∞ (J ∘ Q) := J.contDiff.comp hq
  have hfun : P = (K ∘ P)+(J ∘ Q) :=
    funext (fun a => path_integral_identity T hT p q hder a)
  have hD := congrArg (fun g : Space → C(Icc (0 : ℝ) T,L2) => iteratedFDeriv ℝ n g 0 v) hfun
  have hs := congrArg (fun D : Space [×n]→L[ℝ] C(Icc (0 : ℝ) T,L2) => D v)
    (iteratedFDeriv_add_apply (x := (0 : Space))
      (hKP.contDiffAt.of_le ENat.LEInfty.out) (hJQ.contDiffAt.of_le ENat.LEInfty.out))
  have hK := congrArg (fun D : Space [×n]→L[ℝ] C(Icc (0 : ℝ) T,L2) => D v)
    (K.iteratedFDeriv_comp_left (x := (0 : Space)) hp.contDiffAt ENat.LEInfty.out)
  have hJ := congrArg (fun D : Space [×n]→L[ℝ] C(Icc (0 : ℝ) T,L2) => D v)
    (J.iteratedFDeriv_comp_left (x := (0 : Space)) hq.contDiffAt ENat.LEInfty.out)
  exact hD.trans (hs.trans (congrArg₂ (fun x y : C(Icc (0 : ℝ) T,L2) => x+y) hK hJ))

include hder hp hq in
/-- Every actual spatial jet has the time derivative obtained by differentiating q. -/
theorem spatialJetPath_hasDerivWithinAt (n : ℕ) (v : Fin n → Space) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (extendPath T hT (iteratedFDeriv ℝ n (fun a : Space => pathTranslation T a p) 0 v))
      (iteratedFDeriv ℝ n (fun a : Space => pathTranslation T a q) 0 v t) (Icc (0 : ℝ) T) t := by
  let P := iteratedFDeriv ℝ n (fun a : Space => pathTranslation T a p) 0 v
  let Q := iteratedFDeriv ℝ n (fun a : Space => pathTranslation T a q) 0 v
  have heq : P = initialValueMap T hT P + integral T hT Q :=
    spatialJetPath_integral_identity T hT p q hder hp hq n v
  have hd := (integral_hasDerivWithinAt T hT Q t).const_add (P ⟨0, le_rfl, hT⟩)
  have hfun : extendPath T hT P =
      fun r => P ⟨0, le_rfl, hT⟩+extendPath T hT (integral T hT Q) r := by
    funext r
    exact congrArg (fun f : C(Icc (0 : ℝ) T,L2) => f (projIcc 0 T hT r)) heq
  rw [hfun]
  exact hd

private theorem hasDerivWithinAt_submodule_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (f : ℝ → S) (v : S) (U : Set ℝ) (t : ℝ) :
    HasDerivWithinAt f v U t ↔ HasDerivWithinAt (fun s => (f s : E)) (v : E) U t := by
  rw [hasDerivWithinAt_iff_tendsto, hasDerivWithinAt_iff_tendsto]
  rfl

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

include hder hp hq in
/-- The complete finite Sobolev array has the actual time derivative; no
separate mixed-jet assumption is needed. -/
theorem ordinarySobolev_hasDerivWithinAt (k : ℕ) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (fun r => ordinarySobolev k (extendPath T hT p r)
        (pathTranslation_evaluation_contDiff T p hp (projIcc 0 T hT r)))
      (ordinarySobolev k (q t) (pathTranslation_evaluation_contDiff T q hq t))
      (Icc (0 : ℝ) T) t := by
  apply (hasDerivWithinAt_submodule_iff (sobolevSubspace 1 k).toSubmodule _ _ _ _).mpr
  apply hasDerivWithinAt_pi.mpr
  intro w
  have hd := ordinaryLift.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (spatialJetPath_hasDerivWithinAt T hT p q hder hp hq w.1.val (coordinateTuple w.2) t)
  simpa only [ordinarySobolev_coordinate, extendPath,
    path_orbit_tensor_evaluation T p hp, path_orbit_tensor_evaluation T q hq,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, ContinuousMap.evalCLM_apply,
    Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using hd

include hder hp hq in
/-- The smooth ordinary-space representative has the actual classical time
derivative represented by q, including within-interval endpoint derivatives. -/
theorem representative_hasDerivWithinAt (t : Icc (0 : ℝ) T) (x : Space) :
    HasDerivWithinAt
      (fun r => representative (extendPath T hT p r)
        (pathTranslation_evaluation_contDiff T p hp (projIcc 0 T hT r)) x)
      (representative (q t) (pathTranslation_evaluation_contDiff T q hq t) x)
      (Icc (0 : ℝ) T) t := by
  have hd := (pointEvaluation 1 (x, 0)).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (ordinarySobolev_hasDerivWithinAt T hT p q hder hp hq 3 t)
  convert hd using 1 <;> try rfl
  · funext r
    exact (pointEvaluation_ordinary _ _ _).symm
  · exact (pointEvaluation_ordinary _ _ _).symm

end EulerMeanPathTimeDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Classical spatial representatives of the actual mean time evolution

The actual continuous velocity and continuous time derivative have smooth
spatial translation orbits. The bounded time-integral identity commutes
with those spatial derivatives, giving genuine jointly continuous spatial
representatives and their pointwise classical time derivative.
-/

noncomputable section

namespace EulerMeanClassicalSpatialTime

open Set MeasureTheory EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeContinuousTranslation EulerMeanSmoothRepresentative EulerVolterraConvolution
open scoped ContDiff

/-- Actual smooth representatives of a continuous L² path and its genuine
continuous derivative, with no separate mixed-derivative hypothesis. -/
theorem exists_classical_pair (T : ℝ) (hT : 0 ≤ T)
    (p q : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p))
    (hq : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a q))
    (hder : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t) :
    ∃ B Bt : Icc (0 : ℝ) T → Space → Space,
      Continuous (fun z : Icc (0 : ℝ) T × Space => B z.1 z.2) ∧
      Continuous (fun z : Icc (0 : ℝ) T × Space => Bt z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (B t)) ∧ (∀ t, ContDiff ℝ ∞ (Bt t)) ∧
      (∀ t, (p t : Space → Space) =ᵐ[volume] B t) ∧
      (∀ t, (q t : Space → Space) =ᵐ[volume] Bt t) ∧
      ∀ t : Icc (0 : ℝ) T, ∀ x : Space,
        HasDerivWithinAt (fun r => B (projIcc 0 T hT r) x) (Bt t x) (Icc (0 : ℝ) T) t := by
  let B := fun t : Icc (0 : ℝ) T =>
    representative (p t) (pathTranslation_evaluation_contDiff T p hp t)
  let Bt := fun t : Icc (0 : ℝ) T =>
    representative (q t) (pathTranslation_evaluation_contDiff T q hq t)
  refine ⟨B, Bt, path_representative_joint_continuous T p hp,
    path_representative_joint_continuous T q hq,
    path_representative_smooth T p hp, path_representative_smooth T q hq,
    path_representative_ae T p hp, path_representative_ae T q hq, ?_⟩
  intro t x
  exact EulerMeanPathTimeDerivative.representative_hasDerivWithinAt T hT p q hder hp hq t x

end EulerMeanClassicalSpatialTime

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanTimeContinuousTranslation
  EulerMeanCoordinatePath EulerMeanClassicalSpatialTime EulerVolterraConvolution EulerTimeLp
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
  (fC : C(Icc (0 : ℝ) T,L2))

/-- The reconstructed velocity path has its actual continuous derivative
at every time, including within-interval endpoint derivatives. -/
theorem continuousVelocity_hasDerivWithinAt (hTpos : 0 < T)
    (hf : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC)
    (hFTime : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT s.continuousVelocity)
      (s.classicalPhysicalDerivative c hc hLower fC t) (Icc (0 : ℝ) T) t := by
  apply (s.physical_hasDerivWithinAt c hc hLower fC hf hFTime t).congr_of_mem _ t.property
  intro r hr
  change s.continuousVelocity (projIcc 0 T hT r) = s.physicalPath r
  rw [projIcc_of_mem hT hr]
  exact s.continuousVelocity_eq_physicalPath hTpos hFTime ⟨r, hr⟩

/-- Genuine space-time classical mean fields are obtained from the actual
solved coordinate velocity and acceleration orbits. -/
theorem exists_classical_spatial_pair (hTpos : 0 < T)
    (hf : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC)
    (hFTime : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ ∞ (fun a : Space => timeSolenoidalTranslation T a s.acceleration))
    (hfC : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a fC)) :
    ∃ B Bt : Icc (0 : ℝ) T → Space → Space,
      Continuous (fun z : Icc (0 : ℝ) T × Space => B z.1 z.2) ∧
      Continuous (fun z : Icc (0 : ℝ) T × Space => Bt z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (B t)) ∧ (∀ t, ContDiff ℝ ∞ (Bt t)) ∧
      (∀ t : Icc (0 : ℝ) T, (s.physicalPath t : Space → Space) =ᵐ[volume] B t) ∧
      (∀ t, (s.classicalPhysicalDerivative c hc hLower fC t : Space → Space) =ᵐ[volume] Bt t) ∧
      ∀ t : Icc (0 : ℝ) T, ∀ x : Space,
        HasDerivWithinAt (fun r => B (projIcc 0 T hT r) x) (Bt t x) (Icc (0 : ℝ) T) t := by
  have hp := s.continuousVelocity_translation_contDiff
    (s.velocityField_translation_contDiff hF hv)
    (s.velocityDerivative_translation_contDiff hF hF₁ hv ha)
  have hvc := s.coordinateVelocityPath_translation_contDiff hTpos hv ha
  have hq := s.classicalPhysicalDerivative_translation_contDiff c hc hLower fC hF hF₁ hvc hfC
  obtain ⟨B, Bt, hBc, hBtc, hBs, hBts, hBa, hBta, hd⟩ :=
    exists_classical_pair T hT s.continuousVelocity (s.classicalPhysicalDerivative c hc hLower fC)
      hp hq (s.continuousVelocity_hasDerivWithinAt c hc hLower fC hTpos hf hFTime)
  refine ⟨B, Bt, hBc, hBtc, hBs, hBts, ?_, hBta, hd⟩
  intro t
  rw [← s.continuousVelocity_eq_physicalPath hTpos hFTime t]
  exact hBa t

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Admissible raw mean forcing and its actual solved continuous paths

Admissibility consists of literal smooth spatial L² slices and continuity of
their L² spatial jets. All translation regularity below is derived. The
solution paths are obtained by the concrete source inverse in MeanPacketData.
-/

noncomputable section

namespace EulerMeanPacketProvider

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanCoefficients EulerMeanBoundary EulerMeanSourceInverse EulerMeanVariationalInverse
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanTimeContinuousTranslation
  EulerMeanCoordinatePath EulerTimeLp EulerVolterraConvolution EulerPacketProfileRecursion
open scoped ContDiff

/-- Literal raw-field regularity, with no hypothesis on a solved field. -/
structure Forcing (D : Data) (raw : VectorField) where
  slices : ℝ → EulerLpTranslation.SmoothL2Field Space
  jets_continuous : ∀ n, Continuous (fun t : Icc (0 : ℝ) D.T => (slices t).jetLp n)
  path : C(Icc (0 : ℝ) D.T,L2)
  path_eq : ∀ t, path t = (slices t).toLp
  raw_eq : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(x,θ)) = (slices t).field x

namespace Data

variable (D : Data)

theorem opF_orbit : ContDiff ℝ ∞ (fun a : Space => translatePath D.T a D.opF) := by
  simpa only [opF, translatePath_operatorPath] using operatorPathTranslation_contDiff D.T D.F

theorem opF₁_orbit : ContDiff ℝ ∞ (fun a : Space => translatePath D.T a D.opF₁) := by
  simpa only [opF₁, translatePath_operatorPath] using operatorPathTranslation_contDiff D.T D.F₁

theorem opF_initial : D.opF ⟨0, le_rfl, D.T_pos.le⟩ = ContinuousLinearMap.id ℝ L2 := by
  apply ContinuousLinearMap.ext
  intro v
  have hi := D.opInv_left ⟨0, le_rfl, D.T_pos.le⟩ v
  rw [D.opInv_initial] at hi
  exact hi

end Data

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- The genuine Bochner L² class of the prescribed forcing. -/
def lp : TimeLp D.T L2 := pathLp D.T D.T_pos.le G.path

theorem lp_rep : (G.lp : ℝ → L2) =ᵐ[timeMeasure D.T] extendPath D.T D.T_pos.le G.path :=
  pathLp_ae D.T D.T_pos.le G.path

theorem lp_orbit : ContDiff ℝ ∞ (fun a : Space => timeTranslation D.T a G.lp) :=
  EulerMeanForcing.forcing_translation_contDiff D.T G.slices
    (EulerContinuousForcing.spatialJets_memLp D.T D.T_pos.le G.slices G.jets_continuous) G.lp
    (EulerContinuousForcing.forcing_representation D.T D.T_pos.le G.slices G.path G.path_eq G.lp G.lp_rep)

theorem path_orbit : ContDiff ℝ ∞ (fun a : Space => pathTranslation D.T a G.path) :=
  EulerContinuousForcing.forcing_translation_contDiff
    (fun t : Icc (0 : ℝ) D.T => G.slices t) G.jets_continuous G.path G.path_eq

abbrev solution := D.evolution G.lp

/-- Spatial smoothness of the actually solved coordinate velocity. -/
theorem coordinate_orbit : ContDiff ℝ ∞
    (fun a : Space => timeSolenoidalTranslation D.T a G.solution.velocityLp) :=
  EulerMeanSourceSpatialRegularity.velocity_translation_contDiff
    D.T D.T_pos.le D.ℓ D.ℓ_pos D.F D.F₁ D.H D.M0 D.opInv D.Be D.Bc D.L D.r
    D.Be_nonneg D.Bc_nonneg D.L_lower D.r_nonneg D.r_le_quarter D.exterior_lower D.core_lower
    D.opInv_left D.opF_time D.opInv_right D.K D.K_nonneg D.opInv_initial D.curvature_upper D.small
    G.lp G.solution G.lp_orbit

theorem acceleration_orbit : ContDiff ℝ ∞
    (fun a : Space => timeSolenoidalTranslation D.T a G.solution.acceleration) :=
  G.solution.acceleration_orbit_contDiff D.frameLower D.frameLower_pos D.frame_lower
    D.opF_orbit D.opF₁_orbit G.coordinate_orbit G.lp_orbit

theorem coordinatePath_orbit : ContDiff ℝ ∞
    (fun a : Space => coordinatePathTranslation D.T a G.solution.coordinateVelocityPath) :=
  G.solution.coordinateVelocityPath_translation_contDiff D.T_pos G.coordinate_orbit G.acceleration_orbit

abbrev velocityPath := G.solution.continuousVelocity
abbrev accelerationPath := G.solution.classicalAcceleration D.frameLower D.frameLower_pos D.frame_lower G.path
abbrev derivativePath := G.solution.classicalPhysicalDerivative D.frameLower D.frameLower_pos D.frame_lower G.path
abbrev pressureForcePath := G.solution.pressurePath D.frameLower D.frameLower_pos D.frame_lower G.path

theorem velocityPath_orbit : ContDiff ℝ ∞ (fun a : Space => pathTranslation D.T a G.velocityPath) :=
  G.solution.continuousVelocity_translation_contDiff
    (G.solution.velocityField_translation_contDiff D.opF_orbit G.coordinate_orbit)
    (G.solution.velocityDerivative_translation_contDiff D.opF_orbit D.opF₁_orbit
      G.coordinate_orbit G.acceleration_orbit)

theorem accelerationPath_orbit : ContDiff ℝ ∞ (fun a : Space => coordinatePathTranslation D.T a G.accelerationPath) :=
  G.solution.classicalAcceleration_translation_contDiff D.frameLower D.frameLower_pos D.frame_lower G.path
    D.opF_orbit D.opF₁_orbit G.coordinatePath_orbit G.path_orbit

theorem derivativePath_orbit : ContDiff ℝ ∞ (fun a : Space => pathTranslation D.T a G.derivativePath) :=
  G.solution.classicalPhysicalDerivative_translation_contDiff D.frameLower D.frameLower_pos D.frame_lower G.path
    D.opF_orbit D.opF₁_orbit G.coordinatePath_orbit G.path_orbit

theorem pressureForcePath_orbit : ContDiff ℝ ∞ (fun a : Space => pathTranslation D.T a G.pressureForcePath) :=
  G.solution.pressurePath_translation_contDiff D.frameLower D.frameLower_pos D.frame_lower G.path
    D.opF_orbit D.opF₁_orbit G.coordinatePath_orbit G.accelerationPath_orbit G.path_orbit

theorem velocityPath_time : ∀ t : Icc (0 : ℝ) D.T,
    HasDerivWithinAt (extendPath D.T D.T_pos.le G.velocityPath) (G.derivativePath t) (Icc (0 : ℝ) D.T) t :=
  G.solution.continuousVelocity_hasDerivWithinAt D.frameLower D.frameLower_pos D.frame_lower G.path
    D.T_pos G.lp_rep D.opF_time

end Forcing

end EulerMeanPacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine algebraic closure of admissible mean forcing

Admissibility is preserved by finite sums, bounded linear maps, and actual
spatial directional derivatives. Every witness consists of literal smooth
fields and their continuous L² jets; no inverse or equation is assumed.
-/

noncomputable section

namespace EulerMeanPacketProvider

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerPacketPointJets
  EulerPacketProfileRecursion
open scoped ContDiff

namespace Forcing

variable {D : Data} {raw raw' : VectorField}

/-- The time path is constructed from the actual zeroth L² jet. -/
def ofSlices (A : ℝ → SmoothL2Field Space)
    (hA : ∀ n, Continuous (fun t : Icc (0 : ℝ) D.T => (A t).jetLp n))
    (heq : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(x,θ)) = (A t).field x) : Forcing D raw where
  slices := A
  jets_continuous := hA
  path := ⟨fun t => (A t).toLp, continuous_toLp (fun t : Icc (0 : ℝ) D.T => A t) (hA 0)⟩
  path_eq _ := rfl
  raw_eq := heq

def zero (D : Data) : Forcing D (0 : VectorField) :=
  ofSlices (fun _ => zeroField) (fun _ => continuous_const) (fun _ _ _ => rfl)

def add (G : Forcing D raw) (H : Forcing D raw') : Forcing D (raw+raw') :=
  ofSlices (fun t => addField (G.slices t) (H.slices t))
    (continuous_jetLp_addField (fun t : Icc (0 : ℝ) D.T => G.slices t)
      (fun t : Icc (0 : ℝ) D.T => H.slices t) G.jets_continuous H.jets_continuous)
    (fun t x θ => by simp only [Pi.add_apply, G.raw_eq t x θ, H.raw_eq t x θ, addField_field])

/-- Applying a genuine bounded linear map preserves every actual L² jet. -/
def map (G : Forcing D raw) (L : Space →L[ℝ] Space) : Forcing D (fun z => L (raw z)) :=
  ofSlices (fun t => mapField L (G.slices t))
    (continuous_jetLp_mapField L (fun t : Icc (0 : ℝ) D.T => G.slices t) G.jets_continuous)
    (fun t x θ => by simp only [G.raw_eq t x θ, mapField_field])

def smul (G : Forcing D raw) (c : ℝ) : Forcing D (c • raw) :=
  G.map (c • ContinuousLinearMap.id ℝ Space)

def neg (G : Forcing D raw) : Forcing D (-raw) := G.map (-ContinuousLinearMap.id ℝ Space)

/-- The derivative is the ordinary derivative of the prescribed raw field at fixed time and angle. -/
def spatialDerivative (G : Forcing D raw) (v : Space) :
    Forcing D (fun z => fderiv ℝ (fun x => raw (z.1,(x,z.2.2))) z.2.1 v) :=
  ofSlices (fun t => directionalField (G.slices t) v)
    (continuous_jetLp_directionalField (fun t : Icc (0 : ℝ) D.T => G.slices t) G.jets_continuous v)
    (fun t x θ => by
      have he : (fun y => raw (t,(y,θ))) = (G.slices t).field :=
        funext (fun y => G.raw_eq t y θ)
      rw [he]
      rfl)

end Forcing

/-- Every actual finite sum of admissible forcing fields is admissible. -/
theorem admissible_finset_sum {ι : Type*} (D : Data) (s : Finset ι) (raw : ι → VectorField)
    (h : ∀ i ∈ s, Nonempty (Forcing D (raw i))) : Nonempty (Forcing D (∑ i ∈ s, raw i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show Nonempty (Forcing D 0) from ⟨Forcing.zero D⟩)
  | @insert i s his ih =>
    have hi : Nonempty (Forcing D (raw i)) := h i (Finset.mem_insert_self i s)
    have hs : Nonempty (Forcing D (∑ j ∈ s, raw j)) := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert his] using
      (show Nonempty (Forcing D (raw i+∑ j ∈ s, raw j)) from ⟨(Classical.choice hi).add (Classical.choice hs)⟩)

end EulerMeanPacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# A concrete raw-field provider for the mean packet equation

A raw forcing is supplied only through its literal smooth L² slices. The
returned velocity and normalized scalar pressure are constructed by the
actual source variational solve and its genuine classical representatives.
The function is total on raw fields; its PDE contract is proved precisely on
the admissible domain, without a smooth time extension across endpoints.
-/

noncomputable section

namespace EulerMeanPacketProvider

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanCoefficients EulerMeanVariationalInverse EulerMeanScalarPressure
  EulerMeanSmoothRepresentative EulerMeanTimeContinuousTranslation
  EulerMeanPathTimeDerivative EulerTimeLp EulerVolterraConvolution
  EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

namespace Data

/-- A continuous closed-interval retraction, used only to define the raw field outside its domain. -/
def clamp (D : Data) (t : ℝ) : Icc (0 : ℝ) D.T := projIcc 0 D.T D.T_pos.le t

@[simp] theorem clamp_coe (D : Data) (t : Icc (0 : ℝ) D.T) : D.clamp t = t :=
  projIcc_of_mem D.T_pos.le t.property

def inverseFrame (D : Data) (z : Domain) : Space →L[ℝ] Space :=
  D.FInv (D.clamp z.1) z.2.1

def strain (D : Data) (z : Domain) : Space →L[ℝ] Space :=
  D.M.field (D.clamp z.1) z.2.1

end Data

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- Literal velocity returned by the genuine mean inverse. -/
def vector : VectorField := fun z =>
  pathRepresentative D.T G.velocityPath G.velocityPath_orbit (D.clamp z.1) z.2.1

/-- Literal continuous time derivative of the velocity on the source interval. -/
def vectorDerivative : VectorField := fun z =>
  pathRepresentative D.T G.derivativePath G.derivativePath_orbit (D.clamp z.1) z.2.1

/-- The normalized scalar pressure returned by the actual radial construction. -/
def scalar : ScalarField := fun z =>
  pressureScalar D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit
    (D.clamp z.1) z.2.1

/-- The representative of the prescribed forcing is the original raw field, pointwise. -/
theorem forcingRepresentative_eq (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    pathRepresentative D.T G.path G.path_orbit t x = raw (t,(x,θ)) := by
  have hrep : (G.path t : Space → Space) =ᵐ[volume] (G.slices t).field := by
    rw [G.path_eq]
    exact (G.slices t).toLp_ae
  have he := representative_unique (G.path t)
    (pathTranslation_evaluation_contDiff D.T G.path G.path_orbit t) (G.slices t).field
    (G.slices t).smooth.continuous hrep
  exact (congrFun he x).trans (G.raw_eq t x θ).symm

theorem vector_angle_independent (t : ℝ) (x : Space) (θ η : ℝ) :
    G.vector (t,(x,θ)) = G.vector (t,(x,η)) := rfl

theorem scalar_angle_independent (t : ℝ) (x : Space) (θ η : ℝ) :
    G.scalar (t,(x,θ)) = G.scalar (t,(x,η)) := rfl

theorem scalar_normalized (t θ : ℝ) : G.scalar (t,(0,θ)) = 0 :=
  (pressureScalar_spec D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit (D.clamp t)).2.1

/-- Actual spatial and angular regularity at every time. -/
theorem vector_spatial_smooth (t : ℝ) : ContDiff ℝ ∞ (fun y : Space × ℝ => G.vector (t,y)) :=
  (pathRepresentative_smooth D.T G.velocityPath G.velocityPath_orbit (D.clamp t)).comp contDiff_fst

theorem vectorDerivative_spatial_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space × ℝ => G.vectorDerivative (t,y)) :=
  (pathRepresentative_smooth D.T G.derivativePath G.derivativePath_orbit (D.clamp t)).comp contDiff_fst

theorem scalar_spatial_smooth (t : ℝ) : ContDiff ℝ ∞ (fun y : Space × ℝ => G.scalar (t,y)) :=
  (pressureScalar_spec D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit (D.clamp t)).1.comp contDiff_fst

/-- The returned velocity has the genuine within-time derivative at both endpoints too. -/
theorem vector_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    HasDerivWithinAt (fun r => G.vector (r,(x,θ))) (G.vectorDerivative (t,(x,θ)))
      (Icc (0 : ℝ) D.T) t := by
  have ht := representative_hasDerivWithinAt D.T D.T_pos.le G.velocityPath G.derivativePath
    G.velocityPath_time G.velocityPath_orbit G.derivativePath_orbit t x
  simpa only [vector, vectorDerivative, pathRepresentative, Data.clamp, extendPath,
    projIcc_of_mem D.T_pos.le t.property] using ht

/-- The genuine raw mean equation, with the normalized actual scalar pressure. -/
theorem equation (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.vectorDerivative (t,(x,θ))+D.strain (t,(x,θ)) (G.vector (t,(x,θ)))+
      (D.inverseFrame (t,(x,θ))).adjoint (gradient (fun y => G.scalar (t,(y,θ))) x) = raw (t,(x,θ)) := by
  have hp := pressureScalar_equation D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit
    D.T_pos D.opF_time D.M D.strain_equation D.FInv D.inverse_right
    G.velocityPath_orbit G.derivativePath_orbit G.path_orbit t x
  have hp := hp.trans (G.forcingRepresentative_eq t x θ)
  simpa only [vector, vectorDerivative, scalar, Data.strain, Data.inverseFrame, Data.clamp_coe] using hp

end Forcing

/-- A total raw-field operator whose correctness is required on the proved admissible domain. -/
def meanSolve (D : Data) (raw : VectorField) : VectorField × ScalarField := by
  classical
  exact if h : Nonempty (Forcing D raw) then
    let G := Classical.choice h
    (G.vector,G.scalar)
  else (0,0)

theorem meanSolve_of_admissible (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw)) :
    meanSolve D raw = ((Classical.choice h).vector,(Classical.choice h).scalar) := by
  simp only [meanSolve, dif_pos h]

/-- The total provider is backed by an actual source solve on every admissible input. -/
theorem meanSolve_contract (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw)) :
    ∃ bt : VectorField,
      (∀ (t : Icc (0 : ℝ) D.T) x θ,
        HasDerivWithinAt (fun r => (meanSolve D raw).1 (r,(x,θ))) (bt (t,(x,θ))) (Icc (0 : ℝ) D.T) t) ∧
      (∀ (t : Icc (0 : ℝ) D.T) x θ,
        bt (t,(x,θ))+D.strain (t,(x,θ)) ((meanSolve D raw).1 (t,(x,θ)))+
          (D.inverseFrame (t,(x,θ))).adjoint
            (gradient (fun y => (meanSolve D raw).2 (t,(y,θ))) x) = raw (t,(x,θ))) ∧
      (∀ t, ContDiff ℝ ∞ (fun y : Space × ℝ => (meanSolve D raw).1 (t,y))) ∧
      (∀ t, ContDiff ℝ ∞ (fun y : Space × ℝ => (meanSolve D raw).2 (t,y))) ∧
      (∀ t θ, (meanSolve D raw).2 (t,(0,θ)) = 0) := by
  rw [meanSolve_of_admissible D raw h]
  exact ⟨(Classical.choice h).vectorDerivative, (Classical.choice h).vector_hasDerivWithinAt,
    (Classical.choice h).equation, (Classical.choice h).vector_spatial_smooth,
    (Classical.choice h).scalar_spatial_smooth, (Classical.choice h).scalar_normalized⟩

end EulerMeanPacketProvider
end
end EulerChunkUnit


