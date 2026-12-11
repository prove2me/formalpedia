-- Prove2me | Definitions.hex_12.hex_a6.Def_EulerChunk3641_013da2
-- name    : EulerChunk3641_013da2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:37:43.921895+00:00
-- url     : https://prove2.me/theorems/12a61530-0b3d-5517-aeb2-5bcc6c80ce6f
-- title:
--   EulerChunk3641_013da2
-- statement:
--   EulerChunk3641_013da2 is a continuation chunk in the Euler mean-packet development, following the published chunk 013cb2. It continues the smooth dependence of the actual fixed-coordinate history, with the same proofs as the staged 013da development repointed to the published 013cb2 predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/euler/013da2/chunk_013da2.lean (gate run189).

import Definitions.hex_fe.hex_c1.Def_EulerChunk3641_013cb2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

section EulerChunkUnit

/-!
# Smooth dependence of the actual fixed-coordinate history

The coercive inverse, Gram inverse and fixed H¹ reconstruction are the actual
ones used in the history solution. Smooth coefficient and forcing parameters
therefore give smooth continuous-time coordinate and physical velocities.
-/

noncomputable section

namespace EulerTransverseFixedEvolution

open Set ContinuousLinearMap InnerProductSpace EulerTimeLp EulerVolterraConvolution
  EulerTimeH1FrameTransport EulerTransverseParameterRegularity EulerTimeLpGramGevrey
  EulerTimeLpGramInverse EulerTimeH1Reconstruction EulerContinuousPathCalculus
open scoped ContDiff

variable {X U E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : X → C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (H : X → C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hPotential : ∀ x t v, ⟪H x t v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2) ≤ 1/2)
  {n : ℕ∞ω} (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) (hH : ContDiff ℝ n H)

include hQ hQ₁ hH

theorem velocityLp_contDiff (f : X → TimeLp T E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => velocityLp T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) :=
  (zeroTraceDerivatives (U := U) T hT).subtypeL.contDiff.comp
    (contDiff_fixedFrameSolution T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH f hf)

theorem accelerationLp_contDiff (f : X → TimeLp T E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => accelerationLp T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) := by
  let v := fun x => velocityLp T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
    K hK (hPotential x) hsmall (f x)
  have hv : ContDiff ℝ n v := velocityLp_contDiff T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ hH f hf
  exact gramSolution_contDiff T hT Q c hc hLower
    (EulerTimeLpAccelerationForcing.forcing T hT Q Q₁ f v) hQ
    (EulerTimeLpAccelerationForcing.forcing_contDiff T hT Q Q₁ f v hQ hQ₁ hf hv)

theorem velocityPath_contDiff (f : X → TimeLp T E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => velocityPath T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) :=
  ((valuePart T hT).contDiff.comp
    (velocityLp_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH f hf)).add
  ((derivativePart T hT).contDiff.comp
    (accelerationLp_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH f hf))

theorem continuousVelocity_contDiff (f : X → C(Icc (0 : ℝ) T,E)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => velocityPath T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (pathLp T hT (f x))) := by
  have hmap : ContDiff ℝ n (pathLpOperator (E := E) T hT) :=
    (pathLpOperator (E := E) T hT).contDiff
  exact velocityPath_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH
    (fun x => pathLp T hT (f x)) (hmap.comp hf)

theorem classicalAcceleration_contDiff (f : X → C(Icc (0 : ℝ) T,E)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => classicalAcceleration T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) :=
  EulerContinuousAccelerationGevrey.acceleration_contDiff T Q Q₁ c hc hLower
    (fun x => velocityPath T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (pathLp T hT (f x))) f hQ hQ₁
    (continuousVelocity_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH f hf) hf

theorem physicalVelocity_contDiff (f : X → C(Icc (0 : ℝ) T,E)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => physicalVelocityPath T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) := by
  exact EulerContinuousPathCalculus.contDiff_apply Q _ hQ
    (continuousVelocity_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH f hf)

theorem physicalDerivative_contDiff (f : X → C(Icc (0 : ℝ) T,E)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => physicalDerivativePath T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
      K hK (hPotential x) hsmall (f x)) :=
  (EulerContinuousPathCalculus.contDiff_apply Q₁ _ hQ₁
    (continuousVelocity_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH f hf)).add
  (EulerContinuousPathCalculus.contDiff_apply Q _ hQ
    (classicalAcceleration_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH f hf))

end EulerTransverseFixedEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual mixed-translation smoothness of the cylinder history

The translated variational problems live on one fixed Hilbert space.
Smoothness follows from their genuine coercive inverses, and exact covariance
identifies that family with the translation orbit of the constructed field.
No regularity assumption is imposed on a solved history field.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerTimeLpBoundedMap EulerVolterraConvolution EulerMeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

private local instance : NormedAddCommGroup (CylinderL2 P U) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P U) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance

omit [CompleteSpace U] [CompleteSpace E] in
theorem frameOrbit_contDiff (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => (D.shifted a.1).frame P) :=
  (fullPathMap (K := Icc (0 : ℝ) T) (E := U) (F := E) P).contDiff.comp
    (hQ.comp contDiff_fst)

omit [CompleteSpace U] [CompleteSpace E] in
theorem frameDerivativeOrbit_contDiff (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => (D.shifted a.1).frameDerivative P) :=
  (fullPathMap (K := Icc (0 : ℝ) T) (E := U) (F := E) P).contDiff.comp
    (hQ₁.comp contDiff_fst)

omit [CompleteSpace U] [CompleteSpace E] in
theorem hessianOrbit_contDiff (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => (D.shifted a.1).hessian P) :=
  (fullPathMap (K := Icc (0 : ℝ) T) (E := E) (F := E) P).contDiff.comp
    (hH.comp contDiff_fst)

theorem accelerationLp_translation (a : LiftTangent) (f : TimeLp T (CylinderL2 P E)) :
    (D.shifted a.1).accelerationLp P (timeLift T (translate P a).toContinuousLinearMap f) =
      timeLift T (translate P a).toContinuousLinearMap (D.accelerationLp P f) :=
  D.accelerationLp_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (D.shifted_frame P a) (D.shifted_frameDerivative P a)
    (D.shifted_frame_back P a) (D.shifted_frameDerivative_back P a) (D.shifted_hessian P a) f

variable (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q))
  (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁))
  (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H))

include hQ hQ₁ hH

theorem velocityLp_orbit_contDiff (f : TimeLp T (CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => timeLift T (translate P a).toContinuousLinearMap f)) :
    ContDiff ℝ ∞ (fun a => timeLift T (translate P a).toContinuousLinearMap (D.velocityLp P f)) := by
  let g : LiftTangent → TimeLp T (CylinderL2 P E) :=
    fun a => timeLift T (translate P a).toContinuousLinearMap f
  change ContDiff ℝ ∞ g at hf
  have hs := EulerTransverseFixedEvolution.velocityLp_contDiff
    (X := LiftTangent) (U := CylinderL2 P U) (E := CylinderL2 P E) (n := ∞) T D.time_pos.le
    (fun a : LiftTangent => (D.shifted a.1).frame P)
    (fun a : LiftTangent => (D.shifted a.1).frameDerivative P)
    (fun a : LiftTangent => (D.shifted a.1).hessian P)
    D.lower D.lower_pos (fun a => (D.shifted a.1).frame_lower P)
    (fun a => (D.shifted a.1).frame_derivative P)
    D.potential D.potential_nonneg (fun a => (D.shifted a.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
    g hf
  convert hs using 1
  funext a
  exact (D.velocityLp_translation P a f).symm

theorem accelerationLp_orbit_contDiff (f : TimeLp T (CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => timeLift T (translate P a).toContinuousLinearMap f)) :
    ContDiff ℝ ∞ (fun a => timeLift T (translate P a).toContinuousLinearMap (D.accelerationLp P f)) := by
  let g : LiftTangent → TimeLp T (CylinderL2 P E) :=
    fun a => timeLift T (translate P a).toContinuousLinearMap f
  change ContDiff ℝ ∞ g at hf
  have hs := EulerTransverseFixedEvolution.accelerationLp_contDiff
    (X := LiftTangent) (U := CylinderL2 P U) (E := CylinderL2 P E) (n := ∞) T D.time_pos.le
    (fun a : LiftTangent => (D.shifted a.1).frame P)
    (fun a : LiftTangent => (D.shifted a.1).frameDerivative P)
    (fun a : LiftTangent => (D.shifted a.1).hessian P)
    D.lower D.lower_pos (fun a => (D.shifted a.1).frame_lower P)
    (fun a => (D.shifted a.1).frame_derivative P)
    D.potential D.potential_nonneg (fun a => (D.shifted a.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
    g hf
  convert hs using 1
  funext a
  exact (D.accelerationLp_translation P a f).symm

theorem velocityPath_orbit_contDiff (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f)) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (D.velocityPath P (pathLp T D.time_pos.le f))) := by
  have hs := EulerTransverseFixedEvolution.continuousVelocity_contDiff T D.time_pos.le
    (fun a : LiftTangent => (D.shifted a.1).frame P)
    (fun a : LiftTangent => (D.shifted a.1).frameDerivative P)
    (fun a : LiftTangent => (D.shifted a.1).hessian P)
    D.lower D.lower_pos (fun a => (D.shifted a.1).frame_lower P)
    (fun a => (D.shifted a.1).frame_derivative P)
    D.potential D.potential_nonneg (fun a => (D.shifted a.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
    (fun a => pathTranslate P a f) hf
  convert hs using 1
  funext a
  apply ContinuousMap.ext
  intro t
  exact (D.continuousVelocity_translation P a f t).symm

theorem accelerationPath_orbit_contDiff (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f)) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (D.accelerationPath P f)) := by
  have hs := EulerTransverseFixedEvolution.classicalAcceleration_contDiff T D.time_pos.le
    (fun a : LiftTangent => (D.shifted a.1).frame P)
    (fun a : LiftTangent => (D.shifted a.1).frameDerivative P)
    (fun a : LiftTangent => (D.shifted a.1).hessian P)
    D.lower D.lower_pos (fun a => (D.shifted a.1).frame_lower P)
    (fun a => (D.shifted a.1).frame_derivative P)
    D.potential D.potential_nonneg (fun a => (D.shifted a.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
    (fun a => pathTranslate P a f) hf
  convert hs using 1
  funext a
  apply ContinuousMap.ext
  intro t
  exact (D.accelerationPath_translation P a f t).symm

theorem physicalVelocity_orbit_contDiff (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f)) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (D.physicalVelocity P f)) := by
  have hs := EulerTransverseFixedEvolution.physicalVelocity_contDiff T D.time_pos.le
    (fun a : LiftTangent => (D.shifted a.1).frame P)
    (fun a : LiftTangent => (D.shifted a.1).frameDerivative P)
    (fun a : LiftTangent => (D.shifted a.1).hessian P)
    D.lower D.lower_pos (fun a => (D.shifted a.1).frame_lower P)
    (fun a => (D.shifted a.1).frame_derivative P)
    D.potential D.potential_nonneg (fun a => (D.shifted a.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
    (fun a => pathTranslate P a f) hf
  convert hs using 1
  funext a
  apply ContinuousMap.ext
  intro t
  exact (D.physicalVelocity_translation P a f t).symm

theorem physicalDerivative_orbit_contDiff (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f)) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (D.physicalDerivative P f)) := by
  have hs := EulerTransverseFixedEvolution.physicalDerivative_contDiff T D.time_pos.le
    (fun a : LiftTangent => (D.shifted a.1).frame P)
    (fun a : LiftTangent => (D.shifted a.1).frameDerivative P)
    (fun a : LiftTangent => (D.shifted a.1).hessian P)
    D.lower D.lower_pos (fun a => (D.shifted a.1).frame_lower P)
    (fun a => (D.shifted a.1).frame_derivative P)
    D.potential D.potential_nonneg (fun a => (D.shifted a.1).hessian_upper P) D.small
    (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
    (fun a => pathTranslate P a f) hf
  convert hs using 1
  funext a
  apply ContinuousMap.ext
  intro t
  exact (D.physicalDerivative_translation P a f t).symm

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Spatial support is preserved by the actual zero-endpoint history inverse. -/

noncomputable section

namespace EulerLpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpSupportedSubspace EulerLpCylinderPaths

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set Space) (hS : MeasurableSet S)

def spatialCutoff : CylinderL2 P V →L[ℝ] CylinderL2 P V :=
  cutoffOperator (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)

theorem spatialCutoff_norm : ‖spatialCutoff (V := V) P S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  change ‖cutoff (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS) u‖ ≤ 1*‖u‖
  simpa only [one_mul] using cutoff_norm (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS) u

theorem spatialCutoff_fix (u : CylinderL2 P V) :
    u ∈ Supported P V S hS ↔ spatialCutoff P S hS u = u :=
  (mem_supportedSpace_iff (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS) u).trans eq_comm

theorem spatialCutoff_adjoint [CompleteSpace V] :
    (spatialCutoff (V := V) P S hS).adjoint = spatialCutoff P S hS :=
  cutoffOperator_adjoint (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
theorem spatialCutoff_path_fix (f : C(K,CylinderL2 P V))
    (hf : ∀ t, f t ∈ Supported P V S hS) :
    (spatialCutoff P S hS).compLeftContinuous ℝ K f = f := by
  apply ContinuousMap.ext
  intro t
  exact (spatialCutoff_fix P S hS (f t)).1 (hf t)

end EulerLpCylinderTranslation

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerLpCylinderPaths EulerLpSupportedSubspace EulerTimeLp EulerTimeLpBoundedMap

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E) (S : Set Space) (hS : MeasurableSet S)

omit [CompleteSpace U] [CompleteSpace E] in
theorem frame_cutoff (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.frame P t (spatialCutoff P S hS u) = spatialCutoff P S hS (D.frame P t u) :=
  EulerLpOperatorField.full_cutoff (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (fieldLift P (D.Q t)) u

omit [CompleteSpace U] [CompleteSpace E] in
theorem frameDerivative_cutoff (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.frameDerivative P t (spatialCutoff P S hS u) = spatialCutoff P S hS (D.frameDerivative P t u) :=
  EulerLpOperatorField.full_cutoff (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (fieldLift P (D.Q₁ t)) u

omit [CompleteSpace U] [CompleteSpace E] in
theorem hessian_cutoff (t : Icc (0 : ℝ) T) (u : CylinderL2 P E) :
    D.hessian P t (spatialCutoff P S hS u) = spatialCutoff P S hS (D.hessian P t u) :=
  EulerLpOperatorField.full_cutoff (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (fieldLift P (D.H t)) u

theorem frame_cutoff_back (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.frame P t ((spatialCutoff P S hS).adjoint u) =
      (spatialCutoff P S hS).adjoint (D.frame P t u) := by
  rw [spatialCutoff_adjoint,spatialCutoff_adjoint]
  exact D.frame_cutoff P S hS t u

theorem frameDerivative_cutoff_back (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.frameDerivative P t ((spatialCutoff P S hS).adjoint u) =
      (spatialCutoff P S hS).adjoint (D.frameDerivative P t u) := by
  rw [spatialCutoff_adjoint,spatialCutoff_adjoint]
  exact D.frameDerivative_cutoff P S hS t u

theorem velocityLp_cutoff (f : TimeLp T (CylinderL2 P E)) :
    D.velocityLp P (timeLift T (spatialCutoff P S hS) f) =
      timeLift T (spatialCutoff P S hS) (D.velocityLp P f) :=
  D.velocityLp_intertwines P D (spatialCutoff P S hS) (spatialCutoff P S hS)
    (D.frame_cutoff P S hS) (D.frameDerivative_cutoff P S hS)
    (D.frame_cutoff_back P S hS) (D.frameDerivative_cutoff_back P S hS)
    (D.hessian_cutoff P S hS) f

theorem velocityPath_cutoff (f : TimeLp T (CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    D.velocityPath P (timeLift T (spatialCutoff P S hS) f) t =
      spatialCutoff P S hS (D.velocityPath P f t) :=
  D.velocityPath_intertwines P D (spatialCutoff P S hS) (spatialCutoff P S hS)
    (D.frame_cutoff P S hS) (D.frameDerivative_cutoff P S hS)
    (D.frame_cutoff_back P S hS) (D.frameDerivative_cutoff_back P S hS)
    (D.hessian_cutoff P S hS) f t

variable (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
  (hf : ∀ t, f t ∈ Supported P E S hS)

include hf in
theorem velocityPath_supported (t : Icc (0 : ℝ) T) :
    D.velocityPath P (pathLp T D.time_pos.le f) t ∈ Supported P U S hS := by
  apply (spatialCutoff_fix P S hS _).2
  have h := D.continuousVelocity_intertwines P D (spatialCutoff P S hS) (spatialCutoff P S hS)
    (D.frame_cutoff P S hS) (D.frameDerivative_cutoff P S hS)
    (D.frame_cutoff_back P S hS) (D.frameDerivative_cutoff_back P S hS)
    (D.hessian_cutoff P S hS) f t
  rw [spatialCutoff_path_fix P S hS f hf] at h
  exact h.symm

include hf in
theorem accelerationPath_supported (t : Icc (0 : ℝ) T) :
    D.accelerationPath P f t ∈ Supported P U S hS := by
  apply (spatialCutoff_fix P S hS _).2
  have h := D.accelerationPath_intertwines P D (spatialCutoff P S hS) (spatialCutoff P S hS)
    (D.frame_cutoff P S hS) (D.frameDerivative_cutoff P S hS)
    (D.frame_cutoff_back P S hS) (D.frameDerivative_cutoff_back P S hS)
    (D.hessian_cutoff P S hS) f t
  rw [spatialCutoff_path_fix P S hS f hf] at h
  exact h.symm

include hf in
theorem physicalVelocity_supported (t : Icc (0 : ℝ) T) :
    D.physicalVelocity P f t ∈ Supported P E S hS := by
  apply (spatialCutoff_fix P S hS _).2
  have h := D.physicalVelocity_intertwines P D (spatialCutoff P S hS) (spatialCutoff P S hS)
    (D.frame_cutoff P S hS) (D.frameDerivative_cutoff P S hS)
    (D.frame_cutoff_back P S hS) (D.frameDerivative_cutoff_back P S hS)
    (D.hessian_cutoff P S hS) f t
  rw [spatialCutoff_path_fix P S hS f hf] at h
  exact h.symm

include hf in
theorem physicalDerivative_supported (t : Icc (0 : ℝ) T) :
    D.physicalDerivative P f t ∈ Supported P E S hS := by
  apply (spatialCutoff_fix P S hS _).2
  have h := D.physicalDerivative_intertwines P D (spatialCutoff P S hS) (spatialCutoff P S hS)
    (D.frame_cutoff P S hS) (D.frameDerivative_cutoff P S hS)
    (D.frame_cutoff_back P S hS) (D.frameDerivative_cutoff_back P S hS)
    (D.hessian_cutoff P S hS) f t
  rw [spatialCutoff_path_fix P S hS f hf] at h
  exact h.symm

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint reflection for arbitrary Hilbert-valued cylinder fields and their actual supported spaces. -/

noncomputable section

namespace EulerCylinderFieldReflection

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular EulerLpSupportedSubspace
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

section Basic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def reflection : CylinderL2 P V →ₗᵢ[ℝ] CylinderL2 P V :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : LiftDomain P => -x)
    (EulerCylinderReflection.measurePreserving_reflection P)

theorem reflection_ae (u : CylinderL2 P V) :
    reflection P u =ᵐ[liftMeasure P] fun x => u (-x) :=
  Lp.coeFn_compMeasurePreserving u (EulerCylinderReflection.measurePreserving_reflection P)

theorem reflection_involutive (u : CylinderL2 P V) : reflection P (reflection P u) = u := by
  apply Lp.ext
  filter_upwards [reflection_ae P (reflection P u),
    (EulerCylinderReflection.measurePreserving_reflection P).quasiMeasurePreserving.ae
      (reflection_ae P u)] with x h₁ h₂
  simp only [h₁,h₂,neg_neg]

theorem reflection_of_representative (u : CylinderL2 P V) (f : LiftDomain P → V)
    (hf : u =ᵐ[liftMeasure P] f) (c : ℝ) (hc : ∀ x, f (-x) = c • f x) :
    reflection P u = c • u := by
  apply Lp.ext
  filter_upwards [reflection_ae P u,
    (EulerCylinderReflection.measurePreserving_reflection P).quasiMeasurePreserving.ae hf,
    Lp.coeFn_smul c u, hf] with x hr hn hs he
  rw [hr,hn,hc,hs,Pi.smul_apply,he]

theorem representative_of_reflection (u : CylinderL2 P V) (f : LiftDomain P → V)
    (hf : u =ᵐ[liftMeasure P] f) (hcont : Continuous f) (c : ℝ)
    (hc : reflection P u = c • u) (x : LiftDomain P) : f (-x) = c • f x := by
  have he : (fun y => f (-y)) =ᵐ[liftMeasure P] (fun y => c • f y) := by
    filter_upwards [reflection_ae P u,
      (EulerCylinderReflection.measurePreserving_reflection P).quasiMeasurePreserving.ae hf,
      Lp.coeFn_smul c u, hf] with y hr hn hs hy
    rw [hc] at hr
    rw [hs,Pi.smul_apply,hy,hn] at hr
    exact hr.symm
  exact congrFun (Measure.eq_of_ae_eq he (hcont.comp continuous_neg) (continuous_const.smul hcont)) x

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def pathReflection : C(K,CylinderL2 P V) →L[ℝ] C(K,CylinderL2 P V) :=
  (reflection P).toContinuousLinearMap.compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem pathReflection_apply (u : C(K,CylinderL2 P V)) (t : K) :
    pathReflection P u t = reflection P (u t) := rfl

end Basic

section Coefficients

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem reflection_fullOperator (A : Space →ᵇ E →L[ℝ] F)
    (hA : ∀ x, A (-x) = A x) (u : CylinderL2 P E) :
    reflection P (fullOperatorMap P A u) = fullOperatorMap P A (reflection P u) := by
  apply Lp.ext
  filter_upwards [reflection_ae P (fullOperatorMap P A u),
    (EulerCylinderReflection.measurePreserving_reflection P).quasiMeasurePreserving.ae
      (EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P A) u),
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P A) (reflection P u),
    reflection_ae P u] with x hr hn hf hu
  change fullOperatorMap P A u (-x) = A (-x.1) (u (-x)) at hn
  change fullOperatorMap P A (reflection P u) x = A x.1 (reflection P u x) at hf
  rw [hr,hn,hf,hu,hA]

end Coefficients

section Supported

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set Space) (hS : MeasurableSet S) (hSym : ∀ x, -x ∈ S ↔ x ∈ S)

include hSym in
theorem reflection_mem (u : Supported P V S hS) :
    reflection P (u : CylinderL2 P V) ∈ Supported P V S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS) _).mpr
  filter_upwards [reflection_ae P (u : CylinderL2 P V),
    (EulerCylinderReflection.measurePreserving_reflection P).quasiMeasurePreserving.ae
      ((mem_supportedSpace_ae (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)
        (u : CylinderL2 P V)).mp u.property)] with x hr hu hx
  rw [hr]
  apply hu
  intro hn
  exact hx ((hSym x.1).mp hn)

def supportedReflection : Supported P V S hS →L[ℝ] Supported P V S hS :=
  ((reflection P).toContinuousLinearMap.comp (Supported P V S hS).subtypeL).codRestrict
    (Supported P V S hS) (reflection_mem P S hS hSym)

@[simp] theorem supportedReflection_coe (u : Supported P V S hS) :
    (supportedReflection P S hS hSym u : CylinderL2 P V) = reflection P (u : CylinderL2 P V) := rfl

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def supportedPathReflection : C(K,Supported P V S hS) →L[ℝ] C(K,Supported P V S hS) :=
  (supportedReflection P S hS hSym).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem supportedPathReflection_apply (u : C(K,Supported P V S hS)) (t : K) :
    supportedPathReflection P S hS hSym u t = supportedReflection P S hS hSym (u t) := rfl

end Supported

section SupportedCoefficients

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (S : Set Space) (hS : MeasurableSet S) (hSym : ∀ x, -x ∈ S ↔ x ∈ S)

theorem supportedReflection_operator (A : Space →ᵇ E →L[ℝ] F)
    (hA : ∀ x, A (-x) = A x) (u : Supported P E S hS) :
    supportedReflection P S hS hSym (supportedOperatorMap P S hS A u) =
      supportedOperatorMap P S hS A (supportedReflection P S hS hSym u) := by
  apply Subtype.ext
  exact reflection_fullOperator P A hA (u : CylinderL2 P E)

end SupportedCoefficients
end EulerCylinderFieldReflection
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Joint parity of the constructed cylinder history

Even coefficient fields commute with actual spatial-angular reflection.
The genuine coercive inverse therefore preserves odd forcing, including
its continuous velocity and acceleration representatives.
-/

noncomputable section

namespace EulerCylinderFieldReflection

open ContinuousLinearMap InnerProductSpace EulerLpCylinderTranslation

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem reflection_adjoint : (reflection (V := V) P).toContinuousLinearMap.adjoint =
    (reflection P).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left]
  change ⟪u,reflection P v⟫_ℝ = ⟪reflection P u,v⟫_ℝ
  simpa only [reflection_involutive] using
    (reflection (V := V) P).inner_map_map (reflection P u) v

end EulerCylinderFieldReflection

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerTimeLp EulerTimeLpBoundedMap
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerCylinderFieldReflection
  EulerTransverseGramInverse

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)
  (hQ : ∀ t x, D.Q t (-x) = D.Q t x)
  (hQ₁ : ∀ t x, D.Q₁ t (-x) = D.Q₁ t x)
  (hH : ∀ t x, D.H t (-x) = D.H t x)

include hQ hQ₁ hH

theorem continuousVelocity_reflection (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    D.velocityPath P (pathLp T D.time_pos.le (pathReflection P f)) t =
      reflection P (D.velocityPath P (pathLp T D.time_pos.le f) t) := by
  apply D.continuousVelocity_intertwines P D
    (reflection P).toContinuousLinearMap (reflection P).toContinuousLinearMap
    (fun s u => (reflection_fullOperator P (D.Q s) (hQ s) u).symm)
    (fun s u => (reflection_fullOperator P (D.Q₁ s) (hQ₁ s) u).symm)
    _ _ (fun s u => (reflection_fullOperator P (D.H s) (hH s) u).symm) f t
  · intro s u
    rw [reflection_adjoint,reflection_adjoint]
    exact (reflection_fullOperator P (D.Q s) (hQ s) u).symm
  · intro s u
    rw [reflection_adjoint,reflection_adjoint]
    exact (reflection_fullOperator P (D.Q₁ s) (hQ₁ s) u).symm

theorem accelerationPath_reflection (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    D.accelerationPath P (pathReflection P f) t = reflection P (D.accelerationPath P f t) := by
  apply D.accelerationPath_intertwines P D
    (reflection P).toContinuousLinearMap (reflection P).toContinuousLinearMap
    (fun s u => (reflection_fullOperator P (D.Q s) (hQ s) u).symm)
    (fun s u => (reflection_fullOperator P (D.Q₁ s) (hQ₁ s) u).symm)
    _ _ (fun s u => (reflection_fullOperator P (D.H s) (hH s) u).symm) f t
  · intro s u
    rw [reflection_adjoint,reflection_adjoint]
    exact (reflection_fullOperator P (D.Q s) (hQ s) u).symm
  · intro s u
    rw [reflection_adjoint,reflection_adjoint]
    exact (reflection_fullOperator P (D.Q₁ s) (hQ₁ s) u).symm

omit hQ hQ₁ hH in
theorem accelerationPath_neg (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    D.accelerationPath P (-f) t = -(D.accelerationPath P f t) := by
  have hn : pathLp T D.time_pos.le (-f) = -(pathLp T D.time_pos.le f) :=
    map_neg (pathLpOperator T D.time_pos.le) f
  change gramInverse (D.frame P t) D.lower D.lower_pos (D.frame_lower P t)
    ((D.frame P t).adjoint (-f t-(2 : ℝ) • D.frameDerivative P t
      (D.velocityPath P (pathLp T D.time_pos.le (-f)) t))) = _
  rw [hn,map_neg,ContinuousMap.neg_apply,map_neg,smul_neg,neg_sub_neg,← neg_sub]
  simp only [map_neg]
  rfl

theorem velocityPath_odd (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ∀ t, reflection P (f t) = -f t) (t : Icc (0 : ℝ) T) :
    reflection P (D.velocityPath P (pathLp T D.time_pos.le f) t) =
      -(D.velocityPath P (pathLp T D.time_pos.le f) t) := by
  have he : pathReflection P f = -f := ContinuousMap.ext hf
  rw [← D.continuousVelocity_reflection P hQ hQ₁ hH f t,he]
  have hn : pathLp T D.time_pos.le (-f) = -(pathLp T D.time_pos.le f) :=
    map_neg (pathLpOperator T D.time_pos.le) f
  rw [hn,map_neg,ContinuousMap.neg_apply]

theorem accelerationPath_odd (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ∀ t, reflection P (f t) = -f t) (t : Icc (0 : ℝ) T) :
    reflection P (D.accelerationPath P f t) = -(D.accelerationPath P f t) := by
  have he : pathReflection P f = -f := ContinuousMap.ext hf
  rw [← D.accelerationPath_reflection P hQ hQ₁ hH f t,he,D.accelerationPath_neg P f t]

theorem physicalVelocity_odd (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ∀ t, reflection P (f t) = -f t) (t : Icc (0 : ℝ) T) :
    reflection P (D.physicalVelocity P f t) = -(D.physicalVelocity P f t) := by
  change reflection P (fullOperatorMap P (D.Q t) (D.velocityPath P (pathLp T D.time_pos.le f) t)) = _
  rw [reflection_fullOperator P (D.Q t) (hQ t),D.velocityPath_odd P hQ hQ₁ hH f hf t,map_neg]
  rfl

theorem physicalDerivative_odd (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ∀ t, reflection P (f t) = -f t) (t : Icc (0 : ℝ) T) :
    reflection P (D.physicalDerivative P f t) = -(D.physicalDerivative P f t) := by
  change reflection P (fullOperatorMap P (D.Q₁ t) (D.velocityPath P (pathLp T D.time_pos.le f) t)+
    fullOperatorMap P (D.Q t) (D.accelerationPath P f t)) = _
  rw [map_add,reflection_fullOperator P (D.Q₁ t) (hQ₁ t),reflection_fullOperator P (D.Q t) (hQ t),
    D.velocityPath_odd P hQ hQ₁ hH f hf t,D.accelerationPath_odd P hQ hQ₁ hH f hf t,map_neg,map_neg]
  exact (neg_add _ _).symm

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual normal pressure residuals preserve the fixed-Sobolev mixed-word radius. -/

noncomputable section

namespace EulerLpCylinderRectangular

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerMeanCoefficients EulerParameterWordGevrey EulerGevrey
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {K E ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  (N : C(K,Space →ᵇ E →L[ℝ] ℝ)) (M : C(K,Space →ᵇ E →L[ℝ] E))
  (f v : C(K,CylinderL2 period E))

/-- The actual scalar coefficient of the normal residual, as a cylinder L² path. -/
def normalResidualPath : C(K,CylinderL2 period ℝ) :=
  fullMultiplierMap period N (f - (2 : ℝ) • fullMultiplierMap period M v)

theorem normalResidualPath_contDiff
    (hN : ContDiff ℝ ∞ (translateCoefficientPath N))
    (hM : ContDiff ℝ ∞ (translateCoefficientPath M))
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a f))
    (hv : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a v)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (normalResidualPath period N M f v)) := by
  apply product_orbit_contDiff period N hN
  simpa only [map_sub,map_smul] using
    hf.sub ((product_orbit_contDiff period M hM v hv).const_smul (2 : ℝ))

/-- Both multiplications and the subtraction preserve exactly the input external radius. -/
theorem normalResidualPath_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hN : ContDiff ℝ ∞ (translateCoefficientPath N))
    (hM : ContDiff ℝ ∞ (translateCoefficientPath M))
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a f))
    (hv : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a v))
    (Rc CN CM R Df Dv : ℝ) (hRc : 0 ≤ Rc) (hCN : 0 ≤ CN) (hCM : 0 ≤ CM)
    (hDf : 0 ≤ Df) (hDv : 0 ≤ Dv) (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbN : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath N) a‖ ≤ CN*majorant Rc 0 n)
    (hbM : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath M) a‖ ≤ CM*majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n, block directions q (fun a : LiftTangent => pathTranslate period a f) n 0 ≤ Df*majorant R d n)
    (hbv : ∀ n, block directions q (fun a : LiftTangent => pathTranslate period a v) n 0 ≤ Dv*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate period a (normalResidualPath period N M f v)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc CN*(Df+6*sobolevCoefficientAmplitude ι q Rc CM*Dv))*
        majorant R d n := by
  let w := fullMultiplierMap period M v
  have hw : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a w) :=
    product_orbit_contDiff period M hM v hv
  have hwb (j : ℕ) : block directions q (fun a : LiftTangent => pathTranslate period a w) j 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc CM*Dv)*majorant R d j :=
    product_orbit_block_bound period M hM directions hd q v hv Rc CM R Dv hRc hCM hDv hR hbM d hbv j
  have hres : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (f - (2 : ℝ) • w)) := by
    simpa only [map_sub,map_smul] using hf.sub (hw.const_smul (2 : ℝ))
  have hresb (j : ℕ) : block directions q (fun a : LiftTangent => pathTranslate period a (f - (2 : ℝ) • w)) j 0 ≤
      (Df+6*sobolevCoefficientAmplitude ι q Rc CM*Dv)*majorant R d j := by
    have he : (fun a : LiftTangent => pathTranslate period a (f - (2 : ℝ) • w)) =
        (fun a => pathTranslate period a f - (2 : ℝ) • pathTranslate period a w) := by
      funext a
      simp only [map_sub,map_smul]
    rw [he]
    have hs := block_smul_le directions q (2 : ℝ) (fun a : LiftTangent => pathTranslate period a w) hw j 0
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hs
    exact (block_sub_le directions q (fun a : LiftTangent => pathTranslate period a f)
      (fun a : LiftTangent => (2 : ℝ) • pathTranslate period a w) hf (hw.const_smul 2) j 0).trans
      ((add_le_add (hbf j) (hs.trans (mul_le_mul_of_nonneg_left (hwb j) (by norm_num)))).trans_eq (by ring))
  exact product_orbit_block_bound period N hN directions hd q (f - (2 : ℝ) • w) hres
    Rc CN R (Df+6*sobolevCoefficientAmplitude ι q Rc CM*Dv) hRc hCN
    (add_nonneg hDf (mul_nonneg (mul_nonneg (by norm_num)
      (sobolevCoefficientAmplitude_nonneg q Rc CM hRc hCM)) hDv)) hR hbN d hresb n

end EulerLpCylinderRectangular
end
end EulerChunkUnit


