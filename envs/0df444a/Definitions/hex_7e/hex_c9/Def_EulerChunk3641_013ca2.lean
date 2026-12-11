-- Prove2me | Definitions.hex_7e.hex_c9.Def_EulerChunk3641_013ca2
-- name    : EulerChunk3641_013ca2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:27:04.650814+00:00
-- url     : https://prove2.me/theorems/7ec91749-c4ec-558b-a1f3-ed1ca36ced4c
-- title:
--   EulerChunk3641_013ca2
-- statement:
--   EulerChunk3641_013ca2 is a continuation chunk in the Euler mean-packet development, following the published chunk 013bb2. It continues the classical time evolution for the fixed-coordinate Dirichlet solve, with the same proofs as the staged 013ca development repointed to the published 013bb2 predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/euler/013ca2/chunk_013ca2.lean (gate run184).

import Definitions.hex_8f.hex_b9.Def_EulerChunk3641_013bb2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

section EulerChunkUnit

/-!
# Classical time evolution for the fixed-coordinate Dirichlet solve

Continuous forcing gives a continuous Gram acceleration. The genuine H¹
velocity therefore has its actual derivative throughout the closed interval.
The displacement keeps both zero endpoint conditions.
-/

noncomputable section

namespace EulerTransverseFixedEvolution

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerTimeLp
  EulerTerminalTimePrimitive EulerVolterraConvolution EulerTimeH1OperatorProduct
  EulerTimeH1FrameTransport EulerTransverseFixedSpaceInverse EulerTransverseGramInverse
  EulerContinuousTimeIntegral EulerTimeH1ContinuousDerivative

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (H : C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t v, ⟪H t v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2) ≤ 1/2)

def classicalAcceleration (f : C(Icc (0 : ℝ) T,E)) : C(Icc (0 : ℝ) T,U) :=
  EulerContinuousGramAcceleration.accelerationPath T Q Q₁ c hc hQ
    (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)) f

def displacementPath (f : TimeLp T E) : C(Icc (0 : ℝ) T,U) :=
  terminalPrimitive T hT (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall f)

def physicalVelocityPath (f : C(Icc (0 : ℝ) T,E)) : C(Icc (0 : ℝ) T,E) :=
  multiplier Q (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))

def physicalDerivativePath (f : C(Icc (0 : ℝ) T,E)) : C(Icc (0 : ℝ) T,E) :=
  multiplier Q₁ (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))+
    multiplier Q (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f)

theorem displacementPath_initial (f : TimeLp T E) :
    displacementPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f ⟨0,le_rfl,hT⟩ = 0 :=
  velocityLp_zero_trace T hT Q Q₁ H c hc hQ hd K hK hH hsmall f

theorem displacementPath_terminal (f : TimeLp T E) :
    displacementPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f ⟨T,hT,le_rfl⟩ = 0 :=
  terminalPrimitive_terminal T hT _

theorem classicalAcceleration_equation (f : C(Icc (0 : ℝ) T,E)) (t : Icc (0 : ℝ) T) :
    gram (Q t) (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) =
      (Q t).adjoint (f t-(2 : ℝ) • Q₁ t
        (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f) t)) :=
  EulerContinuousGramAcceleration.accelerationPath_equation T Q Q₁ c hc hQ _ f t

variable (Q₂ : C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (hd₁ : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ t, Q₂ t = -((H t).comp (Q t)))
  (hTpos : 0 < T)

include hd₁ hframe hTpos in
theorem classicalAcceleration_ae (f : C(Icc (0 : ℝ) T,E)) :
    (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f) : ℝ → U) =ᵐ[timeMeasure T]
      extendPath T hT (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f) :=
  EulerContinuousGramAcceleration.accelerationPath_ae T Q Q₁ c hc hQ hT
    (velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))
    (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))
    (pathLp T hT f) (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)) f
    (velocityPath_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe hTpos _)
    (pathLp_ae T hT f) (accelerationLp_equation T hT Q Q₁ H c hc hQ hd K hK hH hsmall _)

include hd₁ hframe hTpos in
/-- The actual coordinate history has the genuine time derivative in (10),
including within-interval derivatives at both endpoints. -/
theorem velocityPath_hasDerivWithinAt (f : C(Icc (0 : ℝ) T,E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT
      (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)))
      (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) (Icc (0 : ℝ) T) t := by
  obtain ⟨v,hv,hrep,hder⟩ := velocityLp_h1 T hT Q Q₁ H c hc hQ hd K hK hH hsmall
    Q₂ hd₁ hframe hTpos (pathLp T hT f)
  have hdv := hasDerivWithinAt_of_continuous_representative T hT
    (accelerationLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))
    (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f)
    (classicalAcceleration_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe hTpos f)
    v hv hder t
  apply hdv.congr_of_mem _ t.property
  intro s hs
  change velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f) (projIcc 0 T hT s) = v s
  rw [projIcc_of_mem hT hs]
  exact velocityPath_eq T hT Q Q₁ H c hc hQ hd K hK hH hsmall hTpos _ v hv hrep hder ⟨s,hs⟩

include hd₁ hframe hTpos in
theorem displacementPath_hasDerivWithinAt (f : C(Icc (0 : ℝ) T,E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT
      (displacementPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)))
      (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f) t) (Icc (0 : ℝ) T) t := by
  let w := velocityLp T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)
  have hdr := hasDerivWithinAt_of_continuous_representative T hT w
    (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f))
    (velocityPath_ae T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe hTpos _)
    (realPrimitive T w) (realPrimitive_absolutelyContinuous T w)
    (realPrimitive_hasDerivAt_ae T w) t
  apply hdr.congr_of_mem _ t.property
  intro s hs
  change realPrimitive T w (projIcc 0 T hT s) = realPrimitive T w s
  rw [projIcc_of_mem hT hs]

include hd₁ hframe hTpos in
theorem physicalVelocityPath_hasDerivWithinAt (f : C(Icc (0 : ℝ) T,E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT
      (physicalVelocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f))
      (physicalDerivativePath T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t) (Icc (0 : ℝ) T) t := by
  have h := (hd t).clm_apply
    (velocityPath_hasDerivWithinAt T hT Q Q₁ H c hc hQ hd K hK hH hsmall Q₂ hd₁ hframe hTpos f t)
  change HasDerivWithinAt
    (fun s => extendPath T hT Q s
      (extendPath T hT (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f)) s))
    (Q₁ t (velocityPath T hT Q Q₁ H c hc hQ hd K hK hH hsmall (pathLp T hT f) t)+
      Q t (classicalAcceleration T hT Q Q₁ H c hc hQ hd K hK hH hsmall f t)) (Icc (0 : ℝ) T) t
  simpa only [extendPath,projIcc_of_mem hT t.property] using h

end EulerTransverseFixedEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual history inverse on the spatial-angular cylinder

The data below are pointwise coefficient hypotheses: a lower frame bound,
the two time derivatives of the frame, its Jacobi equation and the Hessian
upper bound. They construct the Dirichlet inverse on genuine cylinder L².
Pointwise tangency is encoded by the frame range, not by orthogonality to one
vector in L². No solution or operator inverse is part of the input data.
-/

noncomputable section

namespace EulerCylinderDirichlet

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerVolterraConvolution EulerTimeH1FrameTransport
  EulerTransverseFixedSpaceInverse EulerTransverseGramInverse
open scoped BoundedContinuousFunction

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise moving-frame data for the genuine history problem. -/
structure Coefficients (T : ℝ) (U E : Type*)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  time_pos : 0 < T
  Q : C(Icc (0 : ℝ) T,Space →ᵇ U →L[ℝ] E)
  Q₁ : C(Icc (0 : ℝ) T,Space →ᵇ U →L[ℝ] E)
  Q₂ : C(Icc (0 : ℝ) T,Space →ᵇ U →L[ℝ] E)
  H : C(Icc (0 : ℝ) T,Space →ᵇ E →L[ℝ] E)
  lower : ℝ
  lower_pos : 0 < lower
  lower_bound : ∀ t x v, lower*‖v‖^2 ≤ ‖Q t x v‖^2
  derivative : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
    HasDerivWithinAt (fun s => extendPath (Y := Space →ᵇ U →L[ℝ] E) T time_pos.le Q s x)
      (extendPath (Y := Space →ᵇ U →L[ℝ] E) T time_pos.le Q₁ t x) (Icc (0 : ℝ) T) t
  second_derivative : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
    HasDerivWithinAt (fun s => extendPath (Y := Space →ᵇ U →L[ℝ] E) T time_pos.le Q₁ s x)
      (extendPath (Y := Space →ᵇ U →L[ℝ] E) T time_pos.le Q₂ t x) (Icc (0 : ℝ) T) t
  jacobi : ∀ t x v, Q₂ t x v = -(H t x (Q t x v))
  potential : ℝ
  potential_nonneg : 0 ≤ potential
  potential_bound : ∀ t x v, ⟪H t x v,v⟫_ℝ ≤ potential*‖v‖^2
  small : potential*(T^2/2) ≤ 1/2

namespace Coefficients

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} (D : Coefficients T U E)

def frame : C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := fullPathMap P D.Q
def frameDerivative : C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := fullPathMap P D.Q₁
def frameSecond : C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := fullPathMap P D.Q₂
def hessian : C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := fullPathMap P D.H

omit [CompleteSpace U] [CompleteSpace E] in
theorem frame_lower (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.lower*‖u‖^2 ≤ ‖D.frame P t u‖^2 :=
  EulerLpOperatorField.full_norm_sq_lower (liftMeasure P) (fieldLift P (D.Q t))
    D.lower D.lower_pos.le (fun x v => D.lower_bound t x.1 v) u

omit [CompleteSpace U] in
theorem frame_derivative (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.frame P))
      (D.frameDerivative P t) (Icc (0 : ℝ) T) t :=
  fullPath_hasDerivWithinAt P T D.time_pos.le D.Q D.Q₁ D.derivative t

omit [CompleteSpace U] in
theorem frame_second_derivative (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.frameDerivative P))
      (D.frameSecond P t) (Icc (0 : ℝ) T) t :=
  fullPath_hasDerivWithinAt P T D.time_pos.le D.Q₁ D.Q₂ D.second_derivative t

omit [CompleteSpace U] [CompleteSpace E] in
theorem frame_equation (t : Icc (0 : ℝ) T) :
    D.frameSecond P t = -((D.hessian P t).comp (D.frame P t)) :=
  EulerLpOperatorField.full_eq_neg_comp (liftMeasure P) (fieldLift P (D.Q₂ t))
    (fieldLift P (D.H t)) (fieldLift P (D.Q t)) (fun x v => D.jacobi t x.1 v)

omit [CompleteSpace U] [CompleteSpace E] in
theorem hessian_upper (t : Icc (0 : ℝ) T) (u : CylinderL2 P E) :
    ⟪D.hessian P t u,u⟫_ℝ ≤ D.potential*‖u‖^2 :=
  EulerLpOperatorField.full_quadratic_upper (liftMeasure P) (fieldLift P (D.H t))
    D.potential (fun x v => D.potential_bound t x.1 v) u

/-- The fixed-space coercive construction, with every L² hypothesis derived
from the actual pointwise fields. -/
def coordinateSolver : TimeLp T (CylinderL2 P E) →L[ℝ]
    zeroTraceDerivatives (U := CylinderL2 P U) T D.time_pos.le :=
  fixedFrameSolver T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

def velocityLp : TimeLp T (CylinderL2 P E) →L[ℝ] TimeLp T (CylinderL2 P U) :=
  EulerTransverseFixedEvolution.velocityLp T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

def accelerationLp : TimeLp T (CylinderL2 P E) →L[ℝ] TimeLp T (CylinderL2 P U) :=
  EulerTransverseFixedEvolution.accelerationLp T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

def velocityPath : TimeLp T (CylinderL2 P E) →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  EulerTransverseFixedEvolution.velocityPath T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

def accelerationPath (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) : C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  EulerTransverseFixedEvolution.classicalAcceleration T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f

def displacementPath (f : TimeLp T (CylinderL2 P E)) : C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  EulerTransverseFixedEvolution.displacementPath T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f

def physicalVelocity (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) : C(Icc (0 : ℝ) T,CylinderL2 P E) :=
  EulerTransverseFixedEvolution.physicalVelocityPath T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f

def physicalDerivative (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) : C(Icc (0 : ℝ) T,CylinderL2 P E) :=
  EulerTransverseFixedEvolution.physicalDerivativePath T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f

theorem displacement_initial (f : TimeLp T (CylinderL2 P E)) :
    D.displacementPath P f ⟨0,le_rfl,D.time_pos.le⟩ = 0 :=
  EulerTransverseFixedEvolution.displacementPath_initial T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f

theorem displacement_terminal (f : TimeLp T (CylinderL2 P E)) :
    D.displacementPath P f ⟨T,D.time_pos.le,le_rfl⟩ = 0 :=
  EulerTransverseFixedEvolution.displacementPath_terminal T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f

theorem velocity_hasDerivWithinAt (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.velocityPath P (pathLp T D.time_pos.le f)))
      (D.accelerationPath P f t) (Icc (0 : ℝ) T) t :=
  EulerTransverseFixedEvolution.velocityPath_hasDerivWithinAt T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (D.frameSecond P) (D.frame_second_derivative P) (D.frame_equation P) D.time_pos f t

theorem displacement_hasDerivWithinAt (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.displacementPath P (pathLp T D.time_pos.le f)))
      (D.velocityPath P (pathLp T D.time_pos.le f) t) (Icc (0 : ℝ) T) t :=
  EulerTransverseFixedEvolution.displacementPath_hasDerivWithinAt T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (D.frameSecond P) (D.frame_second_derivative P) (D.frame_equation P) D.time_pos f t

theorem physicalVelocity_hasDerivWithinAt (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.physicalVelocity P f))
      (D.physicalDerivative P f t) (Icc (0 : ℝ) T) t :=
  EulerTransverseFixedEvolution.physicalVelocityPath_hasDerivWithinAt T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (D.frameSecond P) (D.frame_second_derivative P) (D.frame_equation P) D.time_pos f t

/-- The exact projected equation (10), now as an equality of actual spatial-
angular L² fields at every time. -/
theorem projected_equation (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    gram (D.frame P t) (D.accelerationPath P f t) =
      (D.frame P t).adjoint (f t-(2 : ℝ) • D.frameDerivative P t
        (D.velocityPath P (pathLp T D.time_pos.le f) t)) :=
  EulerTransverseFixedEvolution.classicalAcceleration_equation T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f t

end Coefficients
end EulerCylinderDirichlet
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Source Hessian data construct the transverse history inverse

The additional inputs are the manuscript's literal Jacobi identity
F_tt = -H F and upper Hessian bound. The full-cylinder Dirichlet inverse,
its true time derivatives, and all endpoint conditions are constructed by
the previously proved coercive solve. No solution is an input.
-/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerTransverseBoundedFrame EulerTransverseSourceCoefficientPath EulerTransverseFrameCoordinates
  EulerBoundedFieldCalculus EulerVolterraConvolution
open scoped BoundedContinuousFunction ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The original Hessian law and upper bound, before the actual solve. -/
structure HistoryData (D : Data U) where
  H : SmoothCoefficientPath (Icc (0 : ℝ) D.T) (Space →L[ℝ] Space)
  jacobi : ∀ t ∈ Icc (0 : ℝ) D.T, ∀ x : Space,
    HasDerivWithinAt (fun s => extendPath D.T D.T_pos.le D.F₁.field s x)
      (-((extendPath D.T D.T_pos.le H.field t x).comp
        (extendPath D.T D.T_pos.le D.F.field t x))) (Icc (0 : ℝ) D.T) t
  potential : ℝ
  potential_nonneg : 0 ≤ potential
  potential_bound : ∀ t x v, ⟪H.field t x v,v⟫_ℝ ≤ potential*‖v‖^2
  small : potential*(D.T^2/2) ≤ 1/2

namespace HistoryData

variable {D : Data U} (B : HistoryData D)

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ U →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ U →L[ℝ] Space) := inferInstance

/-- The second frame derivative is the prescribed Hessian product. -/
def frameSecond : C(Icc (0 : ℝ) D.T,Space →ᵇ U →L[ℝ] Space) :=
  -pathCompositionMap B.H.field D.frame.field

@[simp] theorem frameSecond_apply (t : Icc (0 : ℝ) D.T) (x : Space) (v : U) :
    B.frameSecond t x v = -(B.H.field t x (D.frame.field t x v)) := rfl

theorem frameSecond_derivative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) (x : Space) :
    HasDerivWithinAt (fun s => extendPath D.T D.T_pos.le D.frameDerivative.field s x)
      (extendPath D.T D.T_pos.le B.frameSecond t x) (Icc (0 : ℝ) D.T) t := by
  have hd := (referenceRestriction D.m₀ D.R).hasFDerivAt.comp_hasDerivWithinAt t (B.jacobi t ht x)
  exact hd.congr_deriv (by
    apply ContinuousLinearMap.ext
    intro v
    rfl)

/-- The genuine spatial-angular L² inverse data, with uniform coercivity
derived from the actual inverse deformation. -/
def coefficients : EulerCylinderDirichlet.Coefficients D.T U Space where
  time_pos := D.T_pos
  Q := D.frame.field
  Q₁ := D.frameDerivative.field
  Q₂ := B.frameSecond
  H := B.H.field
  lower := D.frameLower
  lower_pos := D.frameLower_pos
  lower_bound := D.frame_lower
  derivative := D.frame_derivative
  second_derivative := B.frameSecond_derivative
  jacobi := B.frameSecond_apply
  potential := B.potential
  potential_nonneg := B.potential_nonneg
  potential_bound := B.potential_bound
  small := B.small

theorem coefficient_frame (t : Icc (0 : ℝ) D.T) (x : Space) (v : U) :
    B.coefficients.Q t x v = D.F.field t x (D.R v : Space) := rfl

theorem coefficient_hessian (t : Icc (0 : ℝ) D.T) (x : Space) :
    B.coefficients.H t x = B.H.field t x := rfl

end HistoryData

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Naturality of the actual fixed-frame Dirichlet inverse

Bounded spatial maps preserving the coefficients and their adjoint test maps
commute with the constructed coercive solve. This covers translations and
spatial support projections on actual L², not just pointwise model solutions.
-/

noncomputable section

namespace EulerFixedFrameNaturality

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerTimeLp
  EulerTerminalTimePrimitive EulerVolterraConvolution EulerTimeH1OperatorProduct
  EulerTimeH1FrameTransport EulerTransverseFixedSpaceInverse EulerTimeLpBoundedMap

variable {U V E F : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (T : ℝ) (hT : 0 ≤ T)

/-- The genuine bounded spatial map on the fixed zero-trace derivative space. -/
def zeroTraceMap (A : U →L[ℝ] V) :
    zeroTraceDerivatives (U := U) T hT →L[ℝ] zeroTraceDerivatives (U := V) T hT :=
  ((timeLift T A).comp (zeroTraceDerivatives (U := U) T hT).subtypeL).codRestrict
    (zeroTraceDerivatives (U := V) T hT) (fun u => by
      change initialTrace T hT (timeLift T A (u : TimeLp T U)) = 0
      have hu : initialTrace T hT (u : TimeLp T U) = 0 := u.property
      rw [initialTrace_timeLift,hu,map_zero])

@[simp] theorem zeroTraceMap_coe (A : U →L[ℝ] V) (u : zeroTraceDerivatives (U := U) T hT) :
    (zeroTraceMap T hT A u : TimeLp T V) = timeLift T A (u : TimeLp T U) := rfl

theorem zeroTraceMap_norm (A : U →L[ℝ] V) : ‖zeroTraceMap T hT A‖ ≤ ‖A‖ := by
  apply opNorm_le_bound _ (norm_nonneg A)
  intro u
  exact timeLift_apply_norm_le T A (u : TimeLp T U)

omit [CompleteSpace U] [CompleteSpace V] [CompleteSpace E] [CompleteSpace F] in
theorem timeMultiplier_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (R : C(Icc (0 : ℝ) T,V →L[ℝ] F))
    (hQR : ∀ t u, R t (A u) = B (Q t u)) (u : TimeLp T U) :
    timeMultiplier T hT R (timeLift T A u) = timeLift T B (timeMultiplier T hT Q u) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT R (timeLift T A u),timeLift_ae T A u,
    timeLift_ae T B (timeMultiplier T hT Q u),timeMultiplier_ae T hT Q u] with t hr ha hb hq
  rw [hr,ha,hb,hq]
  exact hQR (projIcc 0 T hT t) (u t)

omit [CompleteSpace E] [CompleteSpace F] in
theorem productDerivative_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q Q₁ : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (R R₁ : C(Icc (0 : ℝ) T,V →L[ℝ] F))
    (hQR : ∀ t u, R t (A u) = B (Q t u))
    (hQR₁ : ∀ t u, R₁ t (A u) = B (Q₁ t u)) (u : TimeLp T U) :
    productDerivative T hT R R₁ (timeLift T A u) = timeLift T B (productDerivative T hT Q Q₁ u) := by
  change timeMultiplier T hT R₁ (primitiveTimeLp T hT (timeLift T A u))+
      timeMultiplier T hT R (timeLift T A u) =
    timeLift T B (timeMultiplier T hT Q₁ (primitiveTimeLp T hT u)+timeMultiplier T hT Q u)
  rw [primitiveTimeLp_timeLift,timeMultiplier_intertwines T hT A B Q₁ R₁ hQR₁,
    timeMultiplier_intertwines T hT A B Q R hQR,map_add]

omit [CompleteSpace E] [CompleteSpace F] in
theorem fixedDerivative_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q Q₁ : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (R R₁ : C(Icc (0 : ℝ) T,V →L[ℝ] F))
    (hQR : ∀ t u, R t (A u) = B (Q t u))
    (hQR₁ : ∀ t u, R₁ t (A u) = B (Q₁ t u)) (u : zeroTraceDerivatives (U := U) T hT) :
    fixedFrameDerivative T hT R R₁ (zeroTraceMap T hT A u) =
      timeLift T B (fixedFrameDerivative T hT Q Q₁ u) :=
  productDerivative_intertwines T hT A B Q Q₁ R R₁ hQR hQR₁ (u : TimeLp T U)

theorem fixedPrimitive_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q Q₁ : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (R R₁ : C(Icc (0 : ℝ) T,V →L[ℝ] F))
    (hQR : ∀ t u, R t (A u) = B (Q t u))
    (hQR₁ : ∀ t u, R₁ t (A u) = B (Q₁ t u)) (u : zeroTraceDerivatives (U := U) T hT) :
    fixedFramePrimitive T hT R R₁ (zeroTraceMap T hT A u) =
      timeLift T B (fixedFramePrimitive T hT Q Q₁ u) := by
  change primitiveTimeLp T hT (fixedFrameDerivative T hT R R₁ (zeroTraceMap T hT A u)) = _
  rw [fixedDerivative_intertwines T hT A B Q Q₁ R R₁ hQR hQR₁,
    primitiveTimeLp_timeLift]
  rfl

/-- A coefficient intertwiner and its adjoint preserve the actual variational
solve, as follows by testing against the genuine pulled-back test field. -/
theorem fixedFrameSolver_intertwines
    (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q Q₁ : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (R R₁ : C(Icc (0 : ℝ) T,V →L[ℝ] F))
    (H : C(Icc (0 : ℝ) T,E →L[ℝ] E)) (J : C(Icc (0 : ℝ) T,F →L[ℝ] F))
    (c : ℝ) (hc : 0 < c) (hQ : ∀ t u, c*‖u‖^2 ≤ ‖Q t u‖^2)
    (d : ℝ) (hd : 0 < d) (hR : ∀ t v, d*‖v‖^2 ≤ ‖R t v‖^2)
    (hQtime : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (hRtime : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT R) (R₁ t) (Icc (0 : ℝ) T) t)
    (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hH : ∀ t u, ⟪H t u,u⟫_ℝ ≤ K*‖u‖^2) (hJ : ∀ t v, ⟪J t v,v⟫_ℝ ≤ L*‖v‖^2)
    (hsmall : K*(T^2/2) ≤ 1/2) (hsmall' : L*(T^2/2) ≤ 1/2)
    (hQR : ∀ t u, R t (A u) = B (Q t u))
    (hQR₁ : ∀ t u, R₁ t (A u) = B (Q₁ t u))
    (hRQ : ∀ t v, Q t (A.adjoint v) = B.adjoint (R t v))
    (hRQ₁ : ∀ t v, Q₁ t (A.adjoint v) = B.adjoint (R₁ t v))
    (hHJ : ∀ t u, J t (B u) = B (H t u)) (f : TimeLp T E) :
    zeroTraceMap T hT A (fixedFrameSolver T hT Q Q₁ H c hc hQ hQtime K hK hH hsmall f) =
      fixedFrameSolver T hT R R₁ J d hd hR hRtime L hL hJ hsmall' (timeLift T B f) := by
  apply fixedFrameSolver_unique T hT R R₁ J d hd hR hRtime L hL hJ hsmall'
  intro v
  have hw := fixedFrameSolver_weak T hT Q Q₁ H c hc hQ hQtime K hK hH hsmall f
    (zeroTraceMap T hT A.adjoint v)
  rw [fixedDerivative_intertwines T hT A.adjoint B.adjoint R R₁ Q Q₁ hRQ hRQ₁,
    fixedPrimitive_intertwines T hT A.adjoint B.adjoint R R₁ Q Q₁ hRQ hRQ₁] at hw
  simp only [← timeLift_adjoint,adjoint_inner_right] at hw
  rw [fixedDerivative_intertwines T hT A B Q Q₁ R R₁ hQR hQR₁,
    fixedPrimitive_intertwines T hT A B Q Q₁ R R₁ hQR hQR₁,
    timeMultiplier_intertwines T hT B B H J hHJ]
  exact hw

end EulerFixedFrameNaturality
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Naturality of the genuine continuous Dirichlet velocity

The constructed coordinate acceleration and its bounded H¹ reconstruction
commute with the same spatial intertwiners as the variational inverse. This
transports the actual continuous history path, including its endpoint values.
-/

noncomputable section

namespace EulerFixedFrameNaturality

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerTimeLp
  EulerVolterraConvolution EulerTimeLpBoundedMap EulerTimeLpGramInverse
  EulerCoerciveProjection EulerTransverseFixedEvolution EulerTimeH1Reconstruction
  EulerTimeH1FrameTransport

variable {U V E F : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (T : ℝ) (hT : 0 ≤ T)

/-- The backward test intertwiner gives the actual adjoint-multiplier identity. -/
theorem adjointMultiplier_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (R : C(Icc (0 : ℝ) T,V →L[ℝ] F))
    (hRQ : ∀ t v, Q t (A.adjoint v) = B.adjoint (R t v)) (f : TimeLp T E) :
    (timeMultiplier T hT R).adjoint (timeLift T B f) =
      timeLift T A ((timeMultiplier T hT Q).adjoint f) := by
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left,← adjoint_inner_right, timeLift_adjoint,
    ← timeMultiplier_intertwines T hT A.adjoint B.adjoint R Q hRQ,
    ← adjoint_inner_left,← timeLift_adjoint,adjoint_inner_right]

/-- The true Gram operator commutes with compatible rectangular intertwiners. -/
theorem gramOperator_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (R : C(Icc (0 : ℝ) T,V →L[ℝ] F))
    (hQR : ∀ t u, R t (A u) = B (Q t u))
    (hRQ : ∀ t v, Q t (A.adjoint v) = B.adjoint (R t v)) (u : TimeLp T U) :
    gramOperator T hT R (timeLift T A u) = timeLift T A (gramOperator T hT Q u) := by
  change (timeMultiplier T hT R).adjoint (timeMultiplier T hT R (timeLift T A u)) = _
  rw [timeMultiplier_intertwines T hT A B Q R hQR,
    adjointMultiplier_intertwines T hT A B Q R hRQ]
  rfl

/-- The constructed Gram inverse inherits the intertwining identity by its
two-sided inverse property. -/
theorem gramSolver_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (R : C(Icc (0 : ℝ) T,V →L[ℝ] F))
    (c : ℝ) (hc : 0 < c) (hQ : ∀ t u, c*‖u‖^2 ≤ ‖Q t u‖^2)
    (d : ℝ) (hd : 0 < d) (hR : ∀ t v, d*‖v‖^2 ≤ ‖R t v‖^2)
    (hQR : ∀ t u, R t (A u) = B (Q t u))
    (hRQ : ∀ t v, Q t (A.adjoint v) = B.adjoint (R t v)) (f : TimeLp T U) :
    gramSolver T hT R d hd hR (timeLift T A f) =
      timeLift T A (gramSolver T hT Q c hc hQ f) := by
  have he := gramOperator_intertwines T hT A B Q R hQR hRQ
    (gramSolver T hT Q c hc hQ f)
  change gramOperator T hT R (timeLift T A (gramSolver T hT Q c hc hQ f)) =
    timeLift T A (gramOperator T hT Q (coerciveInverse (gramOperator T hT Q) c hc
      (gramOperator_coercive T hT Q c hQ) f)) at he
  rw [operator_inverse_apply] at he
  have hi := inverse_operator_apply (gramOperator T hT R) d hd
    (gramOperator_coercive T hT R d hR) (timeLift T A (gramSolver T hT Q c hc hQ f))
  rw [he] at hi
  exact hi

variable (A : U →L[ℝ] V) (B : E →L[ℝ] F)
  (Q Q₁ : C(Icc (0 : ℝ) T,U →L[ℝ] E)) (R R₁ : C(Icc (0 : ℝ) T,V →L[ℝ] F))
  (H : C(Icc (0 : ℝ) T,E →L[ℝ] E)) (J : C(Icc (0 : ℝ) T,F →L[ℝ] F))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t u, c*‖u‖^2 ≤ ‖Q t u‖^2)
  (d : ℝ) (hd : 0 < d) (hR : ∀ t v, d*‖v‖^2 ≤ ‖R t v‖^2)
  (hQtime : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (hRtime : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT R) (R₁ t) (Icc (0 : ℝ) T) t)
  (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
  (hH : ∀ t u, ⟪H t u,u⟫_ℝ ≤ K*‖u‖^2) (hJ : ∀ t v, ⟪J t v,v⟫_ℝ ≤ L*‖v‖^2)
  (hsmall : K*(T^2/2) ≤ 1/2) (hsmall' : L*(T^2/2) ≤ 1/2)
  (hQR : ∀ t u, R t (A u) = B (Q t u))
  (hQR₁ : ∀ t u, R₁ t (A u) = B (Q₁ t u))
  (hRQ : ∀ t v, Q t (A.adjoint v) = B.adjoint (R t v))
  (hRQ₁ : ∀ t v, Q₁ t (A.adjoint v) = B.adjoint (R₁ t v))
  (hHJ : ∀ t u, J t (B u) = B (H t u))

include hQR hQR₁ hRQ hRQ₁ hHJ in
theorem velocityLp_intertwines (f : TimeLp T E) :
    velocityLp T hT R R₁ J d hd hR hRtime L hL hJ hsmall' (timeLift T B f) =
      timeLift T A (velocityLp T hT Q Q₁ H c hc hQ hQtime K hK hH hsmall f) := by
  have he := fixedFrameSolver_intertwines T hT A B Q Q₁ R R₁ H J
    c hc hQ d hd hR hQtime hRtime K L hK hL hH hJ hsmall hsmall'
    hQR hQR₁ hRQ hRQ₁ hHJ f
  have he' := congrArg (fun z : zeroTraceDerivatives (U := V) T hT => (z : TimeLp T V)) he
  exact he'.symm

include hQR hQR₁ hRQ hRQ₁ hHJ in
theorem accelerationLp_intertwines (f : TimeLp T E) :
    accelerationLp T hT R R₁ J d hd hR hRtime L hL hJ hsmall' (timeLift T B f) =
      timeLift T A (accelerationLp T hT Q Q₁ H c hc hQ hQtime K hK hH hsmall f) := by
  change gramSolver T hT R d hd hR ((timeMultiplier T hT R).adjoint
    (timeLift T B f-(2 : ℝ) • timeMultiplier T hT R₁
      (velocityLp T hT R R₁ J d hd hR hRtime L hL hJ hsmall' (timeLift T B f)))) = _
  rw [velocityLp_intertwines T hT A B Q Q₁ R R₁ H J c hc hQ d hd hR hQtime hRtime
    K L hK hL hH hJ hsmall hsmall' hQR hQR₁ hRQ hRQ₁ hHJ,
    timeMultiplier_intertwines T hT A B Q₁ R₁ hQR₁,
    ← map_smul,← map_sub,adjointMultiplier_intertwines T hT A B Q R hRQ,
    gramSolver_intertwines T hT A B Q R c hc hQ d hd hR hQR hRQ]
  rfl

include hQR hQR₁ hRQ hRQ₁ hHJ in
/-- The identity holds at every time, including the endpoint used by the
subsequent forward solve. -/
theorem velocityPath_intertwines (f : TimeLp T E) (t : Icc (0 : ℝ) T) :
    velocityPath T hT R R₁ J d hd hR hRtime L hL hJ hsmall' (timeLift T B f) t =
      A (velocityPath T hT Q Q₁ H c hc hQ hQtime K hK hH hsmall f t) := by
  change reconstruction T hT
    (velocityLp T hT R R₁ J d hd hR hRtime L hL hJ hsmall' (timeLift T B f),
      accelerationLp T hT R R₁ J d hd hR hRtime L hL hJ hsmall' (timeLift T B f)) t = _
  rw [velocityLp_intertwines T hT A B Q Q₁ R R₁ H J c hc hQ d hd hR hQtime hRtime
    K L hK hL hH hJ hsmall hsmall' hQR hQR₁ hRQ hRQ₁ hHJ,
    accelerationLp_intertwines T hT A B Q Q₁ R R₁ H J c hc hQ d hd hR hQtime hRtime
    K L hK hL hH hJ hsmall hsmall' hQR hQR₁ hRQ hRQ₁ hHJ,
    reconstruction_timeLift]
  rfl

end EulerFixedFrameNaturality
end
end EulerChunkUnit

section EulerChunkUnit

/-! Compatible spatial maps commute with the genuine positive Gram inverse. -/

noncomputable section

namespace EulerGramNaturality

open ContinuousLinearMap InnerProductSpace EulerTransverseGramInverse

variable {U V E F : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem adjoint_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : U →L[ℝ] E) (R : V →L[ℝ] F)
    (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) (f : E) :
    R.adjoint (B f) = A (Q.adjoint f) := by
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left,← adjoint_inner_right,← hback,
    ← adjoint_inner_left,adjoint_inner_right]

theorem gram_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : U →L[ℝ] E) (R : V →L[ℝ] F)
    (hforward : ∀ u, R (A u) = B (Q u))
    (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) (u : U) :
    gram R (A u) = A (gram Q u) := by
  change R.adjoint (R (A u)) = _
  rw [hforward,adjoint_intertwines A B Q R hback]
  rfl

theorem gramInverse_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : U →L[ℝ] E) (R : V →L[ℝ] F)
    (c : ℝ) (hc : 0 < c) (hQ : ∀ u, c*‖u‖^2 ≤ ‖Q u‖^2)
    (d : ℝ) (hd : 0 < d) (hR : ∀ v, d*‖v‖^2 ≤ ‖R v‖^2)
    (hforward : ∀ u, R (A u) = B (Q u))
    (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) (f : U) :
    gramInverse R d hd hR (A f) = A (gramInverse Q c hc hQ f) := by
  have he := gram_intertwines A B Q R hforward hback (gramInverse Q c hc hQ f)
  rw [gram_inverse_apply] at he
  have hi := congrArg (gramInverse R d hd hR) he
  rw [inverse_gram_apply] at hi
  exact hi.symm

/-- In particular the actual acceleration formula respects a compatible
coordinate map and physical map. -/
theorem acceleration_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q Q₁ : U →L[ℝ] E) (R R₁ : V →L[ℝ] F)
    (c : ℝ) (hc : 0 < c) (hQ : ∀ u, c*‖u‖^2 ≤ ‖Q u‖^2)
    (d : ℝ) (hd : 0 < d) (hR : ∀ v, d*‖v‖^2 ≤ ‖R v‖^2)
    (hforward : ∀ u, R (A u) = B (Q u))
    (hforward₁ : ∀ u, R₁ (A u) = B (Q₁ u))
    (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) (f : E) (v : U) :
    gramInverse R d hd hR (R.adjoint (B f-(2 : ℝ) • R₁ (A v))) =
      A (gramInverse Q c hc hQ (Q.adjoint (f-(2 : ℝ) • Q₁ v))) := by
  rw [hforward₁,← map_smul,← map_sub,adjoint_intertwines A B Q R hback,
    gramInverse_intertwines A B Q R c hc hQ d hd hR hforward hback]

end EulerGramNaturality
end
end EulerChunkUnit


