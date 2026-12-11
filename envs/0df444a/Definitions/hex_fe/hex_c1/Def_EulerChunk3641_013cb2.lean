-- Prove2me | Definitions.hex_fe.hex_c1.Def_EulerChunk3641_013cb2
-- name    : EulerChunk3641_013cb2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:32:14.56496+00:00
-- url     : https://prove2.me/theorems/fec1cecb-395b-5382-b107-14340cd3efc3
-- title:
--   EulerChunk3641_013cb2
-- statement:
--   EulerChunk3641_013cb2 is a continuation chunk in the Euler mean-packet development, following the published chunk 013ca2. It continues the adjoint of the genuine mixed cylinder translation, with the same proofs as the staged 013cb development repointed to the published 013ca2 predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/euler/013cb2/chunk_013cb2.lean (gate run186).

import Definitions.hex_7e.hex_c9.Def_EulerChunk3641_013ca2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

section EulerChunkUnit

/-! The adjoint of the genuine mixed cylinder translation is its inverse. -/

noncomputable section

namespace EulerLpCylinderTranslation

open ContinuousLinearMap InnerProductSpace EulerLiftedGradientSpace

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem translate_adjoint (a : LiftTangent) :
    ((translate (V := V) P a).toContinuousLinearMap).adjoint =
      (translate P (-a)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left]
  change ⟪u,translate P a v⟫_ℝ = ⟪translate P (-a) u,v⟫_ℝ
  simpa only [translate_add,add_neg_cancel,translate_zero] using
    (translate (V := V) P a).inner_map_map (translate P (-a) u) v

end EulerLpCylinderTranslation

namespace EulerTimeLpBoundedMap

open Set MeasureTheory ContinuousLinearMap EulerTimeLp EulerVolterraConvolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual continuous-time embedding commutes with bounded spatial maps. -/
theorem pathLp_timeLift (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F)
    (f : C(Icc (0 : ℝ) T,E)) :
    pathLp T hT ((A.compLeftContinuous ℝ (Icc (0 : ℝ) T)) f) =
      timeLift T A (pathLp T hT f) := by
  apply Lp.ext
  filter_upwards [pathLp_ae T hT ((A.compLeftContinuous ℝ (Icc (0 : ℝ) T)) f),
    timeLift_ae T A (pathLp T hT f),pathLp_ae T hT f] with t hl hr hf
  rw [hl,hr,hf]
  rfl

end EulerTimeLpBoundedMap
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Spatial intertwiners for the actual cylinder history

These are consequences of the constructed variational inverse and Gram
inverse. Subsequent support and translation lemmas discharge the displayed
coefficient identities for their actual spatial maps.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerTimeLp
  EulerVolterraConvolution EulerLpCylinderTranslation EulerTimeLpBoundedMap
  EulerTransverseGramInverse

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U V E F : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (D : Coefficients T U E) (G : Coefficients T V F)
  (A : CylinderL2 P U →L[ℝ] CylinderL2 P V)
  (B : CylinderL2 P E →L[ℝ] CylinderL2 P F)
  (hQ : ∀ t u, G.frame P t (A u) = B (D.frame P t u))
  (hQ₁ : ∀ t u, G.frameDerivative P t (A u) = B (D.frameDerivative P t u))
  (hback : ∀ t v, D.frame P t (A.adjoint v) = B.adjoint (G.frame P t v))
  (hback₁ : ∀ t v, D.frameDerivative P t (A.adjoint v) = B.adjoint (G.frameDerivative P t v))
  (hH : ∀ t u, G.hessian P t (B u) = B (D.hessian P t u))

include hQ hQ₁ hback hback₁ hH

theorem velocityLp_intertwines (f : TimeLp T (CylinderL2 P E)) :
    G.velocityLp P (timeLift T B f) = timeLift T A (D.velocityLp P f) :=
  EulerFixedFrameNaturality.velocityLp_intertwines T D.time_pos.le A B
    (D.frame P) (D.frameDerivative P) (G.frame P) (G.frameDerivative P) (D.hessian P) (G.hessian P)
    D.lower D.lower_pos (D.frame_lower P) G.lower G.lower_pos (G.frame_lower P)
    (D.frame_derivative P) (G.frame_derivative P) D.potential G.potential
    D.potential_nonneg G.potential_nonneg (D.hessian_upper P) (G.hessian_upper P)
    D.small G.small hQ hQ₁ hback hback₁ hH f

theorem accelerationLp_intertwines (f : TimeLp T (CylinderL2 P E)) :
    G.accelerationLp P (timeLift T B f) = timeLift T A (D.accelerationLp P f) :=
  EulerFixedFrameNaturality.accelerationLp_intertwines T D.time_pos.le A B
    (D.frame P) (D.frameDerivative P) (G.frame P) (G.frameDerivative P) (D.hessian P) (G.hessian P)
    D.lower D.lower_pos (D.frame_lower P) G.lower G.lower_pos (G.frame_lower P)
    (D.frame_derivative P) (G.frame_derivative P) D.potential G.potential
    D.potential_nonneg G.potential_nonneg (D.hessian_upper P) (G.hessian_upper P)
    D.small G.small hQ hQ₁ hback hback₁ hH f

theorem velocityPath_intertwines (f : TimeLp T (CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    G.velocityPath P (timeLift T B f) t = A (D.velocityPath P f t) :=
  EulerFixedFrameNaturality.velocityPath_intertwines T D.time_pos.le A B
    (D.frame P) (D.frameDerivative P) (G.frame P) (G.frameDerivative P) (D.hessian P) (G.hessian P)
    D.lower D.lower_pos (D.frame_lower P) G.lower G.lower_pos (G.frame_lower P)
    (D.frame_derivative P) (G.frame_derivative P) D.potential G.potential
    D.potential_nonneg G.potential_nonneg (D.hessian_upper P) (G.hessian_upper P)
    D.small G.small hQ hQ₁ hback hback₁ hH f t

theorem continuousVelocity_intertwines (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    G.velocityPath P (pathLp T G.time_pos.le (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f)) t =
      A (D.velocityPath P (pathLp T D.time_pos.le f) t) := by
  rw [pathLp_timeLift]
  exact D.velocityPath_intertwines P G A B hQ hQ₁ hback hback₁ hH _ t

theorem accelerationPath_intertwines (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    G.accelerationPath P (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) t =
      A (D.accelerationPath P f t) := by
  change gramInverse (G.frame P t) G.lower G.lower_pos (G.frame_lower P t)
    ((G.frame P t).adjoint (B (f t)-(2 : ℝ) • G.frameDerivative P t
      (G.velocityPath P (pathLp T G.time_pos.le (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f)) t))) = _
  rw [continuousVelocity_intertwines P D G A B hQ hQ₁ hback hback₁ hH]
  exact EulerGramNaturality.acceleration_intertwines A B
    (D.frame P t) (D.frameDerivative P t) (G.frame P t) (G.frameDerivative P t)
    D.lower D.lower_pos (D.frame_lower P t) G.lower G.lower_pos (G.frame_lower P t)
    (hQ t) (hQ₁ t) (hback t) (f t) (D.velocityPath P (pathLp T D.time_pos.le f) t)

theorem physicalVelocity_intertwines (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    G.physicalVelocity P (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) t =
      B (D.physicalVelocity P f t) := by
  change G.frame P t
    (G.velocityPath P (pathLp T G.time_pos.le (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f)) t) = _
  rw [continuousVelocity_intertwines P D G A B hQ hQ₁ hback hback₁ hH,hQ]
  rfl

theorem physicalDerivative_intertwines (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    G.physicalDerivative P (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) t =
      B (D.physicalDerivative P f t) := by
  change G.frameDerivative P t
      (G.velocityPath P (pathLp T G.time_pos.le (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f)) t)+
    G.frame P t (G.accelerationPath P (B.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) t) = _
  rw [continuousVelocity_intertwines P D G A B hQ hQ₁ hback hback₁ hH,
    accelerationPath_intertwines P D G A B hQ hQ₁ hback hback₁ hH,hQ₁,hQ,← map_add]
  rfl

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual zero angular mean of the history solution

Angle-independent coefficients commute with the genuine cylinder average,
including the adjoint test maps. The constructed inverse and its continuous
velocity therefore preserve zero mean. No pointwise mean condition is assumed
on the solution.
-/

noncomputable section

namespace EulerLpCylinderRectangular

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerCylinderAngleAverage
  EulerBoundedFieldCalculus
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem fullOperatorMap_adjoint (Q : Space →ᵇ U →L[ℝ] E) :
    (fullOperatorMap P Q).adjoint = fullOperatorMap P (adjointMap Q) := by
  change (EulerLpOperatorField.full (liftMeasure P) (fieldLift P Q)).adjoint = _
  rw [EulerLpOperatorField.full_adjoint]
  rfl

theorem average_fullOperator_back (Q : Space →ᵇ U →L[ℝ] E) (u : CylinderL2 P U) :
    fullOperatorMap P Q ((average P).adjoint u) =
      (average P).adjoint (fullOperatorMap P Q u) := by
  have hc (v : CylinderL2 P E) :
      average P ((fullOperatorMap P Q).adjoint v) =
        (fullOperatorMap P Q).adjoint (average P v) := by
    rw [fullOperatorMap_adjoint]
    exact average_fullOperator P (adjointMap Q) v
  apply ext_inner_right ℝ
  intro v
  calc
    ⟪fullOperatorMap P Q ((average P).adjoint u),v⟫_ℝ =
        ⟪(average P).adjoint u,(fullOperatorMap P Q).adjoint v⟫_ℝ :=
      (adjoint_inner_right (fullOperatorMap P Q) _ _).symm
    _ = ⟪u,average P ((fullOperatorMap P Q).adjoint v)⟫_ℝ := adjoint_inner_left _ _ _
    _ = ⟪u,(fullOperatorMap P Q).adjoint (average P v)⟫_ℝ := congrArg (inner ℝ u) (hc v)
    _ = ⟪fullOperatorMap P Q u,average P v⟫_ℝ := adjoint_inner_right _ _ _
    _ = ⟪(average P).adjoint (fullOperatorMap P Q u),v⟫_ℝ := (adjoint_inner_left _ _ _).symm

end EulerLpCylinderRectangular

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerLpCylinderTranslation
  EulerLpCylinderRectangular EulerCylinderAngleAverage EulerTimeLp EulerTimeLpBoundedMap
  EulerTransverseGramInverse

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

theorem velocityPath_average (f : TimeLp T (CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    D.velocityPath P (timeLift T (average P) f) t = average P (D.velocityPath P f t) :=
  D.velocityPath_intertwines P D (average P) (average P)
    (fun t u => (average_fullOperator P (D.Q t) u).symm)
    (fun t u => (average_fullOperator P (D.Q₁ t) u).symm)
    (fun t u => average_fullOperator_back P (D.Q t) u)
    (fun t u => average_fullOperator_back P (D.Q₁ t) u)
    (fun t u => (average_fullOperator P (D.H t) u).symm) f t

theorem accelerationPath_average (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    D.accelerationPath P (pathAverage P f) t = average P (D.accelerationPath P f t) :=
  D.accelerationPath_intertwines P D (average P) (average P)
    (fun t u => (average_fullOperator P (D.Q t) u).symm)
    (fun t u => (average_fullOperator P (D.Q₁ t) u).symm)
    (fun t u => average_fullOperator_back P (D.Q t) u)
    (fun t u => average_fullOperator_back P (D.Q₁ t) u)
    (fun t u => (average_fullOperator P (D.H t) u).symm) f t

theorem physicalVelocity_average (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    D.physicalVelocity P (pathAverage P f) t = average P (D.physicalVelocity P f t) :=
  D.physicalVelocity_intertwines P D (average P) (average P)
    (fun t u => (average_fullOperator P (D.Q t) u).symm)
    (fun t u => (average_fullOperator P (D.Q₁ t) u).symm)
    (fun t u => average_fullOperator_back P (D.Q t) u)
    (fun t u => average_fullOperator_back P (D.Q₁ t) u)
    (fun t u => (average_fullOperator P (D.H t) u).symm) f t

theorem physicalDerivative_average (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    D.physicalDerivative P (pathAverage P f) t = average P (D.physicalDerivative P f t) :=
  D.physicalDerivative_intertwines P D (average P) (average P)
    (fun t u => (average_fullOperator P (D.Q t) u).symm)
    (fun t u => (average_fullOperator P (D.Q₁ t) u).symm)
    (fun t u => average_fullOperator_back P (D.Q t) u)
    (fun t u => average_fullOperator_back P (D.Q₁ t) u)
    (fun t u => (average_fullOperator P (D.H t) u).symm) f t

theorem accelerationPath_zero (t : Icc (0 : ℝ) T) : D.accelerationPath P 0 t = 0 := by
  have hz : pathLp T D.time_pos.le (0 : C(Icc (0 : ℝ) T,CylinderL2 P E)) = 0 :=
    map_zero (pathLpOperator T D.time_pos.le)
  change gramInverse (D.frame P t) D.lower D.lower_pos (D.frame_lower P t)
    ((D.frame P t).adjoint (0-(2 : ℝ) • D.frameDerivative P t
      (D.velocityPath P (pathLp T D.time_pos.le 0) t))) = 0
  rw [hz]
  simp only [map_zero,ContinuousMap.zero_apply,smul_zero,sub_zero]

theorem physicalVelocity_zero (t : Icc (0 : ℝ) T) : D.physicalVelocity P 0 t = 0 := by
  have hz : pathLp T D.time_pos.le (0 : C(Icc (0 : ℝ) T,CylinderL2 P E)) = 0 :=
    map_zero (pathLpOperator T D.time_pos.le)
  change D.frame P t (D.velocityPath P (pathLp T D.time_pos.le 0) t) = 0
  rw [hz]
  simp only [map_zero,ContinuousMap.zero_apply]

theorem physicalDerivative_zero (t : Icc (0 : ℝ) T) : D.physicalDerivative P 0 t = 0 := by
  have hz : pathLp T D.time_pos.le (0 : C(Icc (0 : ℝ) T,CylinderL2 P E)) = 0 :=
    map_zero (pathLpOperator T D.time_pos.le)
  change D.frameDerivative P t (D.velocityPath P (pathLp T D.time_pos.le 0) t)+
    D.frame P t (D.accelerationPath P 0 t) = 0
  rw [hz,D.accelerationPath_zero P t]
  simp only [map_zero,ContinuousMap.zero_apply,add_zero]

variable (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (hf : ∀ t, average P (f t) = 0)

omit [CompleteSpace E] in
include hf in
private theorem averagedPath_zero : pathAverage P f = 0 := by
  apply ContinuousMap.ext
  intro t
  exact hf t

include hf in
theorem velocityPath_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.velocityPath P (pathLp T D.time_pos.le f) t) = 0 := by
  have hz : timeLift T (average P) (pathLp T D.time_pos.le f) = 0 := by
    rw [← pathLp_timeLift]
    change pathLp T D.time_pos.le (pathAverage P f) = 0
    rw [averagedPath_zero P f hf]
    exact map_zero (pathLpOperator T D.time_pos.le)
  have h := D.velocityPath_average P (pathLp T D.time_pos.le f) t
  rw [hz,map_zero,ContinuousMap.zero_apply] at h
  exact h.symm

include hf in
theorem accelerationPath_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.accelerationPath P f t) = 0 := by
  rw [← D.accelerationPath_average P f t,averagedPath_zero P f hf,D.accelerationPath_zero P t]

include hf in
theorem physicalVelocity_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.physicalVelocity P f t) = 0 := by
  rw [← D.physicalVelocity_average P f t,averagedPath_zero P f hf,D.physicalVelocity_zero P t]

include hf in
theorem physicalDerivative_mean_zero (t : Icc (0 : ℝ) T) :
    average P (D.physicalDerivative P f t) = 0 := by
  rw [← D.physicalDerivative_average P f t,averagedPath_zero P f hf,D.physicalDerivative_zero P t]

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The literal spatial equation of the actual cylinder history

The Hilbert-space projected equation is an equality of genuine L² fields.
The adjoint multiplier identity turns it into the pointwise matrix equation
almost everywhere. Its normal residual is exactly the scalar source in (11).
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerTransverseGramInverse EulerTransverseNormalResidual EulerBoundedFieldCalculus
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)
  (f : C(Icc (0 : ℝ) T,CylinderL2 P E))

/-- The exact source equation (10) for the actual cylinder representatives. -/
theorem coordinate_equation_ae (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂liftMeasure P,
      gram (D.Q t x.1) (D.accelerationPath P f t x) =
        (D.Q t x.1).adjoint (f t x-(2 : ℝ) •
          D.Q₁ t x.1 (D.velocityPath P (pathLp T D.time_pos.le f) t x)) := by
  let v := D.velocityPath P (pathLp T D.time_pos.le f) t
  let a := D.accelerationPath P f t
  let r := f t-(2 : ℝ) • fullOperatorMap P (D.Q₁ t) v
  have he : (fullOperatorMap P (D.Q t)).adjoint (fullOperatorMap P (D.Q t) a) =
      (fullOperatorMap P (D.Q t)).adjoint r := D.projected_equation P f t
  rw [fullOperatorMap_adjoint] at he
  filter_upwards [
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (adjointMap (D.Q t)))
      (fullOperatorMap P (D.Q t) a),
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.Q t)) a,
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (adjointMap (D.Q t))) r,
    Lp.coeFn_sub (f t) ((2 : ℝ) • fullOperatorMap P (D.Q₁ t) v),
    Lp.coeFn_smul (2 : ℝ) (fullOperatorMap P (D.Q₁ t) v),
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.Q₁ t)) v]
    with x hl hq hr hsub hsmul hq₁
  have hp := congrArg (fun w : CylinderL2 P U => w x) he
  change fullOperatorMap P (adjointMap (D.Q t)) (fullOperatorMap P (D.Q t) a) x =
    fullOperatorMap P (adjointMap (D.Q t)) r x at hp
  change fullOperatorMap P (adjointMap (D.Q t)) (fullOperatorMap P (D.Q t) a) x =
    (D.Q t x.1).adjoint (fullOperatorMap P (D.Q t) a x) at hl
  change fullOperatorMap P (D.Q t) a x = D.Q t x.1 (a x) at hq
  change fullOperatorMap P (adjointMap (D.Q t)) r x = (D.Q t x.1).adjoint (r x) at hr
  change fullOperatorMap P (D.Q₁ t) v x = D.Q₁ t x.1 (v x) at hq₁
  rw [hl,hq,hr] at hp
  change r x = f t x-((2 : ℝ) • fullOperatorMap P (D.Q₁ t) v) x at hsub
  change ((2 : ℝ) • fullOperatorMap P (D.Q₁ t) v) x =
    (2 : ℝ) • (fullOperatorMap P (D.Q₁ t) v x) at hsmul
  rw [hsub,hsmul,hq₁] at hp
  exact hp

theorem physicalVelocity_ae (t : Icc (0 : ℝ) T) :
    D.physicalVelocity P f t =ᵐ[liftMeasure P] fun x =>
      D.Q t x.1 (D.velocityPath P (pathLp T D.time_pos.le f) t x) :=
  EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.Q t)) _

theorem physicalDerivative_ae (t : Icc (0 : ℝ) T) :
    D.physicalDerivative P f t =ᵐ[liftMeasure P] fun x =>
      D.Q₁ t x.1 (D.velocityPath P (pathLp T D.time_pos.le f) t x)+
        D.Q t x.1 (D.accelerationPath P f t x) := by
  let v := D.velocityPath P (pathLp T D.time_pos.le f) t
  let a := D.accelerationPath P f t
  filter_upwards [
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.Q₁ t)) v,
    EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (D.Q t)) a,
    Lp.coeFn_add (fullOperatorMap P (D.Q₁ t) v) (fullOperatorMap P (D.Q t) a)]
    with x h₁ h₂ hs
  exact hs.trans (congrArg₂ (·+·) h₁ h₂)

/-- The scalar normal source in (11), derived from the actual inverse. -/
theorem physical_balance_ae
    (M : Icc (0 : ℝ) T → Space → E →L[ℝ] E) (m : Icc (0 : ℝ) T → Space → E)
    (hm : ∀ t x, m t x ≠ 0)
    (hTangent : ∀ t x v, ⟪m t x,D.Q t x v⟫_ℝ = 0)
    (hRange : ∀ t x η, ⟪m t x,η⟫_ℝ = 0 → ∃ v, D.Q t x v = η)
    (hFlow : ∀ t x, D.Q₁ t x = (M t x).comp (D.Q t x))
    (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂liftMeasure P,
      D.physicalDerivative P f t x+M t x.1 (D.physicalVelocity P f t x)+
        ((⟪m t x.1,f t x⟫_ℝ-2*⟪m t x.1,M t x.1 (D.physicalVelocity P f t x)⟫_ℝ)/
          ‖m t x.1‖^2) • m t x.1 = f t x := by
  filter_upwards [D.coordinate_equation_ae P f t,D.physicalVelocity_ae P f t,
    D.physicalDerivative_ae P f t] with x he hv hd
  rw [hv,hd]
  exact physical_velocity_balance (D.Q t x.1) (D.Q₁ t x.1) (M t x.1) (m t x.1)
    (hm t x.1) (hTangent t x.1) (hRange t x.1) (hFlow t x.1) _ _ _ he

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual history solve commutes with all mixed spatial/angular translations. -/

noncomputable section

namespace EulerLpCylinderRectangular

open Set ContinuousLinearMap EulerLiftedGradientSpace EulerLpCylinderTranslation EulerMeanCoefficients
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem fullOperator_translation_back (a : LiftTangent) (Q : EulerSmoothLimit.Space →ᵇ U →L[ℝ] E)
    (u : CylinderL2 P U) :
    fullOperatorMap P Q (((translate P a).toContinuousLinearMap).adjoint u) =
      ((translate P a).toContinuousLinearMap).adjoint
        (fullOperatorMap P (translated Q a.1) u) := by
  rw [translate_adjoint,translate_adjoint]
  change fullOperatorMap P Q (translate P (-a) u) =
    translate P (-a) (fullOperatorMap P (translated Q a.1) u)
  have he := congrArg (translate (V := E) P (-a))
    (fullOperator_translation P a Q (translate P (-a) u))
  simpa only [translate_add,add_neg_cancel,neg_add_cancel,translate_zero] using he.symm

end EulerLpCylinderRectangular

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerTimeLpBoundedMap EulerVolterraConvolution EulerMeanCoefficients
open scoped BoundedContinuousFunction

variable {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

/-- The actual translated coefficient fields, with their inherited pointwise
time derivatives and unchanged coercivity constants. -/
def shifted (a : Space) : Coefficients T U E where
  time_pos := D.time_pos
  Q := translateCoefficientPath D.Q a
  Q₁ := translateCoefficientPath D.Q₁ a
  Q₂ := translateCoefficientPath D.Q₂ a
  H := translateCoefficientPath D.H a
  lower := D.lower
  lower_pos := D.lower_pos
  lower_bound t x v := D.lower_bound t (x+a) v
  derivative t ht x := D.derivative t ht (x+a)
  second_derivative t ht x := D.second_derivative t ht (x+a)
  jacobi t x v := D.jacobi t (x+a) v
  potential := D.potential
  potential_nonneg := D.potential_nonneg
  potential_bound t x v := D.potential_bound t (x+a) v
  small := D.small

variable (P : ℝ) [Fact (0 < P)]

omit [CompleteSpace U] [CompleteSpace E] in
theorem shifted_frame (a : LiftTangent) (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    (D.shifted a.1).frame P t (translate P a u) = translate P a (D.frame P t u) :=
  fullOperator_translation P a (D.Q t) u

omit [CompleteSpace U] [CompleteSpace E] in
theorem shifted_frameDerivative (a : LiftTangent) (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    (D.shifted a.1).frameDerivative P t (translate P a u) = translate P a (D.frameDerivative P t u) :=
  fullOperator_translation P a (D.Q₁ t) u

omit [CompleteSpace U] [CompleteSpace E] in
theorem shifted_hessian (a : LiftTangent) (t : Icc (0 : ℝ) T) (u : CylinderL2 P E) :
    (D.shifted a.1).hessian P t (translate P a u) = translate P a (D.hessian P t u) :=
  fullOperator_translation P a (D.H t) u

theorem shifted_frame_back (a : LiftTangent) (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.frame P t (((translate P a).toContinuousLinearMap).adjoint u) =
      ((translate P a).toContinuousLinearMap).adjoint ((D.shifted a.1).frame P t u) :=
  fullOperator_translation_back P a (D.Q t) u

theorem shifted_frameDerivative_back (a : LiftTangent) (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.frameDerivative P t (((translate P a).toContinuousLinearMap).adjoint u) =
      ((translate P a).toContinuousLinearMap).adjoint ((D.shifted a.1).frameDerivative P t u) :=
  fullOperator_translation_back P a (D.Q₁ t) u

theorem velocityLp_translation (a : LiftTangent) (f : TimeLp T (CylinderL2 P E)) :
    (D.shifted a.1).velocityLp P (timeLift T (translate P a).toContinuousLinearMap f) =
      timeLift T (translate P a).toContinuousLinearMap (D.velocityLp P f) :=
  D.velocityLp_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (D.shifted_frame P a) (D.shifted_frameDerivative P a)
    (D.shifted_frame_back P a) (D.shifted_frameDerivative_back P a) (D.shifted_hessian P a) f

theorem velocityPath_translation (a : LiftTangent) (f : TimeLp T (CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    (D.shifted a.1).velocityPath P (timeLift T (translate P a).toContinuousLinearMap f) t =
      translate P a (D.velocityPath P f t) :=
  D.velocityPath_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (D.shifted_frame P a) (D.shifted_frameDerivative P a)
    (D.shifted_frame_back P a) (D.shifted_frameDerivative_back P a) (D.shifted_hessian P a) f t

theorem continuousVelocity_translation (a : LiftTangent)
    (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    (D.shifted a.1).velocityPath P (pathLp T D.time_pos.le (pathTranslate P a f)) t =
      translate P a (D.velocityPath P (pathLp T D.time_pos.le f) t) :=
  D.continuousVelocity_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (D.shifted_frame P a) (D.shifted_frameDerivative P a)
    (D.shifted_frame_back P a) (D.shifted_frameDerivative_back P a) (D.shifted_hessian P a) f t

theorem accelerationPath_translation (a : LiftTangent)
    (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    (D.shifted a.1).accelerationPath P (pathTranslate P a f) t = translate P a (D.accelerationPath P f t) :=
  D.accelerationPath_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (D.shifted_frame P a) (D.shifted_frameDerivative P a)
    (D.shifted_frame_back P a) (D.shifted_frameDerivative_back P a) (D.shifted_hessian P a) f t

theorem physicalVelocity_translation (a : LiftTangent)
    (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    (D.shifted a.1).physicalVelocity P (pathTranslate P a f) t = translate P a (D.physicalVelocity P f t) :=
  D.physicalVelocity_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (D.shifted_frame P a) (D.shifted_frameDerivative P a)
    (D.shifted_frame_back P a) (D.shifted_frameDerivative_back P a) (D.shifted_hessian P a) f t

theorem physicalDerivative_translation (a : LiftTangent)
    (f : C(Icc (0 : ℝ) T,CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    (D.shifted a.1).physicalDerivative P (pathTranslate P a f) t = translate P a (D.physicalDerivative P f t) :=
  D.physicalDerivative_intertwines P (D.shifted a.1)
    (translate P a).toContinuousLinearMap (translate P a).toContinuousLinearMap
    (D.shifted_frame P a) (D.shifted_frameDerivative P a)
    (D.shifted_frame_back P a) (D.shifted_frameDerivative_back P a) (D.shifted_hessian P a) f t

end EulerCylinderDirichlet.Coefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual all-order parameter regularity of the transverse inverse

The fixed Hilbert-space operator is assembled from the prescribed coefficient
paths and their true Bochner multipliers. Its coercive inverse is the previously
constructed transverse solution. Smoothness of every finite order follows from
coefficient smoothness; no regularity of a pre-existing inverse is assumed.
-/

noncomputable section

open scoped ContDiff

namespace EulerTransverseParameterRegularity

open Set InnerProductSpace ContinuousLinearMap
  EulerTimeLp EulerTerminalTimePrimitive EulerVolterraConvolution
  EulerTimeH1OperatorProduct EulerTimeH1FrameTransport EulerTimeLpCoefficientMap
  EulerTransverseVariationalInverse EulerTransverseGramInverse
  EulerTransverseCoordinateRegularity EulerTransverseFixedSpaceInverse
  EulerCoerciveProjection EulerHilbertCoerciveParameter

variable {P U E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : P → C(Icc (0 : ℝ) T, E →L[ℝ] E))
  {n : ℕ∞ω}

/-- Adjoint regularity with both operator spaces fixed before composition. -/
theorem contDiff_adjoint {A : P → U →L[ℝ] E} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x => (A x).adjoint) := by
  have hAdj : ContDiff ℝ n (realAdjoint (U := U) (E := E)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := U →L[ℝ] E) (F := E →L[ℝ] U) _
  exact hAdj.comp hA

omit [CompleteSpace U] [CompleteSpace E] in
/-- Parameter regularity of the actual H¹ physical derivative map. -/
theorem contDiff_fixedFrameDerivative (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) :
    ContDiff ℝ n (fun x => fixedFrameDerivative T hT (Q x) (Q₁ x)) := by
  exact (contDiff_productDerivative T hT Q Q₁ hQ hQ₁).clm_comp contDiff_const

omit [CompleteSpace U] [CompleteSpace E] in
/-- Parameter regularity of the actual physical displacement map. -/
theorem contDiff_fixedFramePrimitive (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) :
    ContDiff ℝ n (fun x => fixedFramePrimitive T hT (Q x) (Q₁ x)) := by
  exact contDiff_const.clm_comp (contDiff_fixedFrameDerivative T hT Q Q₁ hQ hQ₁)

/-- Parameter regularity of the genuine transported form on the fixed space. -/
theorem contDiff_fixedFrameOperator (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (fun x => fixedFrameOperator T hT (Q x) (Q₁ x) (H x)) := by
  have hD := contDiff_fixedFrameDerivative T hT Q Q₁ hQ hQ₁
  have hA : ContDiff ℝ n (fun x => dirichletOperator (primitiveTimeLp T hT)
      (timeMultiplier T hT (H x))) := by
    exact contDiff_const.sub
      (contDiff_const.clm_comp ((contDiff_timeMultiplier T hT H hH).clm_comp contDiff_const))
  exact ((realAdjoint (U := zeroTraceDerivatives (U := U) T hT)
    (E := TimeLp T E)).contDiff.comp hD).clm_comp (hA.clm_comp hD)

variable (c : ℝ) (hc : 0 < c)
  (hLower : ∀ x t v, c * ‖v‖^2 ≤ ‖Q x t v‖^2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K)
  (hPotential : ∀ x t v, ⟪H x t v, v⟫_ℝ ≤ K * ‖v‖^2)
  (hsmall : K * (T^2/2) ≤ 1/2)

/-- The actual fixed-space forcing-to-solution operator has every prescribed
order of coefficient regularity, including smoothness. -/
theorem contDiff_fixedFrameSolver (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (fun x =>
      fixedFrameSolver T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
        K hK (hPotential x) hsmall) := by
  have hA := contDiff_fixedFrameOperator T hT Q Q₁ H hQ hQ₁ hH
  have hi := contDiff_coerciveInverse_variable
    (fun x => fixedFrameOperator T hT (Q x) (Q₁ x) (H x))
    (fun x => fixedCoercivity T (Q x) (Q₁ x) c)
    (fun x => fixedCoercivity_pos T hT (Q x) (Q₁ x) c hc)
    (fun x => fixedFrameOperator_coercive T hT (Q x) (Q₁ x) (H x)
      c hc (hLower x) (hd x) K hK (hPotential x) hsmall) hA
  have hZ := contDiff_fixedFramePrimitive T hT Q Q₁ hQ hQ₁
  exact hi.clm_comp (contDiff_adjoint hZ).neg

/-- Actual parameter regularity for a parameterized forcing. -/
theorem contDiff_fixedFrameSolution (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hH : ContDiff ℝ n H) (f : P → TimeLp T E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x =>
      fixedFrameSolver T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
        K hK (hPotential x) hsmall (f x)) :=
  (contDiff_fixedFrameSolver T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH).clm_apply hf

include hd in
/-- The coordinates of the original physical transverse solve inherit the
proved parameter regularity through equality with the fixed-space inverse. -/
theorem contDiff_transverse_coordinates
    (m : P → Icc (0 : ℝ) T → E)
    (hTangent : ∀ x t v, ⟪m x t, Q x t v⟫_ℝ = 0)
    (hRange : ∀ x t η, ⟪m x t, η⟫_ℝ = 0 → ∃ v : U, Q x t v = η)
    (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) (hH : ContDiff ℝ n H)
    (f : P → TimeLp T E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => coordinateDerivative T hT (Q x) (Q₁ x) c hc (hLower x)
      (transverseSolver T hT (m x) (H x) K hK (hPotential x) hsmall (f x) : TimeLp T E)) := by
  have hsol := (zeroTraceDerivatives (U := U) T hT).subtypeL.contDiff.comp
    (contDiff_fixedFrameSolution T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH f hf)
  convert hsol using 1
  funext x
  have heq := fixedFrameSolver_eq_transverse T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
    K hK (hPotential x) hsmall (m x) (hTangent x) (hRange x) (f x)
  exact congrArg (fun v : zeroTraceDerivatives (U := U) T hT => (v : TimeLp T U)) heq.symm

include hd in
/-- The physical velocity of the original constructed inverse has the actual
parameter regularity of the prescribed frame and forcing. -/
theorem contDiff_transverse_velocity
    (m : P → Icc (0 : ℝ) T → E)
    (hTangent : ∀ x t v, ⟪m x t, Q x t v⟫_ℝ = 0)
    (hRange : ∀ x t η, ⟪m x t, η⟫_ℝ = 0 → ∃ v : U, Q x t v = η)
    (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) (hH : ContDiff ℝ n H)
    (f : P → TimeLp T E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => timeMultiplier T hT (Q x)
      (coordinateDerivative T hT (Q x) (Q₁ x) c hc (hLower x)
        (transverseSolver T hT (m x) (H x) K hK (hPotential x) hsmall (f x) : TimeLp T E))) :=
  (contDiff_timeMultiplier T hT Q hQ).clm_apply
    (contDiff_transverse_coordinates T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
      m hTangent hRange hQ hQ₁ hH f hf)

end EulerTransverseParameterRegularity
end
end EulerChunkUnit


