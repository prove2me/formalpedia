-- Prove2me | Definitions.hex_fa.hex_eb.Def_EulerChunk3641_019da
-- name    : EulerChunk3641_019da
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:47:15.337048+00:00
-- url     : https://prove2.me/theorems/faeb5904-9417-5556-84b7-840193a0dcd6
-- title:
--   EulerChunk3641_019da
-- statement:
--   EulerChunk3641_019da is the next chunk after EulerChunk3641_019cb in the Euler chunk development. Its sole first import is Definitions.Def_EulerChunk3641_019cb, now published on the server (PUBLISHED run516 1st poll, job 62177dea-3215-4b77-bc24-3af2db5896bc, theorem_id 36c68d99-61ff-5149-baa1-eef3e5584f12, server sha 69542203 == posted). The header is COMPLETE with sole L1 to 019cb per staging metadata (110 imports stripped, genuine EXIT0 at stage; 027cb lesson honored — sole-L1 rebuild EXIT0 this run before post, no failed bytes posted). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments; gate516 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019da (11s) WALL 12.85s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (wave2/euler-chunk/sandbox; sandbox byte-identical, sha asserted; sandbox-clear 0s, cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/euler/019da-successor/metadata.json (ef86dc06).

import Definitions.hex_36.hex_c6.Def_EulerChunk3641_019cb

section EulerChunkUnit

/-! The L² child fields used in the estimates are exactly the actual
first and second time derivatives of the composed particle map. -/

noncomputable section

namespace EulerChildParticleTime

open Set EulerSmoothLimit

variable {T : ℝ}

/-- Compatibility of two actual realizations of the six input fields.
These are literal value identities, not derivative or output assumptions. -/
structure Representation (G : Icc (0 : ℝ) T → EulerChildParticleFieldBounds.Data)
    (P P₁ P₂ D D₁ D₂ : SmoothTimeField (Icc (0 : ℝ) T) Space Space) : Prop where
  parentDisplacement : ∀ t x, (G t).parentDisplacement.field x=P.field t x
  parentVelocity : ∀ t x, (G t).parentVelocity.field x=P₁.field t x
  parentAcceleration : ∀ t x, (G t).parentAcceleration.field x=P₂.field t x
  displacement : ∀ t x, (G t).displacement.field x=D.field t x
  velocity : ∀ t x, (G t).velocity.field x=D₁.field t x
  acceleration : ∀ t x, (G t).acceleration.field x=D₂.field t x

namespace Representation

variable {G : Icc (0 : ℝ) T → EulerChildParticleFieldBounds.Data}
  {P P₁ P₂ D D₁ D₂ : SmoothTimeField (Icc (0 : ℝ) T) Space Space}
  (H : Representation G P P₁ P₂ D D₁ D₂)

include H

theorem childDisplacement (t : Icc (0 : ℝ) T) (x : Space) :
    (G t).childDisplacement.field x=(EulerChildParticleTime.displacement P D).field t x := by
  rw [EulerChildParticleFieldBounds.Data.childDisplacement_apply,displacement_apply]
  simp only [EulerChildParticleFieldBounds.Data.inner,H.parentDisplacement,H.displacement]

theorem childVelocity (t : Icc (0 : ℝ) T) (x : Space) :
    (G t).childVelocity.field x=(EulerChildParticleTime.velocity P P₁ D D₁).field t x := by
  rw [EulerChildParticleFieldBounds.Data.childVelocity_apply,velocity_apply]
  have he : (G t).parentDisplacement.field = (P.field t : Space → Space) :=
    funext (H.parentDisplacement t)
  simp only [EulerChildParticleFieldBounds.Data.inner,he,H.parentVelocity,H.displacement,H.velocity]

theorem childAcceleration (t : Icc (0 : ℝ) T) (x : Space) :
    (G t).childAcceleration.field x=(EulerChildParticleTime.acceleration P P₁ P₂ D D₁ D₂).field t x := by
  rw [EulerChildParticleFieldBounds.Data.childAcceleration_apply,acceleration_apply]
  have he : (G t).parentDisplacement.field = (P.field t : Space → Space) :=
    funext (H.parentDisplacement t)
  have he₁ : (G t).parentVelocity.field = (P₁.field t : Space → Space) :=
    funext (H.parentVelocity t)
  simp only [EulerChildParticleFieldBounds.Data.inner,he,he₁,
    H.parentAcceleration,H.displacement,H.velocity,H.acceleration]

variable {hT : 0 ≤ T}

theorem displacement_hasDerivWithinAt
    (hP : SmoothTimeField.TimeDerivative T hT P P₁)
    (hD : SmoothTimeField.TimeDerivative T hT D D₁)
    (t : Icc (0 : ℝ) T) (x : Space) :
    HasDerivWithinAt (fun s => (G (projIcc 0 T hT s)).childDisplacement.field x)
      ((G t).childVelocity.field x) (Icc (0 : ℝ) T) t := by
  have he : (fun s => (G (projIcc 0 T hT s)).childDisplacement.field x) =
      (fun s => (EulerChildParticleTime.displacement P D).realField T hT s x) := by
    funext s
    exact H.childDisplacement (projIcc 0 T hT s) x
  rw [he,H.childVelocity]
  exact displacement_time hP hD t x

theorem velocity_hasDerivWithinAt
    (hP : SmoothTimeField.TimeDerivative T hT P P₁)
    (hP₁ : SmoothTimeField.TimeDerivative T hT P₁ P₂)
    (hD : SmoothTimeField.TimeDerivative T hT D D₁)
    (hD₁ : SmoothTimeField.TimeDerivative T hT D₁ D₂)
    (t : Icc (0 : ℝ) T) (x : Space) :
    HasDerivWithinAt (fun s => (G (projIcc 0 T hT s)).childVelocity.field x)
      ((G t).childAcceleration.field x) (Icc (0 : ℝ) T) t := by
  have he : (fun s => (G (projIcc 0 T hT s)).childVelocity.field x) =
      (fun s => (EulerChildParticleTime.velocity P P₁ D D₁).realField T hT s x) := by
    funext s
    exact H.childVelocity (projIcc 0 T hT s) x
  rw [he,H.childAcceleration]
  exact velocity_time hP hP₁ hD hD₁ t x

theorem composition_hasDerivWithinAt
    (hP : SmoothTimeField.TimeDerivative T hT P P₁)
    (hD : SmoothTimeField.TimeDerivative T hT D D₁)
    (t : Icc (0 : ℝ) T) (x : Space) :
    HasDerivWithinAt (fun s =>
      let F := G (projIcc 0 T hT s)
      (x+F.displacement.field x)+F.parentDisplacement.field (x+F.displacement.field x))
      ((G t).childVelocity.field x) (Icc (0 : ℝ) T) t := by
  have h := (H.displacement_hasDerivWithinAt hP hD t x).const_add x
  have he : (fun s => x+(G (projIcc 0 T hT s)).childDisplacement.field x) =
      (fun s =>
        let F := G (projIcc 0 T hT s)
        (x+F.displacement.field x)+F.parentDisplacement.field (x+F.displacement.field x)) := by
    funext s
    rw [EulerChildParticleFieldBounds.Data.childDisplacement_apply]
    simp only [EulerChildParticleFieldBounds.Data.inner]
    abel
  rw [← he]
  exact h

end Representation
end EulerChildParticleTime
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual composed child coefficients form the next parent data.
The next spatial scale can be chosen independently of the current scale. -/

noncomputable section

namespace EulerParentPacketFrames.Parent

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerSmoothBanachFlow
  EulerGraphInvariantFlow EulerPacketVolumeDivergence MeasureTheory

variable (A : EulerParentPacketFrames.Parent)

theorem displacement_det_one (t : Icc (0 : ℝ) A.T) (x : Space) :
    (ContinuousLinearMap.id ℝ Space + fderiv ℝ (A.displacement.field t : Space → Space) x).det=1 := by
  have h := A.determinant t (A.ell⁻¹ • x)
  have hx : A.ell • (A.ell⁻¹ • x)=x := by
    rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  simpa only [hx,operatorMatrix_det] using h

variable {P : ℝ} [Fact (0 < P)] (G : EulerPhysicalGraphFlowBounds.Data P A.T)
  (k : ℝ) (m : Vector3) (hgraph : ∀ t z, graphConstraint k m (G.A.field t z)=0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

def child : EulerParentPacketFrames.Parent where
  T := A.T
  T_pos := A.T_pos
  ell := nextEll
  ell_pos := hnext
  ell_le_one := hnext1
  displacement := EulerChildParticleTime.displacement A.displacement
    (G.physicalDisplacementCoefficient k m A.ell)
  velocity := EulerChildParticleTime.velocity A.displacement A.velocity
    (G.physicalDisplacementCoefficient k m A.ell) (G.physicalVelocityCoefficient k m A.ell)
  acceleration := EulerChildParticleTime.acceleration A.displacement A.velocity A.acceleration
    (G.physicalDisplacementCoefficient k m A.ell) (G.physicalVelocityCoefficient k m A.ell)
    (G.physicalAccelerationCoefficient k m A.ell)
  displacement_time := EulerChildParticleTime.displacement_time A.displacement_time
    (G.physicalDisplacementCoefficient_time k m A.ell)
  velocity_time := EulerChildParticleTime.velocity_time A.displacement_time A.velocity_time
    (G.physicalDisplacementCoefficient_time k m A.ell)
    (G.physicalVelocityCoefficient_time k m A.ell)
  initial := G.childDisplacementCoefficient_zero k m A.ell A.displacement A.initial
  determinant t x := by
    rw [operatorMatrix_det]
    exact G.childDisplacementCoefficient_det_one k m A.ell hgraph A.ell_pos
      A.displacement A.displacement_det_one t (nextEll • x)

theorem child_particleMap (t : Icc (0 : ℝ) A.T) (x : Space) :
    x+(A.child G k m hgraph nextEll hnext hnext1).displacement.field t x =
      let y := (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t x
      y+A.displacement.field t y := by
  change x+(EulerChildParticleTime.displacement A.displacement
    (G.physicalDisplacementCoefficient k m A.ell)).field t x=_
  rw [EulerChildParticleTime.map_composition]
  have hi : x+(G.physicalDisplacementCoefficient k m A.ell).field t x =
      (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t x := by
    rw [G.physicalDisplacementCoefficient_eq k m A.ell A.ell_pos,
      G.displacementField_eq k m hgraph A.ell A.ell_pos,EulerSmoothBanachFlow.displacement_eq]
    abel
  rw [hi]

theorem child_fields_match
    (E : Icc (0 : ℝ) A.T → EulerChildParticleFieldBounds.Data)
    (hD : ∀ t x, (E t).parentDisplacement.field x=A.displacement.field t x)
    (hV : ∀ t x, (E t).parentVelocity.field x=A.velocity.field t x)
    (hW : ∀ t x, (E t).parentAcceleration.field x=A.acceleration.field t x)
    (hd : ∀ t, (E t).displacement=G.displacementField k m A.ell A.ell_pos t)
    (hv : ∀ t, (E t).velocity=G.velocityField k m A.ell A.ell_pos t)
    (hw : ∀ t, (E t).acceleration=G.accelerationFieldL2 k m A.ell A.ell_pos t)
    (t : Icc (0 : ℝ) A.T) (x : Space) :
    (E t).childDisplacement.field x=(A.child G k m hgraph nextEll hnext hnext1).displacement.field t x ∧
    (E t).childVelocity.field x=(A.child G k m hgraph nextEll hnext hnext1).velocity.field t x ∧
    (E t).childAcceleration.field x=(A.child G k m hgraph nextEll hnext hnext1).acceleration.field t x := by
  let H : EulerChildParticleTime.Representation E A.displacement A.velocity A.acceleration
      (G.physicalDisplacementCoefficient k m A.ell)
      (G.physicalVelocityCoefficient k m A.ell)
      (G.physicalAccelerationCoefficient k m A.ell) :=
    { parentDisplacement := hD
      parentVelocity := hV
      parentAcceleration := hW
      displacement := by
        intro u y
        rw [hd]
        exact (G.physicalDisplacementCoefficient_eq k m A.ell A.ell_pos u y).symm
      velocity := by
        intro u y
        rw [hv]
        exact (G.physicalVelocityCoefficient_eq k m A.ell A.ell_pos u y).symm
      acceleration := by
        intro u y
        rw [hw]
        exact (G.physicalAccelerationCoefficient_eq k m A.ell A.ell_pos u y).symm }
  exact ⟨H.childDisplacement t x,H.childVelocity t x,H.childAcceleration t x⟩

def childInverse (Y : Icc (0 : ℝ) A.T → Space → Space)
    (t : Icc (0 : ℝ) A.T) (x : Space) : Space :=
  (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward t (Y t x)

theorem childInverse_left (Y : Icc (0 : ℝ) A.T → Space → Space)
    (hYX : ∀ t x, Y t (x+A.displacement.field t x)=x)
    (t : Icc (0 : ℝ) A.T) (x : Space) :
    A.childInverse G k m Y t
      (x+(A.child G k m hgraph nextEll hnext hnext1).displacement.field t x)=x := by
  rw [A.child_particleMap G k m hgraph nextEll hnext hnext1]
  change (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward t
    (Y t (_+A.displacement.field t _))=x
  rw [hYX]
  exact (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward_forward t x

theorem childInverse_right (Y : Icc (0 : ℝ) A.T → Space → Space)
    (hXY : ∀ t x, Y t x+A.displacement.field t (Y t x)=x)
    (t : Icc (0 : ℝ) A.T) (x : Space) :
    A.childInverse G k m Y t x+
      (A.child G k m hgraph nextEll hnext hnext1).displacement.field t
        (A.childInverse G k m Y t x)=x := by
  rw [A.child_particleMap G k m hgraph nextEll hnext hnext1]
  change
    (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t
        ((flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward t (Y t x)) +
      A.displacement.field t
        ((flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t
          ((flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward t (Y t x)))=x
  rw [(flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward_backward]
  exact hXY t x

theorem childInverse_joint_continuous (Y : Icc (0 : ℝ) A.T → Space → Space)
    (hY : Continuous (Function.uncurry Y)) :
    Continuous (Function.uncurry (A.childInverse G k m Y)) :=
  (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).backward_joint_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk hY)

theorem child_particleMap_measurePreserving
    (hparent : ∀ t, MeasurePreserving (fun x => x+A.displacement.field t x) volume volume)
    (t : Icc (0 : ℝ) A.T) :
    MeasurePreserving
      (fun x => x+(A.child G k m hgraph nextEll hnext hnext1).displacement.field t x) volume volume := by
  have he : (fun x => x+(A.child G k m hgraph nextEll hnext hnext1).displacement.field t x) =
      (fun y => y+A.displacement.field t y) ∘
        (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t :=
    funext (A.child_particleMap G k m hgraph nextEll hnext hnext1 t)
  rw [he]
  exact (hparent t).comp
    (physical_forward_measurePreserving k m A.T G.time_nonneg G.A hgraph G.divergence
      A.ell A.ell_pos.ne' t)

end EulerParentPacketFrames.Parent
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed child particle velocity is the Eulerian pushforward
of the actual graph velocity. The normalized packet formula follows
from the literal lifted coefficient, with the physical scale explicit. -/

noncomputable section

namespace EulerPhysicalGraphFlowBounds.Data

open Set EulerLiftedGradientSpace EulerGraphInvariantFlow EulerSmoothBanachFlow EulerSmoothFlowGevrey

variable {P T : ℝ} [Fact (0 < P)] (G : EulerPhysicalGraphFlowBounds.Data P T)
  (k : ℝ) (m : Vector3) (ell : ℝ) (hell : 0 < ell)
  (hgraph : ∀ t z, graphConstraint k m (G.A.field t z)=0)

include hgraph hell in
theorem physicalDisplacementCoefficient_position (t : Icc (0 : ℝ) T) (x : Vector3) :
    x+(G.physicalDisplacementCoefficient k m ell).field t x =
      (flowData T G.time_nonneg (physicalCoefficient k m T G.A ell)).forward t x := by
  rw [G.physicalDisplacementCoefficient_eq k m ell hell,
    G.displacementField_eq k m hgraph ell hell,displacement_eq]
  abel

include hgraph hell in
theorem physicalVelocityCoefficient_material (t : Icc (0 : ℝ) T) (x : Vector3) :
    (G.physicalVelocityCoefficient k m ell).field t x =
      (physicalCoefficient k m T G.A ell).field t
        ((flowData T G.time_nonneg (physicalCoefficient k m T G.A ell)).forward t x) := by
  rw [G.physicalVelocityCoefficient_eq k m ell hell,G.velocityField_eq k m hgraph ell hell]
  rfl

end EulerPhysicalGraphFlowBounds.Data

namespace EulerParentPacketFrames.Parent

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerGraphInvariantFlow EulerSmoothBanachFlow
  EulerMetricTransport

variable (A : EulerParentPacketFrames.Parent)
  {P : ℝ} [Fact (0 < P)] (G : EulerPhysicalGraphFlowBounds.Data P A.T)
  (k : ℝ) (m : Vector3) (hgraph : ∀ t z, graphConstraint k m (G.A.field t z)=0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

def graphPushforwardVelocity (Y u : Icc (0 : ℝ) A.T → Space → Space)
    (t : Icc (0 : ℝ) A.T) (x : Space) : Space :=
  u t x + (ContinuousLinearMap.id ℝ Space + fderiv ℝ (A.displacement.field t : Space → Space) (Y t x))
    ((physicalCoefficient k m A.T G.A A.ell).field t (Y t x))

theorem child_position (t : Icc (0 : ℝ) A.T) (x : Space) :
    (A.child G k m hgraph nextEll hnext hnext1).position t x =
      A.position t ((flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t x) :=
  A.child_particleMap G k m hgraph nextEll hnext hnext1 t x

theorem child_velocity_formula (t : Icc (0 : ℝ) A.T) (x : Space) :
    (A.child G k m hgraph nextEll hnext hnext1).velocity.field t x =
      let y := (flowData A.T G.time_nonneg (physicalCoefficient k m A.T G.A A.ell)).forward t x
      A.velocity.field t y +
        (ContinuousLinearMap.id ℝ Space + fderiv ℝ (A.displacement.field t : Space → Space) y)
          ((physicalCoefficient k m A.T G.A A.ell).field t y) := by
  change (EulerChildParticleTime.velocity A.displacement A.velocity
    (G.physicalDisplacementCoefficient k m A.ell) (G.physicalVelocityCoefficient k m A.ell)).field t x=_
  rw [EulerChildParticleTime.velocity_apply,
    G.physicalDisplacementCoefficient_position k m A.ell A.ell_pos hgraph,
    G.physicalVelocityCoefficient_material k m A.ell A.ell_pos hgraph]
  simp only [_root_.add_apply,ContinuousLinearMap.id_apply]
  abel

theorem child_velocity_pushforward (Y u : Icc (0 : ℝ) A.T → Space → Space)
    (hYX : ∀ t x, Y t (A.position t x)=x)
    (hvelocity : ∀ t x, A.velocity.field t x=u t (A.position t x))
    (t : Icc (0 : ℝ) A.T) (x : Space) :
    (A.child G k m hgraph nextEll hnext hnext1).velocity.field t x =
      A.graphPushforwardVelocity G k m Y u t
        ((A.child G k m hgraph nextEll hnext hnext1).position t x) := by
  rw [A.child_velocity_formula G k m hgraph nextEll hnext hnext1,graphPushforwardVelocity,
    A.child_position G k m hgraph nextEll hnext hnext1,hYX]
  dsimp only
  rw [hvelocity]

theorem graphPushforwardVelocity_packet
    (Y u : Icc (0 : ℝ) A.T → Space → Space) (κ : ℝ)
    (z : Icc (0 : ℝ) A.T → LiftTangent → Space)
    (hlift : ∀ t q, G.A.field t q=transportDirection κ m (z t q))
    (t : Icc (0 : ℝ) A.T) (x : Space) :
    A.graphPushforwardVelocity G k m Y u t x =
      u t x + A.ell • (κ • A.frame.field t (A.ell⁻¹ • Y t x)
        (z t (graphLinear k m (A.ell⁻¹ • Y t x)))) := by
  rw [graphPushforwardVelocity,physicalCoefficient_apply,hlift]
  change u t x +
    (ContinuousLinearMap.id ℝ Space + fderiv ℝ (A.displacement.field t : Space → Space) (Y t x))
      (A.ell • (κ • z t (graphLinear k m (A.ell⁻¹ • Y t x))))=_
  rw [map_smul,map_smul,A.frame_apply]
  have hx : A.ell • (A.ell⁻¹ • Y t x)=Y t x := by
    rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  rw [hx]

end EulerParentPacketFrames.Parent
end
end EulerChunkUnit

section EulerChunkUnit

/-! The real periodic lift of a genuine cylinder H3 field is bounded and
continuous. This construction uses the cylinder norm, never an L² norm on
the full real covering space. -/

noncomputable section


namespace EulerCylinderBoundedCover

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolevSpace EulerCylinderSmoothOrbit EulerLpCylinderTranslation
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

private local instance : NormedAddCommGroup (SobolevSpace P 3) := inferInstance
private local instance : NormedSpace ℝ (SobolevSpace P 3) := inferInstance
private local instance : NormedAddCommGroup (LiftTangent →ᵇ Space) := inferInstance
private local instance : NormedSpace ℝ (LiftTangent →ᵇ Space) := inferInstance

def cover (u : SobolevSpace P 3) : LiftTangent →ᵇ Space :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => EulerSobolevPointEvaluation.pointEvaluation P (coveringMap P x) u)
    ((EulerSobolevPointEvaluation.representative_continuous P u).comp
      (coveringMap_isOpenQuotient P).continuous)
    (sobolevEmbeddingConstant P 3 * ‖u‖)
    (fun x => EulerSobolevPointEvaluation.representative_bound P u (coveringMap P x))

@[simp] theorem cover_apply (u : SobolevSpace P 3) (x : LiftTangent) :
    cover P u x = EulerSobolevPointEvaluation.pointEvaluation P (coveringMap P x) u := rfl

theorem cover_norm_le (u : SobolevSpace P 3) :
    ‖cover P u‖ ≤ sobolevEmbeddingConstant P 3 * ‖u‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (sobolevEmbeddingConstant_nonneg P 3) (norm_nonneg u))).2
  intro x
  exact EulerSobolevPointEvaluation.representative_bound P u (coveringMap P x)

def coverLinear : SobolevSpace P 3 →ₗ[ℝ] (LiftTangent →ᵇ Space) where
  toFun := cover P
  map_add' u v := by
    apply BoundedContinuousFunction.ext
    intro x
    exact (EulerSobolevPointEvaluation.pointEvaluation P (coveringMap P x)).map_add u v
  map_smul' c u := by
    apply BoundedContinuousFunction.ext
    intro x
    exact (EulerSobolevPointEvaluation.pointEvaluation P (coveringMap P x)).map_smul c u

def coverMap : SobolevSpace P 3 →L[ℝ] (LiftTangent →ᵇ Space) where
  toLinearMap := coverLinear P
  cont := AddMonoidHomClass.continuous_of_bound (coverLinear P)
    (sobolevEmbeddingConstant P 3) (cover_norm_le P)

theorem coverMap_norm_le : ‖coverMap P‖ ≤ sobolevEmbeddingConstant P 3 := by
  apply opNorm_le_bound _ (sobolevEmbeddingConstant_nonneg P 3)
  exact cover_norm_le P

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup C(K, SobolevSpace P 3) := inferInstance
private local instance : NormedSpace ℝ C(K, SobolevSpace P 3) := inferInstance
private local instance : NormedAddCommGroup C(K, LiftTangent →ᵇ Space) := inferInstance
private local instance : NormedSpace ℝ C(K, LiftTangent →ᵇ Space) := inferInstance

def coverPathMap : C(K, SobolevSpace P 3) →L[ℝ] C(K, LiftTangent →ᵇ Space) :=
  (coverMap P).compLeftContinuous ℝ K

theorem coverPathMap_norm_le :
    ‖coverPathMap (K := K) P‖ ≤ sobolevEmbeddingConstant P 3 := by
  apply opNorm_le_bound _ (sobolevEmbeddingConstant_nonneg P 3)
  intro p
  apply (ContinuousMap.norm_le _
    (mul_nonneg (sobolevEmbeddingConstant_nonneg P 3) (norm_nonneg p))).2
  intro t
  exact (cover_norm_le P (p t)).trans
    (mul_le_mul_of_nonneg_left (p.norm_coe_le_norm t) (sobolevEmbeddingConstant_nonneg P 3))

def coverPath (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) :
    C(K, LiftTangent →ᵇ Space) := coverPathMap P (sobolevPath P 3 p hp)

@[simp] theorem coverPath_apply (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (t : K) (x : LiftTangent) :
    coverPath P p hp t x = pointField P p hp t (coveringMap P x) := rfl

def coverOrbit (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (a : LiftTangent) : C(K, LiftTangent →ᵇ Space) :=
  coverPathMap P (sobolevOrbit P 3 p hp a)

theorem coverOrbit_contDiff (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) :
    ContDiff ℝ ∞ (coverOrbit P p hp) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K, SobolevSpace P 3)) (F := C(K, LiftTangent →ᵇ Space))
    (coverPathMap (K := K) P)).comp (sobolevOrbit_contDiff P 3 p hp)

theorem coverOrbit_apply (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (a : LiftTangent) (t : K) (x : LiftTangent) :
    coverOrbit P p hp a t x = coverPath P p hp t (x+a) := by
  have hc : Continuous (pointField P p hp t) :=
    EulerSobolevPointEvaluation.representative_continuous P (sobolevPath P 3 p hp t)
  have he := EulerSobolevPointEvaluation.pointEvaluation_eq P (coveringMap P x)
    (sobolevOrbit P 3 p hp a t)
    (fun y => pointField P p hp t (y + coveringMap P a))
    (hc.comp (continuous_id.add continuous_const))
    (by
      rw [sobolevOrbit_value]
      exact (translate_ae P a (p t)).trans
        ((measurePreserving_translation P (coveringMap P a)).quasiMeasurePreserving.ae
          (pointField_ae P p hp t)))
  change EulerSobolevPointEvaluation.pointEvaluation P (coveringMap P x)
    (sobolevOrbit P 3 p hp a t) = pointField P p hp t (coveringMap P (x+a))
  rw [coveringMap_add]
  exact he

@[simp] theorem coverOrbit_zero (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) :
    coverOrbit P p hp 0 = coverPath P p hp := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  simpa only [add_zero] using coverOrbit_apply P p hp 0 t x

end EulerCylinderBoundedCover
end
end EulerChunkUnit

section EulerChunkUnit

/-! Transposing a tensor with continuous bounded path values gives an
actual continuous path of bounded tensor fields. Finite coordinates prove
continuity; the norm estimate uses the original multilinear map directly
and therefore has constant one. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

namespace EulerContinuousBoundedTensor

variable {K X E V : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (X →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (X →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

private def coordinates (n : ℕ) :
    (E [×n]→L[ℝ] V) →L[ℝ] ((Fin n → Fin (Module.finrank ℝ E)) → V) :=
  ContinuousLinearMap.pi (fun w =>
    (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] V)).flipMultilinear
      (fun i => Module.finBasis ℝ E (w i)))

omit [FiniteDimensional ℝ V] in
private theorem coordinates_injective (n : ℕ) :
    Function.Injective (coordinates (E := E) (V := V) n) := by
  intro A B h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin n => Module.finBasis ℝ E)
  intro w
  exact congrFun h w

private def reassembly (n : ℕ) :
    ((Fin n → Fin (Module.finrank ℝ E)) → V) →L[ℝ] (E [×n]→L[ℝ] V) :=
  ((coordinates (E := E) (V := V) n).toLinearMap.leftInverse).toContinuousLinearMap

private theorem reassembly_coordinates (n : ℕ) (A : E [×n]→L[ℝ] V) :
    reassembly n (coordinates n A) = A :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (coordinates_injective n)) A

private def tupleBounded {ι : Type*} [Fintype ι] :
    (ι → (X →ᵇ V)) →L[ℝ] (X →ᵇ (ι → V)) := by
  classical
  exact ∑ i : ι,
    ((ContinuousLinearMap.single ℝ (fun _ : ι => V) i).compLeftContinuousBounded X).comp
      (ContinuousLinearMap.proj i)

omit [FiniteDimensional ℝ V] in
private theorem tupleBounded_apply {ι : Type*} [Fintype ι]
    (u : ι → (X →ᵇ V)) (x : X) (i : ι) :
    tupleBounded u x i = u i x := by
  classical
  simp [tupleBounded]

def tensorPath (n : ℕ) (A : E [×n]→L[ℝ] C(K, X →ᵇ V)) :
    C(K, X →ᵇ (E [×n]→L[ℝ] V)) where
  toFun t := (reassembly (E := E) (V := V) n).compLeftContinuousBounded X
    (tupleBounded (fun w => A (fun i => Module.finBasis ℝ E (w i)) t))
  continuous_toFun :=
    ((reassembly (E := E) (V := V) n).compLeftContinuousBounded X).continuous.comp
      ((tupleBounded (X := X) (V := V)).continuous.comp
        (continuous_pi (fun w => (A (fun i => Module.finBasis ℝ E (w i))).continuous)))

omit [CompactSpace K] in
theorem tensorPath_eq (n : ℕ) (A : E [×n]→L[ℝ] C(K, X →ᵇ V)) (t : K) (x : X) :
    tensorPath n A t x = (BoundedContinuousFunction.evalCLM ℝ x).compContinuousMultilinearMap
      ((ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A) := by
  change reassembly n (tupleBounded _ x) = _
  have he : tupleBounded (fun w => A (fun i => Module.finBasis ℝ E (w i)) t) x =
      coordinates n ((BoundedContinuousFunction.evalCLM ℝ x).compContinuousMultilinearMap
        ((ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A)) := by
    funext w
    rw [tupleBounded_apply]
    rfl
  rw [he, reassembly_coordinates]

omit [CompactSpace K] in
@[simp] theorem tensorPath_apply (n : ℕ) (A : E [×n]→L[ℝ] C(K, X →ᵇ V))
    (t : K) (x : X) (v : Fin n → E) : tensorPath n A t x v = A v t x := by
  rw [tensorPath_eq]
  rfl

private local instance (n : ℕ) : NormedAddCommGroup (C(K, X →ᵇ (E [×n]→L[ℝ] V))) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (C(K, X →ᵇ (E [×n]→L[ℝ] V))) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] C(K, X →ᵇ V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] C(K, X →ᵇ V)) := inferInstance

theorem tensorPath_norm_le (n : ℕ) (A : E [×n]→L[ℝ] C(K, X →ᵇ V)) :
    ‖tensorPath n A‖ ≤ ‖A‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).2
  intro x
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg A)
  intro v
  rw [tensorPath_apply]
  exact (((A v t).norm_coe_le_norm x).trans ((A v).norm_coe_le_norm t)).trans (A.le_opNorm v)

def tensorPathLinear (n : ℕ) :
    (E [×n]→L[ℝ] C(K, X →ᵇ V)) →ₗ[ℝ] C(K, X →ᵇ (E [×n]→L[ℝ] V)) where
  toFun := tensorPath n
  map_add' A B := by
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorPath_apply, add_apply, ContinuousMap.add_apply,
      BoundedContinuousFunction.add_apply]
  map_smul' c A := by
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorPath_apply, smul_apply, ContinuousMap.smul_apply,
      BoundedContinuousFunction.smul_apply, RingHom.id_apply]

def tensorPathMap (n : ℕ) :
    (E [×n]→L[ℝ] C(K, X →ᵇ V)) →L[ℝ] C(K, X →ᵇ (E [×n]→L[ℝ] V)) where
  toLinearMap := tensorPathLinear n
  cont := AddMonoidHomClass.continuous_of_bound
    (tensorPathLinear (K := K) (X := X) (E := E) (V := V) n) 1
    (fun A => by
      change ‖tensorPath n A‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using tensorPath_norm_le n A)

@[simp] theorem tensorPathMap_apply (n : ℕ) (A : E [×n]→L[ℝ] C(K, X →ᵇ V))
    (t : K) (x : X) (v : Fin n → E) : tensorPathMap n A t x v = A v t x :=
  tensorPath_apply n A t x v

theorem tensorPathMap_norm_le (n : ℕ) :
    ‖tensorPathMap (K := K) (X := X) (E := E) (V := V) n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖tensorPath n A‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using tensorPath_norm_le n A

theorem tensorPath_iteratedFDeriv (f : E → C(K, X →ᵇ V)) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (a : E) (t : K) (x : X) :
    tensorPathMap n (iteratedFDeriv ℝ n f a) t x =
      iteratedFDeriv ℝ n (fun b => f b t x) a := by
  change tensorPath n (iteratedFDeriv ℝ n f a) t x = _
  rw [tensorPath_eq]
  have ht := (ContinuousMap.evalCLM ℝ t).iteratedFDeriv_comp_left (x := a) hf.contDiffAt
    (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  rw [← ht]
  exact ((BoundedContinuousFunction.evalCLM ℝ x).iteratedFDeriv_comp_left
    ((ContinuousMap.evalCLM ℝ t).contDiff.comp hf).contDiffAt
    ENat.LEInfty.out).symm

end EulerContinuousBoundedTensor
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual smooth bounded real-cover coefficients obtained from a smooth
mixed translation orbit in cylinder L². Every spatial tensor jet is a
continuous path in the uniform norm. No integrability on the real cover is
asserted or used. -/

noncomputable section


namespace EulerCylinderSmoothTimeField

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerCylinderBoundedCover EulerContinuousBoundedTensor
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {K : Type} [TopologicalSpace K] [CompactSpace K]
  (p : C(K, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance

def coverJet (n : ℕ) : C(K, LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) :=
  tensorPathMap n (iteratedFDeriv ℝ n (coverOrbit P p hp) 0)

theorem coverJet_eq (n : ℕ) (t : K) (x : LiftTangent) :
    coverJet P p hp n t x = iteratedFDeriv ℝ n (coverPath P p hp t : LiftTangent → Space) x := by
  rw [coverJet, tensorPath_iteratedFDeriv _ (coverOrbit_contDiff P p hp)]
  have he : (fun a => coverOrbit P p hp a t x) =
      fun a => coverPath P p hp t (x+a) := funext (fun a => coverOrbit_apply P p hp a t x)
  rw [he, iteratedFDeriv_comp_add_left]
  simp only [add_zero]

theorem coverPath_smooth (t : K) :
    ContDiff ℝ ∞ (coverPath P p hp t : LiftTangent → Space) := by
  have hc := (BoundedContinuousFunction.evalCLM ℝ (0 : LiftTangent)).contDiff.comp
    ((ContinuousMap.evalCLM ℝ t).contDiff.comp (coverOrbit_contDiff P p hp))
  have he : (fun a => coverOrbit P p hp a t 0) =
      (coverPath P p hp t : LiftTangent → Space) := by
    funext a
    simpa only [zero_add] using coverOrbit_apply P p hp a t 0
  exact he ▸ hc

def ofPath : SmoothTimeField K LiftTangent Space where
  field := coverPath P p hp
  smooth := coverPath_smooth P p hp
  jet := coverJet P p hp
  jet_eq := coverJet_eq P p hp

@[simp] theorem ofPath_apply (t : K) (x : LiftTangent) :
    (ofPath P p hp).field t x = pointField P p hp t (coveringMap P x) := rfl

theorem ofPath_jet_norm_le (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ (t : K) (x : LiftTangent),
      ‖iteratedFDeriv ℝ n (fun y => pointField P p hp t (coveringMap P y)) x‖ ≤ C) :
    ‖(ofPath P p hp).jet n‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hC).2
  intro t
  apply (BoundedContinuousFunction.norm_le hC).2
  intro x
  rw [(ofPath P p hp).jet_eq]
  exact hb t x

end EulerCylinderSmoothTimeField
end
end EulerChunkUnit


