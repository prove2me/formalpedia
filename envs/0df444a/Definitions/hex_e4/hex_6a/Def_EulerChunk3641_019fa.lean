-- Prove2me | Definitions.hex_e4.hex_6a.Def_EulerChunk3641_019fa
-- name    : EulerChunk3641_019fa
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:06:13.507025+00:00
-- url     : https://prove2.me/theorems/e46a8138-092e-55da-88d3-87379d04a414
-- title:
--   EulerChunk3641_019fa
-- statement:
--   EulerChunk3641_019fa is the next chunk after EulerChunk3641_019eb in the Euler chunk development. Its sole first import is the published SERVER module Definitions.Def_EulerChunk3641_019eb (PUBLISHED run523 2nd poll, job 7ae1e0f7-b99d-4217-8ad5-2997629f122b, theorem_id a1924f8c-92bd-5c70-bf9e-5c289c2407d4, server sha 876df7de == posted; server name EulerChunk3641_019eb == staged L1 exactly, no repoint). Header COMPLETE sole-L1 per staging metadata (sole-L1 rebuild first-try, no header rounds needed). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/axiom and word notation absent); gate523 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019fa (5.9s) WALL 7.16s <=120s peakRSS 4363512KiB pinned v4.33.1 shared-cache euler-chunk sandbox (wave2/euler-chunk/sandbox; sandbox byte-identical asserted; sandbox-clear 0s cwd-scoped /proc exe-filtered), FULL64 recomputed fresh == metadata handoffs/euler/019fa-successor/metadata.json (243b6451).

import Definitions.hex_a1.hex_92.Def_EulerChunk3641_019eb

section EulerChunkUnit

/-! Restriction of a genuine smooth time field preserves the spatial
jets and the actual one-sided time derivative on a shorter interval. -/

noncomputable section

namespace SmoothTimeField

open Set EulerTimeIntervalRestriction
open scoped ContDiff BoundedContinuousFunction

variable {K J E V : Type} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace J] [CompactSpace J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

def compTime (A : SmoothTimeField K E V) (f : C(J,K)) : SmoothTimeField J E V where
  field := A.field.comp f
  smooth t := A.smooth (f t)
  jet n := (A.jet n).comp f
  jet_eq n t x := A.jet_eq n (f t) x

@[simp] theorem compTime_apply (A : SmoothTimeField K E V) (f : C(J,K)) (t : J) (x : E) :
    (A.compTime f).field t x=A.field (f t) x := rfl

theorem compTime_jet_norm (A : SmoothTimeField K E V) (f : C(J,K)) (n : ℕ) :
    ‖(A.compTime f).jet n‖ ≤ ‖A.jet n‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  exact (A.jet n).norm_coe_le_norm (f t)

variable {T S : ℝ} {hT : 0 ≤ T} (hS : 0 ≤ S) (hST : S ≤ T)
  {A B : SmoothTimeField (Icc (0 : ℝ) T) E V}

theorem TimeDerivative.restrictInitial (h : TimeDerivative T hT A B) :
    TimeDerivative S hS (A.compTime (initialInclusion T S hST))
      (B.compTime (initialInclusion T S hST)) := by
  intro t x
  have he (s : ℝ) (hs : s ∈ Icc (0 : ℝ) S) :
      (A.compTime (initialInclusion T S hST)).realField S hS s x=A.realField T hT s x := by
    exact congrArg (fun f : E →ᵇ V => f x) (initial_extend T S hT hS hST A.field s hs)
  exact ((h (initialInclusion T S hST t) x).mono (Icc_subset_Icc le_rfl hST)).congr_of_mem he t.property

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Restricting the actual parent to a nested horizon preserves its
flow identities, physical-label budget and the source low-order guards. -/

noncomputable section

namespace EulerParentPacketFrames

open Set ContinuousLinearMap EulerTimeIntervalRestriction EulerSmoothLimit
  EulerMeanBoundary EulerMeanHarmonic

namespace Parent

variable (G : Parent) (S : ℝ) (hS : 0 < S) (hST : S ≤ G.T)

def restrictTime : Parent where
  T := S
  T_pos := hS
  ell := G.ell
  ell_pos := G.ell_pos
  ell_le_one := G.ell_le_one
  displacement := G.displacement.compTime (initialInclusion G.T S hST)
  velocity := G.velocity.compTime (initialInclusion G.T S hST)
  acceleration := G.acceleration.compTime (initialInclusion G.T S hST)
  displacement_time := SmoothTimeField.TimeDerivative.restrictInitial hS.le hST G.displacement_time
  velocity_time := SmoothTimeField.TimeDerivative.restrictInitial hS.le hST G.velocity_time
  initial := G.initial
  determinant t x := G.determinant (initialInclusion G.T S hST t) x

theorem restrictTime_frame (t : Icc (0 : ℝ) S) (x : Space) :
    (G.restrictTime S hS hST).frame.field t x=G.frame.field (initialInclusion G.T S hST t) x := by
  erw [frame_apply]

theorem restrictTime_first (t : Icc (0 : ℝ) S) (x : Space) :
    (G.restrictTime S hS hST).first.field t x=G.first.field (initialInclusion G.T S hST t) x := by
  erw [first_apply]

theorem restrictTime_second (t : Icc (0 : ℝ) S) (x : Space) :
    (G.restrictTime S hS hST).second.field t x=G.second.field (initialInclusion G.T S hST t) x := by
  erw [second_apply]

theorem restrictTime_inverse (t : Icc (0 : ℝ) S) (x : Space) :
    (G.restrictTime S hS hST).inverse.field t x=G.inverse.field (initialInclusion G.T S hST t) x := by
  erw [inverse_apply]

theorem restrictTime_strain (t : Icc (0 : ℝ) S) (x : Space) :
    (G.restrictTime S hS hST).strain.field t x=G.strain.field (initialInclusion G.T S hST t) x := by
  erw [strain_apply]

theorem restrictTime_curvature (t : Icc (0 : ℝ) S) (x : Space) :
    (G.restrictTime S hS hST).curvature.field t x=G.curvature.field (initialInclusion G.T S hST t) x := by
  erw [curvature_apply]

theorem restrictTime_initialStrain (x : Space) :
    (G.restrictTime S hS hST).initialStrain.field x=G.initialStrain.field x := by
  erw [initialStrain_apply,initialStrain_apply,G.restrictTime_first]

end Parent

namespace LabelData

variable {G : Parent} (L : LabelData G) (S : ℝ) (hS : 0 < S) (hST : S ≤ G.T)

def restrictTime : LabelData (G.restrictTime S hS hST) where
  K := L.K
  K_one := L.K_one
  displacement t := L.displacement (initialInclusion G.T S hST t)
  velocity t := L.velocity (initialInclusion G.T S hST t)
  acceleration t := L.acceleration (initialInclusion G.T S hST t)
  displacement_match t x := L.displacement_match (initialInclusion G.T S hST t) x
  velocity_match t x := L.velocity_match (initialInclusion G.T S hST t) x
  acceleration_match t x := L.acceleration_match (initialInclusion G.T S hST t) x
  displacement_bound t := L.displacement_bound (initialInclusion G.T S hST t)
  velocity_bound t := L.velocity_bound (initialInclusion G.T S hST t)
  acceleration_bound t := L.acceleration_bound (initialInclusion G.T S hST t)

end LabelData

namespace LowBounds

variable {G : Parent} (H : LowBounds G) (S : ℝ) (hS : 0 < S) (hST : S ≤ G.T)

def restrictTime : LowBounds (G.restrictTime S hS hST) where
  Be := H.Be
  Bc := H.Bc
  L := H.L
  r := H.r
  K := H.K
  Be_nonneg := H.Be_nonneg
  Bc_nonneg := H.Bc_nonneg
  L_lower := H.L_lower
  r_nonneg := H.r_nonneg
  r_le_quarter := H.r_le_quarter
  K_nonneg := H.K_nonneg
  exterior_lower x hx v := by
    rw [G.restrictTime_initialStrain]
    exact H.exterior_lower x hx v
  core_lower x hx v := by
    rw [G.restrictTime_initialStrain]
    exact H.core_lower x hx v
  curvature_upper t x v := by
    erw [G.restrictTime_curvature]
    exact H.curvature_upper (initialInclusion G.T S hST t) x v
  small := by
    apply le_trans ?_ H.small
    change H.K*(S^2/2)+H.Be*S+boundaryLocalizationC2*H.Bc*H.r^3*S ≤ _
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hS.le hST 2) (by norm_num : (0 : ℝ) ≤ 2)) H.K_nonneg
    have h2 := mul_le_mul_of_nonneg_left hST H.Be_nonneg
    have h3 := mul_le_mul_of_nonneg_left hST
      (mul_nonneg (mul_nonneg boundaryLocalizationC2_nonneg H.Bc_nonneg) (pow_nonneg H.r_nonneg 3))
    exact add_le_add (add_le_add h1 h2) h3

end LowBounds
end EulerParentPacketFrames
end
end EulerChunkUnit

section EulerChunkUnit

/-! The inverse carried by the physical particle map. Preservation of
volume follows from the actual determinant, and both time restriction
and the packet child propagate the two inverse laws. -/

noncomputable section

namespace EulerParentPacketFrames

open Set MeasureTheory EulerSmoothLimit EulerTimeIntervalRestriction
  EulerGraphInvariantFlow EulerPacketVolumeDivergence
open scoped ContDiff

structure ParticleInverse (A : Parent) where
  field : Icc (0 : ℝ) A.T → Space → Space
  left_inverse : ∀ t x, field t (A.position t x)=x
  right_inverse : ∀ t x, A.position t (field t x)=x
  continuous : Continuous (Function.uncurry field)

namespace Parent

variable (A : Parent)

theorem position_contDiff (t : Icc (0 : ℝ) A.T) : ContDiff ℝ ∞ (A.position t) :=
  contDiff_id.add (A.displacement.smooth t)

theorem packetPosition_contDiff (t : Icc (0 : ℝ) A.T) :
    ContDiff ℝ ∞ (fun x => A.packetPosition (t,x)) := by
  have he : (fun x => A.packetPosition (t,x)) =
      (fun x => A.ell⁻¹ • A.position t (A.ell • x)) :=
    funext (A.packetPosition_apply t)
  rw [he]
  exact ((A.position_contDiff t).comp (contDiff_id.const_smul A.ell)).const_smul A.ell⁻¹

end Parent

namespace ParticleInverse

variable {A : Parent} (I : ParticleInverse A)

include I in
theorem position_bijective (t : Icc (0 : ℝ) A.T) : Function.Bijective (A.position t) :=
  ⟨Function.LeftInverse.injective (I.left_inverse t),
    Function.RightInverse.surjective (I.right_inverse t)⟩

theorem field_initial (x : Space) : I.field A.zeroTime x=x := by
  have h := I.left_inverse A.zeroTime x
  simpa only [Parent.position, Parent.zeroTime, A.initial, add_zero] using h

include I in
theorem position_measurePreserving (t : Icc (0 : ℝ) A.T) :
    MeasurePreserving (A.position t) volume volume :=
  EulerDeformationVolume.measurePreserving_of_det_one volume (A.position t)
    (fun x => ContinuousLinearMap.id ℝ Space+fderiv ℝ (A.displacement.field t : Space → Space) x)
    (A.position_hasFDerivAt t) (I.position_bijective t) (A.displacement_det_one t)

theorem field_measurePreserving (t : Icc (0 : ℝ) A.T) :
    MeasurePreserving (I.field t) volume volume :=
  EulerFlowL2Transport.inverse_measurePreserving (A.position t) (I.field t)
    (fun x => ContinuousLinearMap.id ℝ Space+fderiv ℝ (A.displacement.field t : Space → Space) x)
    (A.position_hasFDerivAt t) (I.left_inverse t) (I.right_inverse t)
    (Continuous.uncurry_left t I.continuous) (A.displacement_det_one t)

def normalized (t : Icc (0 : ℝ) A.T) (x : Space) : Space :=
  A.packetInverse I.field (t,x)

theorem normalized_left (t : Icc (0 : ℝ) A.T) (x : Space) :
    I.normalized t (A.packetPosition (t,x))=x :=
  A.packetInverse_left I.field I.left_inverse (t,x)

theorem normalized_right (t : Icc (0 : ℝ) A.T) (x : Space) :
    A.packetPosition (t,I.normalized t x)=x :=
  A.packetInverse_right I.field I.right_inverse (t,x)

theorem normalized_continuous : Continuous (Function.uncurry I.normalized) :=
  (A.packetInverse_joint_continuous I.field I.continuous).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

def restrictTime (S : ℝ) (hS : 0 < S) (hST : S ≤ A.T) :
    ParticleInverse (A.restrictTime S hS hST) where
  field t := I.field (initialInclusion A.T S hST t)
  left_inverse t x := I.left_inverse (initialInclusion A.T S hST t) x
  right_inverse t x := I.right_inverse (initialInclusion A.T S hST t) x
  continuous := I.continuous.comp
    (((initialInclusion A.T S hST).continuous.comp continuous_fst).prodMk continuous_snd)

def child {P : ℝ} [Fact (0 < P)] (G : EulerPhysicalGraphFlowBounds.Data P A.T)
    (k : ℝ) (m : Space) (hgraph : ∀ t z, graphConstraint k m (G.A.field t z)=0)
    (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1) :
    ParticleInverse (A.child G k m hgraph nextEll hnext hnext1) where
  field := A.childInverse G k m I.field
  left_inverse := A.childInverse_left G k m hgraph nextEll hnext hnext1 I.field I.left_inverse
  right_inverse := A.childInverse_right G k m hgraph nextEll hnext hnext1 I.field I.right_inverse
  continuous := A.childInverse_joint_continuous G k m I.field I.continuous

end ParticleInverse
end EulerParentPacketFrames
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine ordinary flow of a smooth divergence-free velocity gives
the first parent particle data. Its horizon can be shortened by an explicit
positive amount before applying the uniform flow-jet estimate. -/

noncomputable section

namespace EulerBaseEulerParent

open Set MeasureTheory EulerSmoothLimit EulerSmoothBanachFlow
  EulerParentPacketFrames EulerVolterraConvolution EulerTimeIntervalRestriction
open scoped ContDiff BoundedContinuousFunction

private local instance (n : ℕ) : NormedAddCommGroup (Space [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (Space [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (Space →ᵇ (Space [×n]→L[ℝ] Space)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (Space →ᵇ (Space [×n]→L[ℝ] Space)) := inferInstance

structure Input where
  T : ℝ
  T_pos : 0 < T
  field : SmoothTimeField (Icc (0 : ℝ) T) Space Space
  derivative : SmoothTimeField (Icc (0 : ℝ) T) Space Space
  time_derivative : SmoothTimeField.TimeDerivative T T_pos.le field derivative
  divergence : ∀ t x, EulerSmoothLimit.divergence (field.field t) x=0
  B : ℝ
  R : ℝ
  B_nonneg : 0 ≤ B
  R_pos : 0 < R
  small : B*R*T ≤ 1/8
  bound : ∀ n, ‖field.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2

namespace Input

variable (I : Input)

def displacement : SmoothTimeField (Icc (0 : ℝ) I.T) Space Space :=
  displacementCoefficient I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos I.small I.bound

def velocity : SmoothTimeField (Icc (0 : ℝ) I.T) Space Space :=
  I.field.compDisplacement I.displacement

def acceleration : SmoothTimeField (Icc (0 : ℝ) I.T) Space Space :=
  accelerationCoefficient I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos I.small I.bound I.derivative

@[simp] theorem displacement_apply (t : Icc (0 : ℝ) I.T) (x : Space) :
    I.displacement.field t x=(flowData I.T I.T_pos.le I.field).forward t x-x := rfl

@[simp] theorem velocity_apply (t : Icc (0 : ℝ) I.T) (x : Space) :
    I.velocity.field t x=velocityFamily I.T I.T_pos.le I.field x t := by
  change I.field.field t (x+I.displacement.field t x)=_
  rw [I.displacement_apply]
  have he : x+((flowData I.T I.T_pos.le I.field).forward t x-x)=
      (flowData I.T I.T_pos.le I.field).forward t x := by abel
  rw [he]
  rfl

@[simp] theorem acceleration_apply (t : Icc (0 : ℝ) I.T) (x : Space) :
    I.acceleration.field t x=accelerationFamily I.T I.T_pos.le I.field I.derivative x t :=
  accelerationCoefficient_apply I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos
    I.small I.bound I.derivative t x

theorem displacement_time : SmoothTimeField.TimeDerivative I.T I.T_pos.le
    I.displacement I.velocity := by
  intro t x
  have he : (fun s => I.displacement.realField I.T I.T_pos.le s x)=
      extendPath I.T I.T_pos.le (displacementFamily I.T I.T_pos.le I.field x) := rfl
  rw [he,I.velocity_apply]
  exact displacementFamily_time_derivative I.T I.T_pos.le I.field x t

theorem velocity_time : SmoothTimeField.TimeDerivative I.T I.T_pos.le
    I.velocity I.acceleration := by
  intro t x
  have he : (fun s => I.velocity.realField I.T I.T_pos.le s x)=
      extendPath I.T I.T_pos.le (velocityFamily I.T I.T_pos.le I.field x) := by
    funext s
    exact I.velocity_apply (projIcc 0 I.T I.T_pos.le s) x
  rw [he,I.acceleration_apply]
  exact velocityFamily_time_derivative I.T I.T_pos.le I.field I.derivative I.time_derivative x t

theorem displacement_initial (x : Space) : I.displacement.field ⟨0,le_rfl,I.T_pos.le⟩ x=0 := by
  rw [I.displacement_apply,(flowData I.T I.T_pos.le I.field).forward_zero,sub_self]

theorem displacement_det (t : Icc (0 : ℝ) I.T) (x : Space) :
    (ContinuousLinearMap.id ℝ Space+fderiv ℝ (I.displacement.field t : Space → Space) x).det=1 := by
  rw [← I.displacement.derivativeField_eq t x]
  change ((deformationCoefficient I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos
    I.small I.bound).field t x).det=1
  rw [deformationCoefficient_apply]
  exact forward_det_one I.T I.T_pos.le I.field I.divergence t x

def parent (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1) : Parent where
  T := I.T
  T_pos := I.T_pos
  ell := ell
  ell_pos := hell
  ell_le_one := hell1
  displacement := I.displacement
  velocity := I.velocity
  acceleration := I.acceleration
  displacement_time := I.displacement_time
  velocity_time := I.velocity_time
  initial := I.displacement_initial
  determinant t x := by
    rw [EulerPacketVolumeDivergence.operatorMatrix_det]
    exact I.displacement_det t (ell • x)

theorem parent_position (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) I.T) (x : Space) :
    (I.parent ell hell hell1).position t x=(flowData I.T I.T_pos.le I.field).forward t x := by
  change x+I.displacement.field t x=_
  rw [I.displacement_apply]
  abel

def particleInverse (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1) :
    ParticleInverse (I.parent ell hell hell1) where
  field t x := (flowData I.T I.T_pos.le I.field).backward t x
  left_inverse t x := by
    erw [I.parent_position ell hell hell1]
    exact (flowData I.T I.T_pos.le I.field).backward_forward t x
  right_inverse t x := by
    erw [I.parent_position ell hell hell1]
    exact (flowData I.T I.T_pos.le I.field).forward_backward t x
  continuous := by
    have hc : Continuous (fun q : Icc (0 : ℝ) I.T × Space => ((q.1 : ℝ),q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (flowData I.T I.T_pos.le I.field).backward_joint_continuous.comp hc

theorem parent_velocity (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) I.T) (x : Space) :
    (I.parent ell hell hell1).velocity.field t x=
      I.field.field t ((I.parent ell hell hell1).position t x) := by
  rw [I.parent_position]
  exact I.velocity_apply t x

end Input

def horizon (T B R : ℝ) : ℝ := min T (1/(8*(1+B*R)))

theorem horizon_pos (T B R : ℝ) (hT : 0 < T) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    0 < horizon T B R := by
  unfold horizon
  apply lt_min hT
  positivity

theorem horizon_le (T B R : ℝ) : horizon T B R ≤ T := min_le_left _ _

theorem horizon_small (T B R : ℝ) (hT : 0 < T) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    B*R*horizon T B R ≤ 1/8 := by
  have hp := horizon_pos T B R hT hB hR
  have hd : 0 < 8*(1+B*R) := by positivity
  have he := (le_div_iff₀ hd).1 (min_le_right T (1/(8*(1+B*R))))
  change horizon T B R*(8*(1+B*R)) ≤ 1 at he
  nlinarith

def ofInterval (T : ℝ) (hT : 0 < T)
    (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) Space Space)
    (htime : SmoothTimeField.TimeDerivative T hT.le A A₁)
    (hdiv : ∀ t x, EulerSmoothLimit.divergence (A.field t) x=0)
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2) : Input where
  T := horizon T B R
  T_pos := horizon_pos T B R hT hB hR.le
  field := A.compTime (initialInclusion T (horizon T B R) (horizon_le T B R))
  derivative := A₁.compTime (initialInclusion T (horizon T B R) (horizon_le T B R))
  time_derivative := htime.restrictInitial (horizon_pos T B R hT hB hR.le).le (horizon_le T B R)
  divergence t x := hdiv (initialInclusion T (horizon T B R) (horizon_le T B R) t) x
  B := B
  R := R
  B_nonneg := hB
  R_pos := hR
  small := horizon_small T B R hT hB hR.le
  bound n := (A.compTime_jet_norm _ n).trans (hb n)

end EulerBaseEulerParent
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual ordinary L² displacement, material velocity and acceleration
for the base flow. The displacement estimate integrates the real spatial
jets of the flow, and the other two estimates use volume preservation. -/

noncomputable section

namespace EulerBaseEulerParent

open Set MeasureTheory Filter EulerSmoothLimit EulerSmoothBanachFlow
  EulerSmoothFlowGevrey EulerLpTranslation EulerGevrey EulerVolterraConvolution
open scoped ContDiff BoundedContinuousFunction Interval

private local instance (n : ℕ) : NormedAddCommGroup (Space [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (Space [×n]→L[ℝ] Space) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (Space →ᵇ (Space [×n]→L[ℝ] Space)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (Space →ᵇ (Space [×n]→L[ℝ] Space)) := inferInstance

structure L2Data (I : Input) where
  velocity : Icc (0 : ℝ) I.T → SmoothL2Field Space
  derivative : Icc (0 : ℝ) I.T → SmoothL2Field Space
  velocity_match : ∀ t x, (velocity t).field x=I.field.field t x
  derivative_match : ∀ t x, (derivative t).field x=I.derivative.field t x
  C : ℝ
  S : ℝ
  C₁ : ℝ
  S₁ : ℝ
  C_nonneg : 0 ≤ C
  S_nonneg : 0 ≤ S
  C₁_nonneg : 0 ≤ C₁
  S₁_nonneg : 0 ≤ S₁
  velocity_bound : ∀ t, (velocity t).HasJetBound C S
  derivative_bound : ∀ t, (derivative t).HasJetBound C₁ S₁

namespace L2Data

variable {I : Input} (L : L2Data I)

def velocityRadius : ℝ := flowRadius I.B I.R I.T L.S

theorem velocityRadius_nonneg : 0 ≤ L.velocityRadius := by
  have hb := I.B_nonneg
  have hr := I.R_pos
  have ht := I.T_pos
  have hs := L.S_nonneg
  dsimp [velocityRadius,flowRadius]
  positivity

def velocityField (t : Icc (0 : ℝ) I.T) : SmoothL2Field Space :=
  SmoothL2Field.composeField ((flowData I.T I.T_pos.le I.field).forward t)
    (forward_contDiff I.T I.T_pos.le I.field t)
    (forward_measurePreserving I.T I.T_pos.le I.field I.divergence volume t)
    (1+I.B*I.T) (4*I.R+1)
    (add_nonneg zero_le_one (mul_nonneg I.B_nonneg I.T_pos.le))
    (add_nonneg (mul_nonneg (by norm_num) I.R_pos.le) zero_le_one)
    (fun n hn => forward_positive_bound I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos
      I.small I.bound n hn t)
    (L.velocity t) L.C L.S L.C_nonneg L.S_nonneg (L.velocity_bound t)

theorem velocityField_bound (t : Icc (0 : ℝ) I.T) :
    (L.velocityField t).HasJetBound L.C L.velocityRadius := by
  unfold velocityField velocityRadius
  apply SmoothL2Field.composeField_bound

theorem velocityField_apply (t : Icc (0 : ℝ) I.T) (x : Space) :
    (L.velocityField t).field x=I.velocity.field t x := by
  change (L.velocity t).field ((flowData I.T I.T_pos.le I.field).forward t x)=_
  rw [L.velocity_match,I.velocity_apply]
  rfl

theorem velocityField_jet (n : ℕ) (t : Icc (0 : ℝ) I.T) :
    iteratedFDeriv ℝ n (L.velocityField t).field =
      fun x => I.velocity.jet n t x := by
  rw [show (L.velocityField t).field = (I.velocity.field t : Space → Space) from
    funext (L.velocityField_apply t)]
  exact funext (fun x => (I.velocity.jet_eq n t x).symm)

theorem displacement_jet_integral (n : ℕ) (t : Icc (0 : ℝ) I.T) (x : Space) :
    I.displacement.jet n t x =
      ∫ s in (0 : ℝ)..(t : ℝ), extendPath I.T I.T_pos.le (I.velocity.jet n) s x := by
  let f : C(Icc (0 : ℝ) I.T,Space [×n]→L[ℝ] Space) :=
    ⟨fun s => I.velocity.jet n s x,
      (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp (I.velocity.jet n).continuous⟩
  have h := EulerContinuousTimeIntegral.eq_initial_add_integral I.T I.T_pos.le f
    (fun s => extendPath I.T I.T_pos.le (I.displacement.jet n) s x)
    (fun s => SmoothTimeField.TimeDerivative.jet_pointwise I.T I.T_pos.le
      I.displacement I.velocity I.displacement_time n x s) t
  have hz : I.displacement.jet n ⟨0,le_rfl,I.T_pos.le⟩ x=0 := by
    rw [I.displacement.jet_eq]
    have he : (I.displacement.field ⟨0,le_rfl,I.T_pos.le⟩ : Space → Space)=0 :=
      funext I.displacement_initial
    rw [he,iteratedFDeriv_zero]
    rfl
  simp only [extendPath,projIcc_of_mem I.T_pos.le t.property,
    projIcc_of_mem I.T_pos.le (show (0 : ℝ) ∈ Icc 0 I.T from ⟨le_rfl,I.T_pos.le⟩),hz,
    zero_add,EulerContinuousTimeIntegral.integral_apply,EulerContinuousTimeIntegral.realIntegral] at h
  exact h

theorem displacement_memLp_and_bound (n : ℕ) (t : Icc (0 : ℝ) I.T) :
    MemLp (iteratedFDeriv ℝ n (I.displacement.field t : Space → Space)) 2 volume ∧
      (eLpNorm (iteratedFDeriv ℝ n (I.displacement.field t : Space → Space)) 2 volume).toReal ≤
        I.T*L.C*L.velocityRadius^n*(n.factorial : ℝ)^2 := by
  let f : ℝ × Space → Space [×n]→L[ℝ] Space :=
    fun p => extendPath I.T I.T_pos.le (I.velocity.jet n) p.1 p.2
  have hc : Continuous f := by
    have ht := extendPath_continuous I.T I.T_pos.le (I.velocity.jet n)
    dsimp [f]
    fun_prop
  have hb : ∀ s : ℝ, MemLp (fun x => f (s,x)) 2 volume ∧
      (eLpNorm (fun x => f (s,x)) 2 volume).toReal ≤
        L.C*L.velocityRadius^n*(n.factorial : ℝ)^2 := by
    intro s
    have he : (fun x => f (s,x)) =
        iteratedFDeriv ℝ n (L.velocityField (projIcc 0 I.T I.T_pos.le s)).field :=
      (L.velocityField_jet n (projIcc 0 I.T I.T_pos.le s)).symm
    rw [he]
    exact ⟨(L.velocityField _).integrable n,by
      rw [← SmoothL2Field.norm_jetLp]
      exact L.velocityField_bound _ n⟩
  have hp := EulerLpParameterIntegral.intervalIntegral_memLp_and_bound (t : ℝ) t.property.1
    volume f hc.aestronglyMeasurable (L.C*L.velocityRadius^n*(n.factorial : ℝ)^2)
    (mul_nonneg (mul_nonneg L.C_nonneg (pow_nonneg L.velocityRadius_nonneg n)) (sq_nonneg _))
    (Eventually.of_forall hb)
  have he : (fun x => ∫ s in (0 : ℝ)..(t : ℝ), f (s,x)) =
      iteratedFDeriv ℝ n (I.displacement.field t : Space → Space) := by
    funext x
    exact (displacement_jet_integral (I := I) n t x).symm.trans (I.displacement.jet_eq n t x)
  rw [he] at hp
  refine ⟨hp.1,hp.2.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_right t.property.2
    (mul_nonneg (mul_nonneg L.C_nonneg (pow_nonneg L.velocityRadius_nonneg n))
      (sq_nonneg (n.factorial : ℝ)))
  exact ht.trans_eq (by ring)

def displacementField (t : Icc (0 : ℝ) I.T) : SmoothL2Field Space where
  field := I.displacement.field t
  smooth := I.displacement.smooth t
  integrable n := (L.displacement_memLp_and_bound n t).1

theorem displacementField_bound (t : Icc (0 : ℝ) I.T) :
    (L.displacementField t).HasJetBound (I.T*L.C) L.velocityRadius := by
  intro n
  rw [SmoothL2Field.norm_jetLp]
  exact (L.displacement_memLp_and_bound n t).2

def accelerationSourceRadius : ℝ := 4*I.R+L.S+L.S₁

theorem accelerationSourceRadius_nonneg : 0 ≤ L.accelerationSourceRadius := by
  have hr := I.R_pos
  have hs := L.S_nonneg
  have hs₁ := L.S₁_nonneg
  dsimp [accelerationSourceRadius]
  positivity

theorem field_derivative_bound (t : Icc (0 : ℝ) I.T) :
    HasSupBound (fderiv ℝ (I.field.field t : Space → Space)) (I.B*I.R) L.accelerationSourceRadius := by
  have h : HasSupBound (I.field.field t : Space → Space) I.B I.R :=
    fun n x => field_jet_bound I.T I.field I.B I.R I.bound n t x
  exact (h.derivative I.B_nonneg I.R_pos.le).mono (mul_nonneg I.B_nonneg I.R_pos.le)
    (mul_nonneg (by norm_num) I.R_pos.le) le_rfl
    (by dsimp [accelerationSourceRadius]; linarith [L.S_nonneg,L.S₁_nonneg])

def accelerationProduct (t : Icc (0 : ℝ) I.T) : SmoothL2Field Space :=
  SmoothL2Field.productField (fderiv ℝ (I.field.field t : Space → Space))
    ((I.field.smooth t).fderiv_right (m := ∞) (by simp)) (L.velocity t)
    (I.B*I.R) L.C L.accelerationSourceRadius (mul_nonneg I.B_nonneg I.R_pos.le) L.C_nonneg
    L.accelerationSourceRadius_nonneg (L.field_derivative_bound t)
    ((L.velocity_bound t).mono L.C_nonneg L.S_nonneg le_rfl
      (by dsimp [accelerationSourceRadius]; linarith [I.R_pos,L.S₁_nonneg]))

def accelerationSource (t : Icc (0 : ℝ) I.T) : SmoothL2Field Space :=
  SmoothL2Field.addField (L.derivative t) (L.accelerationProduct t)

def accelerationAmplitude : ℝ := L.C₁+3*(I.B*I.R)*L.C

theorem accelerationAmplitude_nonneg : 0 ≤ L.accelerationAmplitude := by
  have hb := I.B_nonneg
  have hr := I.R_pos
  have hc := L.C_nonneg
  have hc₁ := L.C₁_nonneg
  dsimp [accelerationAmplitude]
  positivity

theorem accelerationSource_bound (t : Icc (0 : ℝ) I.T) :
    (L.accelerationSource t).HasJetBound L.accelerationAmplitude L.accelerationSourceRadius := by
  apply SmoothL2Field.HasJetBound.add
  · exact (L.derivative_bound t).mono L.C₁_nonneg L.S₁_nonneg le_rfl
      (by dsimp [accelerationSourceRadius]; linarith [I.R_pos,L.S_nonneg])
  · exact SmoothL2Field.productField_bound _ _ _ _ _ _ _ _ _ _ _

def accelerationRadius : ℝ := flowRadius I.B I.R I.T L.accelerationSourceRadius

theorem accelerationRadius_nonneg : 0 ≤ L.accelerationRadius := by
  have hb := I.B_nonneg
  have hr := I.R_pos
  have ht := I.T_pos
  have hs := L.accelerationSourceRadius_nonneg
  dsimp [accelerationRadius,flowRadius]
  positivity

def accelerationField (t : Icc (0 : ℝ) I.T) : SmoothL2Field Space :=
  SmoothL2Field.composeField ((flowData I.T I.T_pos.le I.field).forward t)
    (forward_contDiff I.T I.T_pos.le I.field t)
    (forward_measurePreserving I.T I.T_pos.le I.field I.divergence volume t)
    (1+I.B*I.T) (4*I.R+1)
    (add_nonneg zero_le_one (mul_nonneg I.B_nonneg I.T_pos.le))
    (add_nonneg (mul_nonneg (by norm_num) I.R_pos.le) zero_le_one)
    (fun n hn => forward_positive_bound I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos
      I.small I.bound n hn t)
    (L.accelerationSource t) L.accelerationAmplitude L.accelerationSourceRadius
    L.accelerationAmplitude_nonneg L.accelerationSourceRadius_nonneg (L.accelerationSource_bound t)

theorem accelerationField_bound (t : Icc (0 : ℝ) I.T) :
    (L.accelerationField t).HasJetBound L.accelerationAmplitude L.accelerationRadius := by
  unfold accelerationField accelerationRadius
  apply SmoothL2Field.composeField_bound

theorem accelerationField_apply (t : Icc (0 : ℝ) I.T) (x : Space) :
    (L.accelerationField t).field x=I.acceleration.field t x := by
  change (L.derivative t).field ((flowData I.T I.T_pos.le I.field).forward t x) +
    fderiv ℝ (I.field.field t : Space → Space) ((flowData I.T I.T_pos.le I.field).forward t x)
      ((L.velocity t).field ((flowData I.T I.T_pos.le I.field).forward t x)) = _
  rw [L.derivative_match,L.velocity_match,I.acceleration_apply,accelerationFamily_apply]

end L2Data
end EulerBaseEulerParent
end
end EulerChunkUnit

section EulerChunkUnit

/-! Compact support turns actual uniform tensor bounds into the ordinary
L² tensor bounds used in the label Sobolev estimates. -/

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open Set MeasureTheory EulerSmoothLimit EulerGevrey

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasJetBound_of_support_sup (A : SmoothL2Field V) (K : Set Space)
    (hK : volume K ≠ ⊤) (hs : tsupport A.field ⊆ K)
    (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) (hb : HasSupBound A.field C R) :
    A.HasJetBound (C*(volume K).toReal^(1/2 : ℝ)) R := by
  intro n
  have hzero : ∀ x ∉ K, iteratedFDeriv ℝ n A.field x=0 := by
    intro x hx
    by_contra hn
    exact hx (hs (support_iteratedFDeriv_subset n hn))
  have h := EulerMeanBoundary.lpNorm_le_bound_volume (iteratedFDeriv ℝ n A.field)
    (A.integrable n).aestronglyMeasurable K hK (C*R^n*(n.factorial : ℝ)^2)
    (by positivity) (hb n) hzero 2
  rw [norm_jetLp,toReal_eLpNorm (A.integrable n).aestronglyMeasurable]
  convert h using 1
  norm_num
  ring

end EulerLpTranslation.SmoothL2Field
end
end EulerChunkUnit


