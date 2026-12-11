-- Prove2me | Definitions.hex_a1.hex_92.Def_EulerChunk3641_019eb
-- name    : EulerChunk3641_019eb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:01:20.107966+00:00
-- url     : https://prove2.me/theorems/a1924f8c-92bd-5c70-bf9e-5c289c2407d4
-- title:
--   EulerChunk3641_019eb
-- statement:
--   EulerChunk3641_019eb is the next chunk after EulerChunk3641_019ea in the Euler chunk development. Its sole first import is Definitions.Def_EulerChunk3641_019ea, now published on the server (PUBLISHED run521 2nd poll, job 3a67aa78-d8c5-4a8c-8777-810415077946, theorem_id 51cc3fec-fe2b-5981-898a-477ec2b5b614, server sha d2d24b03 == posted; server name EulerChunk3641_019ea == staged L1 exactly, no repoint). The header is COMPLETE with sole L1 to 019ea per staging metadata; sole-L1 rebuild EXIT0 this run first try, no header-hominglevel escalation needed/burned. Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments; gate521 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019eb (5.0s) WALL 6.26s <=120s peakRSS 4371160KiB pinned v4.33.1 shared-cache euler-chunk sandbox (wave2/euler-chunk/sandbox; sandbox byte-identical asserted; sandbox-clear 0s cwd-scoped /proc exe-filtered), FULL64 recomputed fresh == metadata handoffs/euler/019eb-successor/metadata.json (876df7de).

import Definitions.hex_51.hex_cc.Def_EulerChunk3641_019ea

section EulerChunkUnit

/-! Joint differentiation through uniformly bounded evaluation operators.
Strong continuity on the derivative vector suffices; operator-norm continuity
or differentiability of the whole family of evaluation maps is unnecessary. -/

noncomputable section

namespace EulerBoundedEvaluation

open Filter Asymptotics ContinuousLinearMap
open scoped Topology

variable {X H V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasFDerivAt (E : X → H →L[ℝ] V) (C : ℝ) (hE : ∀ x, ‖E x‖ ≤ C)
    (u : ℝ → H) (u' : H) (t : ℝ) (x : X)
    (hu : HasDerivAt u u' t) (D : X →L[ℝ] V)
    (hx : HasFDerivAt (fun y => E y (u t)) D x)
    (hc : ContinuousAt (fun y => E y u') x) :
    HasFDerivAt (fun q : ℝ × X => E q.2 (u q.1))
      (((toSpanSingleton ℝ (E x u')).comp (fst ℝ ℝ X)) + D.comp (snd ℝ ℝ X)) (t,x) := by
  let l : Filter (ℝ × X) := 𝓝 (t,x)
  have htend : Tendsto (Prod.fst : ℝ × X → ℝ) l (𝓝 t) := continuous_fst.tendsto (t,x)
  have hxend : Tendsto (Prod.snd : ℝ × X → X) l (𝓝 x) := continuous_snd.tendsto (t,x)
  have hfst : (fun q : ℝ × X => q.1-t) =O[l] fun q => q-(t,x) := by
    apply IsBigO.of_bound 1
    exact Filter.Eventually.of_forall (fun q => by
      change ‖(q-(t,x)).1‖ ≤ 1*‖q-(t,x)‖
      rw [one_mul]
      exact norm_fst_le (q-(t,x)))
  have hsnd : (fun q : ℝ × X => q.2-x) =O[l] fun q => q-(t,x) := by
    apply IsBigO.of_bound 1
    exact Filter.Eventually.of_forall (fun q => by
      change ‖(q-(t,x)).2‖ ≤ 1*‖q-(t,x)‖
      rw [one_mul]
      exact norm_snd_le (q-(t,x)))
  have hr : (fun q : ℝ × X => u q.1-u t-(q.1-t) • u') =o[l] fun q => q-(t,x) :=
    (hu.isLittleO.comp_tendsto htend).trans_isBigO hfst
  have hbound : (fun q : ℝ × X => E q.2 (u q.1-u t-(q.1-t) • u')) =O[l]
      fun q => u q.1-u t-(q.1-t) • u' := by
    apply IsBigO.of_bound C
    exact Filter.Eventually.of_forall (fun q =>
      ((E q.2).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hE q.2) (norm_nonneg _)))
  have hfirst := hbound.trans_isLittleO hr
  have hcont : Tendsto (fun q : ℝ × X => E q.2 u'-E x u') l (𝓝 0) := by
    simpa only [sub_self,Function.comp_def] using
      (hc.tendsto.comp hxend).sub_const (E x u')
  have hsmall : (fun q : ℝ × X => E q.2 u'-E x u') =o[l] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).mpr hcont
  have hsecond : (fun q : ℝ × X => (q.1-t) • (E q.2 u'-E x u')) =o[l]
      fun q => q-(t,x) := by
    have h := (isBigO_refl (fun q : ℝ × X => q.1-t) l).smul_isLittleO hsmall
    simp only [smul_eq_mul,mul_one] at h
    exact h.trans_isBigO hfst
  have hthird : (fun q : ℝ × X => E q.2 (u t)-E x (u t)-D (q.2-x)) =o[l]
      fun q => q-(t,x) :=
    (hx.isLittleO.comp_tendsto hxend).trans_isBigO hsnd
  apply hasFDerivAt_iff_isLittleO.mpr
  apply ((hfirst.add hsecond).add hthird).congr_left
  intro q
  simp only [map_sub,map_smul,add_apply,comp_apply,toSpanSingleton_apply,coe_fst',coe_snd',smul_sub]
  module

end EulerBoundedEvaluation
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual exact lifted field is jointly differentiable in time and
covering-space coordinates. Uniform bounded Sobolev evaluation supplies the
time remainder estimate, so joint differentiability is a conclusion. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set ContinuousLinearMap EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSobolevPointEvaluation EulerSobolevJointEvaluation EulerMetricTransport
  EulerLiftedWeakDerivative EulerCylinderSmoothOrbit EulerVolterraConvolution
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : FieldTower P T)

def rawField (hT : 0 ≤ T) (q : ℝ × LiftTangent) : Vector3 :=
  A.pointField (projIcc 0 T hT q.1) (coveringMap P q.2)

theorem rawField_hasFDerivAt (hT : 0 ≤ T) (t : ℝ) (ht : t ∈ Icc 0 T)
    (u' : SobolevSpace P 3)
    (hd : HasDerivAt (extendPath T hT (A.realization 3)) u' t) (z : LiftTangent) :
    HasFDerivAt (A.rawField hT)
      (((toSpanSingleton ℝ (pointEvaluation P (coveringMap P z) u')).comp (fst ℝ ℝ LiftTangent)) +
        (fieldFDeriv P (A.pointField ⟨t,ht⟩) (coveringMap P z)).comp (snd ℝ ℝ LiftTangent)) (t,z) := by
  let E := fun y : LiftTangent => pointEvaluation P (coveringMap P y)
  let u := extendPath T hT (A.realization 3)
  have hs : HasFDerivAt (fun y => E y (u t))
      (fieldFDeriv P (A.pointField ⟨t,ht⟩) (coveringMap P z)) z := by
    have h := ((coverField_contDiff P (A.pointField ⟨t,ht⟩)
      (A.pointField_smooth ⟨t,ht⟩)).differentiable (by simp) z).hasFDerivAt
    rw [coverField_fderiv] at h
    simpa only [E,u,extendPath,projIcc_of_mem hT ht,pointField,coveringMap] using h
  have hc : ContinuousAt (fun y => E y u') z :=
    ((representative_continuous P u').comp (coveringMap_isOpenQuotient P).continuous).continuousAt
  exact EulerBoundedEvaluation.hasFDerivAt E (sobolevEmbeddingConstant P 3)
    (fun y => pointEvaluation_norm_le P (coveringMap P y)) u u' t z hd _ hs hc

end EulerAllOrderCorrectionData.FieldTower

namespace EulerAllOrderDriftCorrection.ExactLiftedPacket

open Set ContinuousLinearMap EulerLiftedGradientSpace EulerAllOrderCorrectionData
  EulerCylinderSobolevSpace EulerCylinderSobolev EulerSobolevPointEvaluation
  EulerSobolevCoefficientPressure EulerCorrectionResidualCancellation EulerMetricTransport
  EulerLiftedWeakDerivative EulerVolterraConvolution

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 < T} {A : Data P T} {B : Budget P hT A}
  (S : ExactLiftedPacket P hT A B)

def rawVelocity : ℝ × LiftTangent → Vector3 := S.velocity.rawField hT.le
def rawPressure : ℝ × LiftTangent → Vector3 := S.pressure.rawField hT.le

theorem rawVelocity_hasFDerivAt (t : ℝ) (ht : t ∈ Ioo 0 T) (z : LiftTangent) :
    HasFDerivAt S.rawVelocity
      (((toSpanSingleton ℝ (S.pointTimeDerivative ⟨t,ht.1.le,ht.2.le⟩ (coveringMap P z))).comp
          (fst ℝ ℝ LiftTangent)) +
        (fieldFDeriv P (S.velocity.pointField ⟨t,ht.1.le,ht.2.le⟩) (coveringMap P z)).comp
          (snd ℝ ℝ LiftTangent)) (t,z) := by
  let u' := restrictOperator P (by omega : 3 ≤ 6)
    (-nonlinearity P (A.atOrder P 6) le_rfl ⟨t,ht.1.le,ht.2.le⟩
      (S.velocity.realization 7 ⟨t,ht.1.le,ht.2.le⟩) -
      coefficientSobolevOperator P (A.metric.jet 6 ⟨t,ht.1.le,ht.2.le⟩)
        (S.pressure.realization 6 ⟨t,ht.1.le,ht.2.le⟩))
  have hd : HasDerivAt (extendPath T hT.le (S.velocity.realization 3)) u' t := by
    have h := (restrictOperator P (by omega : 3 ≤ 6)).hasFDerivAt.comp_hasDerivAt t
      (S.equation 6 le_rfl t ht)
    have he : (fun r => restrictOperator P (by omega : 3 ≤ 6)
        (extendPath T hT.le (S.velocity.realization 6) r)) =
        extendPath T hT.le (S.velocity.realization 3) := by
      funext r
      exact S.velocity.restrict_realization (by omega : 3 ≤ 6) _
    change HasDerivAt (fun r => restrictOperator P (by omega : 3 ≤ 6)
      (extendPath T hT.le (S.velocity.realization 6) r)) u' t at h
    rwa [he] at h
  have hv : pointEvaluation P (coveringMap P z) u' =
      S.pointTimeDerivative ⟨t,ht.1.le,ht.2.le⟩ (coveringMap P z) := by
    have h := (pointEvaluation P (coveringMap P z)).hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt (fun r => S.velocity.pointField (projIcc 0 T hT.le r) (coveringMap P z)) _ t at h
    exact h.unique (S.pointField_hasDerivAt (coveringMap P z) t ht)
  have h := S.velocity.rawField_hasFDerivAt hT.le t ⟨ht.1.le,ht.2.le⟩ u' hd z
  rw [hv] at h
  exact h

/-- The normalized equation now uses the genuine full Fréchet derivative of
the actual covering-space field, as required by physical coordinate change. -/
theorem raw_normalized_equation (t : ℝ) (ht : t ∈ Ioo 0 T) (z : LiftTangent) :
    fderiv ℝ S.rawVelocity (t,z) (1,0) +
      (A.linear.coefficient ⟨t,ht.1.le,ht.2.le⟩).coefficient (coveringMap P z) (S.rawVelocity (t,z)) +
      fderiv ℝ S.rawVelocity (t,z) (0,transportDirection A.κ A.direction (S.rawVelocity (t,z))) +
      (∑ i : Fin 3, (S.rawVelocity (t,z)) i •
        ((A.quadratic i).coefficient ⟨t,ht.1.le,ht.2.le⟩).coefficient (coveringMap P z)
          (S.rawVelocity (t,z))) +
      (A.metric.coefficient ⟨t,ht.1.le,ht.2.le⟩).coefficient (coveringMap P z)
        (S.rawPressure (t,z)) = 0 := by
  rw [(S.rawVelocity_hasFDerivAt t ht z).fderiv]
  simpa only [rawVelocity,rawPressure,FieldTower.rawField,projIcc_of_mem hT.le ⟨ht.1.le,ht.2.le⟩,
    add_apply,comp_apply,toSpanSingleton_apply,coe_fst',coe_snd',one_smul,zero_smul,map_zero,
    zero_add,add_zero] using S.pointwise_equation ⟨t,ht.1.le,ht.2.le⟩ (coveringMap P z)

end EulerAllOrderDriftCorrection.ExactLiftedPacket
end
end EulerChunkUnit

section EulerChunkUnit

/-! The child particle velocity matches the physical reconstruction of
the actual common correction, including the source spatial scaling. -/

noncomputable section

namespace EulerParentPacketFrames.Parent

open Set InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace EulerGraphInvariantFlow
  EulerAllOrderCorrectionData EulerAllOrderDriftCorrection EulerGraphPressurePotential
  EulerMetricTransport EulerPacketPhysicalTransform

variable (A : EulerParentPacketFrames.Parent)
  {P : ℝ} [Fact (0 < P)] {C : EulerAllOrderCorrectionData.Data P A.T}
  (B : EulerAllOrderDriftCorrection.Budget P A.T_pos C)

def correctedPacketVelocity (k : ℝ) (Y u : Icc (0 : ℝ) A.T → Space → Space)
    (t : Icc (0 : ℝ) A.T) (x : Space) : Space :=
  u t x + A.ell • (C.κ • A.frame.field t (A.ell⁻¹ • Y t x)
    ((B.correctedFieldTower P).pointField t (cylinderGraph P k C.direction (A.ell⁻¹ • Y t x))))

def packetInverse (Y : Icc (0 : ℝ) A.T → Space → Space) (q : ℝ × Space) : Space :=
  A.ell⁻¹ • Y (projIcc 0 A.T A.T_pos.le q.1) (A.ell • q.2)

theorem correctedPacketVelocity_eq_physical (k : ℝ)
    (Y u : Icc (0 : ℝ) A.T → Space → Space) (t : Icc (0 : ℝ) A.T) (x : Space) :
    A.correctedPacketVelocity B k Y u t x =
      u t x + A.ell • physicalVelocity C.κ k C.direction
        (fun q => A.frame.realField A.T A.T_pos.le q.1 q.2)
        ((B.correctedFieldTower P).rawField A.T_pos.le) (A.packetInverse Y) (t,A.ell⁻¹ • x) := by
  have hx : A.ell • (A.ell⁻¹ • x)=x := by
    rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  simp only [correctedPacketVelocity,EulerPacketPhysicalTransform.physicalVelocity,
    EulerPacketPhysicalTransform.inverseCoordinates,EulerPacketPhysicalTransform.graphVelocity,
    EulerPacketPhysicalTransform.spaceTimeGraph_apply,packetInverse,FieldTower.rawField,SmoothTimeField.realField_apply,
    projIcc_of_mem A.T_pos.le t.property,hx,cylinderGraph,coveringMap]

variable {raw : EulerPacketProfileRecursion.VectorField}
  (V : EulerPacketCylinderField.Field P A.T raw)
  (hV : C.approximation=V.toFieldTower)
  (G : EulerPhysicalGraphFlowBounds.Data P A.T)
  (hG : G.A=B.liftedPacketCoefficient P V)

include hV hG in
theorem lifted_graph_constraint (k : ℝ) (hk : k*C.κ=1)
    (t : Icc (0 : ℝ) A.T) (q : LiftTangent) :
    graphConstraint k C.direction (G.A.field t q)=0 := by
  rw [hG,B.liftedPacketCoefficient_eq_corrected P V hV]
  simp only [graphConstraint_apply,transportDirection,real_inner_smul_right]
  rw [← mul_assoc,hk,one_mul,sub_self]

include hV hG in
theorem graphPushforwardVelocity_corrected (k : ℝ)
    (Y u : Icc (0 : ℝ) A.T → Space → Space) (t : Icc (0 : ℝ) A.T) (x : Space) :
    A.graphPushforwardVelocity G k C.direction Y u t x = A.correctedPacketVelocity B k Y u t x := by
  have h := A.graphPushforwardVelocity_packet G k C.direction Y u C.κ
    (fun s q => (B.correctedFieldTower P).pointField s (coveringMap P q))
    (by
      intro s q
      rw [hG]
      exact B.liftedPacketCoefficient_eq_corrected P V hV s q) t x
  simpa only [correctedPacketVelocity,graphLinear_apply,cylinderGraph,coveringMap] using h

include hV hG in
theorem child_velocity_corrected (k : ℝ)
    (hgraph : ∀ t q, graphConstraint k C.direction (G.A.field t q)=0)
    (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
    (Y u : Icc (0 : ℝ) A.T → Space → Space)
    (hYX : ∀ t x, Y t (A.position t x)=x)
    (hvelocity : ∀ t x, A.velocity.field t x=u t (A.position t x))
    (t : Icc (0 : ℝ) A.T) (x : Space) :
    (A.child G k C.direction hgraph nextEll hnext hnext1).velocity.field t x =
      A.correctedPacketVelocity B k Y u t
        ((A.child G k C.direction hgraph nextEll hnext hnext1).position t x) :=
  (A.child_velocity_pushforward G k C.direction hgraph nextEll hnext hnext1 Y u hYX hvelocity t x).trans
    (A.graphPushforwardVelocity_corrected B V hV G hG k Y u t _)

end EulerParentPacketFrames.Parent
end
end EulerChunkUnit

section EulerChunkUnit

/-! Two actual time-derivative pairs give genuine joint C² regularity
for a smooth spatial coefficient path on interior times. -/

noncomputable section

open scoped ContDiff Topology

namespace SmoothTimeField

open Set Filter

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (A A₁ A₂ : SmoothTimeField (Icc (0 : ℝ) T) E V)

theorem jointDerivative_contDiffAt_one
    (hA : TimeDerivative T hT A A₁) (hA₁ : TimeDerivative T hT A₁ A₂)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    ContDiffAt ℝ 1 (Function.uncurry (jointDerivative T hT A A₁)) (t,x) := by
  have hq := realField_contDiffAt_one T hT A₁ A₂ hA₁ t ht x
  have hJ := realField_contDiffAt_one T hT A.derivative A₁.derivative
    (TimeDerivative.derivative T hT A A₁ hA) t ht x
  have hs := (ContinuousLinearMap.toSpanSingletonLIE ℝ V).toContinuousLinearEquiv.contDiff.contDiffAt.comp
    (t,x) hq
  let L : ((ℝ →L[ℝ] V) × (E →L[ℝ] V)) →L[ℝ] ((ℝ × E) →L[ℝ] V) :=
    (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ) (F := E) (G := V) ℝ).toContinuousLinearMap
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1)
    (E := (ℝ →L[ℝ] V) × (E →L[ℝ] V)) (F := (ℝ × E) →L[ℝ] V) L).contDiffAt.comp
    (t,x) (hs.prodMk hJ)

theorem realField_contDiffAt_two
    (hA : TimeDerivative T hT A A₁) (hA₁ : TimeDerivative T hT A₁ A₂)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : E) :
    ContDiffAt ℝ 2 (Function.uncurry (A.realField T hT)) (t,x) := by
  rw [show (2 : ℕ∞ω) = ((1 : ℕ)+1) from rfl,contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨Function.uncurry (jointDerivative T hT A A₁),
    ⟨{p : ℝ × E | p.1 ∈ Ioo 0 T},?_,?_⟩,
    jointDerivative_contDiffAt_one T hT A A₁ A₂ hA hA₁ t ht x⟩
  · exact (continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)
  · intro p hp
    exact realField_hasFDerivAt T hT A A₁ hA p.1 hp p.2

end SmoothTimeField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual normalized parent coordinates used by the packet. Joint
regularity, the frame, and inverse regularity are derived from the parent
time laws and the literal inverse map. -/

noncomputable section

namespace EulerParentPacketFrames.Parent

open Set Filter ContinuousLinearMap EulerSmoothLimit EulerSmoothBanachFlow
open scoped ContDiff Topology

variable (A : EulerParentPacketFrames.Parent)

private local instance : NormedAddCommGroup Space := inferInstance
private local instance : NormedSpace ℝ Space := inferInstance
private local instance : NormedAddCommGroup (ℝ × Space) := inferInstance
private local instance : NormedSpace ℝ (ℝ × Space) := inferInstance

def packetPosition (q : ℝ × Space) : Space :=
  A.ell⁻¹ • A.realPosition q.1 (A.ell • q.2)

@[simp] theorem packetPosition_apply (t : Icc (0 : ℝ) A.T) (x : Space) :
    A.packetPosition (t,x)=A.ell⁻¹ • A.position t (A.ell • x) := by
  rw [packetPosition,A.realPosition_apply]

theorem realPosition_contDiffAt_two (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : Space) :
    ContDiffAt ℝ 2 (Function.uncurry A.realPosition) (t,x) :=
  contDiffAt_snd.add
    (SmoothTimeField.realField_contDiffAt_two A.T A.T_pos.le
      A.displacement A.velocity A.acceleration A.displacement_time A.velocity_time t ht x)

theorem packetPosition_contDiffAt_two (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : Space) :
    ContDiffAt ℝ 2 A.packetPosition (t,x) :=
  ((A.realPosition_contDiffAt_two t ht (A.ell • x)).comp (t,x)
    (contDiffAt_fst.prodMk (contDiffAt_snd.const_smul A.ell))).const_smul A.ell⁻¹

theorem packetPosition_joint_continuous : Continuous A.packetPosition :=
  (A.realPosition_joint_continuous.comp
    (continuous_fst.prodMk (continuous_snd.const_smul A.ell))).const_smul A.ell⁻¹

theorem realPosition_hasFDerivAt (t : Icc (0 : ℝ) A.T) (ht : (t : ℝ) ∈ Ioo 0 A.T) (x : Space) :
    HasFDerivAt (Function.uncurry A.realPosition)
      ((toSpanSingleton ℝ (A.velocity.field t x)).coprod
        (ContinuousLinearMap.id ℝ Space+fderiv ℝ (A.displacement.field t : Space → Space) x)) (t,x) := by
  have h := hasFDerivAt_snd.add
    (SmoothTimeField.realField_hasFDerivAt A.T A.T_pos.le
      A.displacement A.velocity A.displacement_time t ht x)
  have he : snd ℝ ℝ Space + SmoothTimeField.jointDerivative A.T A.T_pos.le
        A.displacement A.velocity t x =
      (toSpanSingleton ℝ (A.velocity.field t x)).coprod
        (ContinuousLinearMap.id ℝ Space+fderiv ℝ (A.displacement.field t : Space → Space) x) := by
    apply ContinuousLinearMap.ext
    intro v
    change v.2+(v.1 • A.velocity.realField A.T A.T_pos.le t x+
      A.displacement.derivative.realField A.T A.T_pos.le t x v.2) =
      v.1 • A.velocity.field t x+(v.2+fderiv ℝ (A.displacement.field t : Space → Space) x v.2)
    rw [SmoothTimeField.realField_apply,SmoothTimeField.realField_apply]
    change v.2+(v.1 • A.velocity.field t x+A.displacement.derivativeField t x v.2) = _
    rw [A.displacement.derivativeField_eq]
    abel
  rw [he] at h
  exact h

def packetPositionDerivative (t : Icc (0 : ℝ) A.T) (x : Space) : (ℝ × Space) →L[ℝ] Space :=
  (toSpanSingleton ℝ (A.ell⁻¹ • A.velocity.field t (A.ell • x))).coprod (A.frame.field t x)

theorem packetPosition_hasFDerivAt (t : Icc (0 : ℝ) A.T) (ht : (t : ℝ) ∈ Ioo 0 A.T) (x : Space) :
    HasFDerivAt A.packetPosition (A.packetPositionDerivative t x) (t,x) := by
  let L : (ℝ × Space) →L[ℝ] (ℝ × Space) :=
    (fst ℝ ℝ Space).prod ((A.ell • ContinuousLinearMap.id ℝ Space).comp (snd ℝ ℝ Space))
  let J : (ℝ × Space) →L[ℝ] Space :=
    (toSpanSingleton ℝ (A.velocity.field t (A.ell • x))).coprod
      (ContinuousLinearMap.id ℝ Space+fderiv ℝ (A.displacement.field t : Space → Space) (A.ell • x))
  have hp : HasFDerivAt (Function.uncurry A.realPosition) J (L (t,x)) :=
    A.realPosition_hasFDerivAt t ht (A.ell • x)
  have h := (hp.comp ((t : ℝ),x) L.hasFDerivAt).const_smul A.ell⁻¹
  have he : A.ell⁻¹ • J.comp L = A.packetPositionDerivative t x := by
    apply ContinuousLinearMap.ext
    intro v
    change A.ell⁻¹ • (v.1 • A.velocity.field t (A.ell • x)+
      (ContinuousLinearMap.id ℝ Space+fderiv ℝ (A.displacement.field t : Space → Space) (A.ell • x))
        (A.ell • v.2)) = v.1 • (A.ell⁻¹ • A.velocity.field t (A.ell • x))+A.frame.field t x v.2
    rw [smul_add]
    apply congrArg₂ (fun a b : Space => a+b)
    · exact smul_comm A.ell⁻¹ v.1 _
    · rw [map_smul,smul_smul,inv_mul_cancel₀ A.ell_pos.ne',one_smul,A.frame_apply]
  rw [he] at h
  exact h

theorem packetPosition_spatial (t : Icc (0 : ℝ) A.T) (x : Space) :
    HasFDerivAt (fun y => A.packetPosition (t,y)) (A.frame.field t x) x := by
  have h := ((A.position_hasFDerivAt t (A.ell • x)).comp x
    (A.ell • ContinuousLinearMap.id ℝ Space).hasFDerivAt).const_smul A.ell⁻¹
  have he : A.ell⁻¹ •
      (ContinuousLinearMap.id ℝ Space+fderiv ℝ (A.displacement.field t : Space → Space) (A.ell • x)).comp
        (A.ell • ContinuousLinearMap.id ℝ Space) = A.frame.field t x := by
    apply ContinuousLinearMap.ext
    intro v
    change A.ell⁻¹ •
      (ContinuousLinearMap.id ℝ Space+fderiv ℝ (A.displacement.field t : Space → Space) (A.ell • x))
        (A.ell • v)=A.frame.field t x v
    rw [map_smul,smul_smul,inv_mul_cancel₀ A.ell_pos.ne',one_smul,A.frame_apply]
  rw [he] at h
  have hf : (fun y => A.packetPosition (t,y)) = (fun y => A.ell⁻¹ • A.position t (A.ell • y)) :=
    funext (A.packetPosition_apply t)
  rw [hf]
  exact h

theorem packetPosition_frame (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : Space) :
    A.frame.realField A.T A.T_pos.le t x =
      (fderiv ℝ A.packetPosition (t,x)).comp (inr ℝ ℝ Space) := by
  rw [(A.packetPosition_hasFDerivAt ⟨t,ht.1.le,ht.2.le⟩ ht x).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [packetPositionDerivative,comp_apply,inr_apply,coprod_apply,toSpanSingleton_apply,zero_smul,zero_add]
  simp only [SmoothTimeField.realField,EulerVolterraConvolution.extendPath,
    projIcc_of_mem A.T_pos.le ⟨ht.1.le,ht.2.le⟩]

theorem packetPosition_frame_eventually (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : Space) :
    (fun q : ℝ × Space => A.frame.realField A.T A.T_pos.le q.1 q.2) =ᶠ[𝓝 (t,x)]
      fun q => (fderiv ℝ A.packetPosition q).comp (inr ℝ ℝ Space) := by
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)] with q hq
  exact A.packetPosition_frame q.1 hq q.2

theorem packetPosition_time (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : Space) :
    fderiv ℝ A.packetPosition (t,x) (1,0) =
      A.ell⁻¹ • A.velocity.field ⟨t,ht.1.le,ht.2.le⟩ (A.ell • x) := by
  rw [(A.packetPosition_hasFDerivAt ⟨t,ht.1.le,ht.2.le⟩ ht x).fderiv]
  simp only [packetPositionDerivative,coprod_apply,toSpanSingleton_apply,one_smul,map_zero,add_zero]

theorem packetInverse_left (Y : Icc (0 : ℝ) A.T → Space → Space)
    (hYX : ∀ t x, Y t (A.position t x)=x) (q : ℝ × Space) :
    A.packetInverse Y (q.1,A.packetPosition q)=q.2 := by
  change A.ell⁻¹ • Y (projIcc 0 A.T A.T_pos.le q.1)
    (A.ell • (A.ell⁻¹ • A.position (projIcc 0 A.T A.T_pos.le q.1) (A.ell • q.2)))=q.2
  rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul,hYX,
    smul_smul,inv_mul_cancel₀ A.ell_pos.ne',one_smul]

theorem packetInverse_right (Y : Icc (0 : ℝ) A.T → Space → Space)
    (hXY : ∀ t x, A.position t (Y t x)=x) (q : ℝ × Space) :
    A.packetPosition (q.1,A.packetInverse Y q)=q.2 := by
  change A.ell⁻¹ • A.position (projIcc 0 A.T A.T_pos.le q.1)
    (A.ell • (A.ell⁻¹ • Y (projIcc 0 A.T A.T_pos.le q.1) (A.ell • q.2)))=q.2
  rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul,hXY,
    smul_smul,inv_mul_cancel₀ A.ell_pos.ne',one_smul]

theorem packetInverse_joint_continuous (Y : Icc (0 : ℝ) A.T → Space → Space)
    (hY : Continuous (Function.uncurry Y)) : Continuous (A.packetInverse Y) :=
  (hY.comp (((show Continuous (projIcc 0 A.T A.T_pos.le) from continuous_projIcc).comp continuous_fst).prodMk
    (continuous_snd.const_smul A.ell))).const_smul A.ell⁻¹

def frameEquiv (t : Icc (0 : ℝ) A.T) (x : Space) : Space ≃L[ℝ] Space :=
  ContinuousLinearEquiv.equivOfInverse (A.frame.field t x) (A.inverse.field t x)
    (A.inverse_left t x) (A.inverse_right t x)

def packetLift (q : ℝ × Space) : ℝ × Space := (q.1,A.packetPosition q)
def packetInverseLift (Y : Icc (0 : ℝ) A.T → Space → Space) (q : ℝ × Space) : ℝ × Space :=
  (q.1,A.packetInverse Y q)

theorem packetLift_hasFDerivAt (t : Icc (0 : ℝ) A.T) (ht : (t : ℝ) ∈ Ioo 0 A.T) (x : Space) :
    HasFDerivAt A.packetLift
      (timeLiftEquiv (A.frameEquiv t x) (A.ell⁻¹ • A.velocity.field t (A.ell • x))).toContinuousLinearMap
      (t,x) := by
  have h := hasFDerivAt_fst.prodMk (A.packetPosition_hasFDerivAt t ht x)
  have he : (fst ℝ ℝ Space).prod (A.packetPositionDerivative t x) =
      (timeLiftEquiv (A.frameEquiv t x) (A.ell⁻¹ • A.velocity.field t (A.ell • x))).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext rfl
    rfl
  rw [he] at h
  exact h

theorem packetInverseLift_contDiffAt_two (Y : Icc (0 : ℝ) A.T → Space → Space)
    (hXY : ∀ t x, A.position t (Y t x)=x)
    (hY : Continuous (Function.uncurry Y))
    (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : Space) :
    ContDiffAt ℝ 2 (A.packetInverseLift Y) (t,x) := by
  let y := A.packetInverse Y (t,x)
  apply EulerSmoothImplicitLift.contDiffAt_of_identity
    (A.packetInverseLift Y) A.packetLift id (t,x) 2 (by norm_num)
    ((continuous_fst.prodMk (A.packetInverse_joint_continuous Y hY)).continuousAt)
    (contDiffAt_fst.prodMk (A.packetPosition_contDiffAt_two t ht y))
    contDiff_id.contDiffAt
    (timeLiftEquiv (A.frameEquiv ⟨t,ht.1.le,ht.2.le⟩ y)
      (A.ell⁻¹ • A.velocity.field ⟨t,ht.1.le,ht.2.le⟩ (A.ell • y)))
  · exact A.packetLift_hasFDerivAt ⟨t,ht.1.le,ht.2.le⟩ ht y
  · intro q
    change (q.1,A.packetPosition (q.1,A.packetInverse Y q))=q
    apply Prod.ext
    · rfl
    · exact A.packetInverse_right Y hXY q

end EulerParentPacketFrames.Parent
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal physical-label bounds feed the source coefficient factory.
The constructed child inherits this interface from its proved three-field
estimate; frame and coefficient identifications are not extra hypotheses. -/

noncomputable section

namespace EulerParentPacketFrames

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerLpTranslation
  EulerPacketParentLabelBounds EulerMeanClassicalWordBounds EulerPacketCofactor
  EulerPacketPiola EulerGraphInvariantFlow

structure LabelData (G : Parent) where
  K : ℝ
  K_one : 1 ≤ K
  displacement : Icc (0 : ℝ) G.T → SmoothL2Field Space
  velocity : Icc (0 : ℝ) G.T → SmoothL2Field Space
  acceleration : Icc (0 : ℝ) G.T → SmoothL2Field Space
  displacement_match : ∀ t x, (displacement t).field x=G.displacement.field t x
  velocity_match : ∀ t x, (velocity t).field x=G.velocity.field t x
  acceleration_match : ∀ t x, (acceleration t).field x=G.acceleration.field t x
  displacement_bound : ∀ t, HasLabelBound K (displacement t)
  velocity_bound : ∀ t, HasLabelBound K (velocity t)
  acceleration_bound : ∀ t, HasLabelBound K (acceleration t)

namespace LabelData

variable {G : Parent} (L : LabelData G)

theorem frame_match (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.frame.field t x=ContinuousLinearMap.id ℝ Space+fderiv ℝ (L.displacement t).field (G.ell • x) := by
  rw [G.frame_apply,← funext (L.displacement_match t)]

theorem first_match (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.first.field t x=fderiv ℝ (L.velocity t).field (G.ell • x) := by
  rw [G.first_apply,← funext (L.velocity_match t)]

theorem second_match (t : Icc (0 : ℝ) G.T) (x : Space) :
    G.second.field t x=fderiv ℝ (L.acceleration t).field (G.ell • x) := by
  rw [G.second_apply,← funext (L.acceleration_match t)]

def normalBudget {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (m : Space) (hm : ‖m‖=1) (R : U ≃ₗᵢ[ℝ] EulerTransverseFrameCoordinates.referencePlane m)
    (S : Set Space) (hS : IsCompact S) (q : ℕ) :
    EulerTransversePacketJoin.NormalBudget (G.transverseData m hm R S hS) q
      (EulerPacketParentNormalBudget.radius (coefficientRadius L.K)
        (frameAmplitude L.K) (gradientAmplitude L.K)) :=
  EulerPacketParentLabelBudgets.normalBudget (G.transverseData m hm R S hS) q
    L.displacement L.velocity G.ell L.K G.ell_pos.le G.ell_le_one (zero_le_one.trans L.K_one)
    L.displacement_bound L.velocity_bound L.frame_match L.first_match G.frame_det

def meanBudget (H : LowBounds G) (q : ℕ) (Ti : ℝ) (hT : G.T ≤ 1) (hTi : G.T⁻¹ ≤ Ti) :
    EulerMeanPacketProvider.Budget (G.meanData H) q
      (EulerPacketParentMeanBudget.radius q G.T Ti (coefficientRadius L.K)
        (frameAmplitude L.K) (gradientAmplitude L.K) (gradientAmplitude L.K) H.L) :=
  EulerPacketParentLabelBudgets.meanBudget (G.meanData H) q
    L.displacement L.velocity L.acceleration Ti L.K hT hTi (zero_le_one.trans L.K_one)
    L.displacement_bound L.velocity_bound L.acceleration_bound
    L.frame_match L.first_match L.second_match G.frame_det

theorem block_nonneg (A : SmoothL2Field Space) (n : ℕ) :
    0 ≤ classicalBlockSize EulerPacketParentLabelBounds.direction 6 A.toLp A.translation_contDiff n := by
  unfold classicalBlockSize classicalBaseSize
  positivity

variable {P : ℝ} [Fact (0 < P)] (B : EulerPhysicalGraphFlowBounds.Data P G.T)
  (k : ℝ) (m : Space) (hgraph : ∀ t z, graphConstraint k m (B.A.field t z)=0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
  (E : Icc (0 : ℝ) G.T → EulerChildParticleFieldBounds.Data)
  (hD : ∀ t, (E t).parentDisplacement=L.displacement t)
  (hV : ∀ t, (E t).parentVelocity=L.velocity t)
  (hW : ∀ t, (E t).parentAcceleration=L.acceleration t)
  (hd : ∀ t, (E t).displacement=B.displacementField k m G.ell G.ell_pos t)
  (hv : ∀ t, (E t).velocity=B.velocityField k m G.ell G.ell_pos t)
  (hw : ∀ t, (E t).acceleration=B.accelerationFieldL2 k m G.ell G.ell_pos t)

def child (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ t n,
      classicalBlockSize direction 6 (E t).childDisplacement.toLp (E t).childDisplacement.translation_contDiff n+
      classicalBlockSize direction 6 (E t).childVelocity.toLp (E t).childVelocity.translation_contDiff n+
      classicalBlockSize direction 6 (E t).childAcceleration.toLp (E t).childAcceleration.translation_contDiff n ≤
        K^(n+1)*(n.factorial : ℝ)^2) :
    LabelData (G.child B k m hgraph nextEll hnext hnext1) := by
  have hmatch := G.child_fields_match B k m hgraph nextEll hnext hnext1 E
    (fun t x => by rw [hD]; exact L.displacement_match t x)
    (fun t x => by rw [hV]; exact L.velocity_match t x)
    (fun t x => by rw [hW]; exact L.acceleration_match t x) hd hv hw
  exact {
    K := K
    K_one := hK
    displacement := fun t => (E t).childDisplacement
    velocity := fun t => (E t).childVelocity
    acceleration := fun t => (E t).childAcceleration
    displacement_match := fun t x => (hmatch t x).1
    velocity_match := fun t x => (hmatch t x).2.1
    acceleration_match := fun t x => (hmatch t x).2.2
    displacement_bound := fun t n => by
      have h1 := block_nonneg (E t).childVelocity n
      have h2 := block_nonneg (E t).childAcceleration n
      linarith [hb t n]
    velocity_bound := fun t n => by
      have h1 := block_nonneg (E t).childDisplacement n
      have h2 := block_nonneg (E t).childAcceleration n
      linarith [hb t n]
    acceleration_bound := fun t n => by
      have h1 := block_nonneg (E t).childDisplacement n
      have h2 := block_nonneg (E t).childVelocity n
      linarith [hb t n] }

end LabelData
end EulerParentPacketFrames
end
end EulerChunkUnit


