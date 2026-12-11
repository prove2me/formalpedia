-- Prove2me | Definitions.hex_8b.hex_9b.Def_EulerChunk3641_018eb
-- name    : EulerChunk3641_018eb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:52:02.94461+00:00
-- url     : https://prove2.me/theorems/8b9b58bc-2cf2-5509-bde0-bed2def168de
-- title:
--   EulerChunk3641_018eb
-- statement:
--   EulerChunk3641_018eb is the next chunk of the Euler equation development (POST-SEQUENCE row114, order idx130, pred 018ea row113), importing only the published server module Def_EulerChunk3641_018ea (sole L1 SERVER; PUBLISHED run499 2nd poll, job 2a94190b, tid afb778af-62ff-5c46-90db-5127abaa56c4, server sha dc9376f2). It carries the EulerChunkUnit sections verbatim from the canonical chunk_018eb modulo imports (129 canonical imports stripped incl trailing-import trap, body byte-identical from first section; metadata FULL64==disk). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018ea; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate499 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_018eb (3.8s) WALL 4.96s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted; scoped pgrep sandbox-clear), FULL64 recomputed fresh == keeper metadata handoffs/euler/018eb-successor/metadata.json.

import Definitions.hex_af.hex_b7.Def_EulerChunk3641_018ea

section EulerChunkUnit

/-! A true particle velocity law and the actual Euler equation determine
the particle acceleration. Continuity extends the identity to both
endpoints; no acceleration or pressure-force match is assumed. -/

noncomputable section

namespace EulerParentPacketFrames.Parent

open Set Filter EulerSmoothLimit
open scoped Topology

variable (A : EulerParentPacketFrames.Parent)

def realPosition (t : ℝ) (x : Space) : Space :=
  x+A.displacement.realField A.T A.T_pos.le t x

@[simp] theorem realPosition_apply (t : Icc (0 : ℝ) A.T) (x : Space) :
    A.realPosition t x=A.position t x := by
  simp only [realPosition,SmoothTimeField.realField_apply,position]

theorem realPosition_joint_continuous : Continuous (Function.uncurry A.realPosition) :=
  continuous_snd.add (A.displacement.realField_joint_continuous A.T A.T_pos.le)

theorem position_time (t : Icc (0 : ℝ) A.T) (x : Space) :
    HasDerivWithinAt (fun s => A.realPosition s x) (A.velocity.field t x) (Icc (0 : ℝ) A.T) t :=
  (A.displacement_time t x).const_add x

theorem acceleration_eq_neg_gradient
    (u : ℝ × Space → Space) (p : ℝ × Space → ℝ)
    (hvelocity : ∀ (t : Icc (0 : ℝ) A.T) x, A.velocity.field t x=u (t,A.position t x))
    (hdiff : ∀ t ∈ Ioo 0 A.T, ∀ x, DifferentiableAt ℝ u (t,x))
    (heuler : ∀ t ∈ Ioo 0 A.T, ∀ x, EulerLagrangian.momentumResidual u p (t,x)=0)
    (t : Icc (0 : ℝ) A.T) (ht : (t : ℝ) ∈ Ioo 0 A.T) (x : Space) :
    A.acceleration.field t x= -gradient (fun y => p (t,y)) (A.position t x) := by
  have hp := (A.position_time t x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hi := (hasDerivAt_id (t : ℝ)).prodMk hp
  have ho : HasFDerivAt u (fderiv ℝ u (t,A.position t x)) (id (t : ℝ),A.realPosition t x) := by
    simpa only [id_eq,A.realPosition_apply] using (hdiff t ht (A.position t x)).hasFDerivAt
  have hc := ho.comp_hasDerivAt (t : ℝ) hi
  have hc' : HasDerivAt (fun s => u (s,A.realPosition s x))
      (fderiv ℝ u (t,A.position t x) (1,A.velocity.field t x)) t := by
    simpa only [Function.comp_def,id_eq,A.realPosition_apply] using hc
  have he : (fun s => u (s,A.realPosition s x)) =ᶠ[𝓝 (t : ℝ)]
      (fun s => A.velocity.realField A.T A.T_pos.le s x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hm := hvelocity ⟨s,hs.1.le,hs.2.le⟩ x
    simpa only [realPosition,SmoothTimeField.realField,EulerVolterraConvolution.extendPath,
      projIcc_of_mem A.T_pos.le ⟨hs.1.le,hs.2.le⟩,position] using hm.symm
  have hv := ((A.velocity_time t x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq he
  have ha := hv.unique hc'
  have hh := heuler t ht (A.position t x)
  change fderiv ℝ u (t,A.position t x) (1,u (t,A.position t x)) +
    gradient (fun y => p (t,y)) (A.position t x)=0 at hh
  rw [← hvelocity t x,← ha] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem acceleration_physical_of_euler
    (u : ℝ × Space → Space) (p : ℝ × Space → ℝ)
    (force : Icc (0 : ℝ) A.T → Space → Space)
    (hforce : Continuous (Function.uncurry force))
    (hgradient : ∀ (t : Icc (0 : ℝ) A.T) x, gradient (fun y => p (t,y)) x=force t x)
    (hvelocity : ∀ (t : Icc (0 : ℝ) A.T) x, A.velocity.field t x=u (t,A.position t x))
    (hdiff : ∀ t ∈ Ioo 0 A.T, ∀ x, DifferentiableAt ℝ u (t,x))
    (heuler : ∀ t ∈ Ioo 0 A.T, ∀ x, EulerLagrangian.momentumResidual u p (t,x)=0)
    (t : Icc (0 : ℝ) A.T) (x : Space) :
    A.acceleration.field t x= -force t (A.position t x) := by
  let f : ℝ → Space := fun s => A.acceleration.realField A.T A.T_pos.le s x
  let g : ℝ → Space := fun s => -force (projIcc 0 A.T A.T_pos.le s) (A.realPosition s x)
  have hf : Continuous f :=
    (A.acceleration.realField_joint_continuous A.T A.T_pos.le).comp
      (continuous_id.prodMk continuous_const)
  have hg : Continuous g :=
    (hforce.comp ((show Continuous (projIcc 0 A.T A.T_pos.le) from continuous_projIcc).prodMk
      (A.realPosition_joint_continuous.comp (continuous_id.prodMk continuous_const)))).neg
  have he : EqOn f g (Ioo 0 A.T) := by
    intro s hs
    have hh := A.acceleration_eq_neg_gradient u p hvelocity hdiff heuler ⟨s,hs.1.le,hs.2.le⟩ hs x
    rw [hgradient] at hh
    simpa only [f,g,realPosition,SmoothTimeField.realField,EulerVolterraConvolution.extendPath,
      projIcc_of_mem A.T_pos.le ⟨hs.1.le,hs.2.le⟩,position] using hh
  have htc : (t : ℝ) ∈ closure (Ioo (0 : ℝ) A.T) := by
    rw [closure_Ioo A.T_pos.ne]
    exact t.property
  have hh := he.closure hf hg htc
  simpa only [f,g,SmoothTimeField.realField_apply,A.realPosition_apply,
    projIcc_of_mem A.T_pos.le t.property] using hh

end EulerParentPacketFrames.Parent
end
end EulerChunkUnit

section EulerChunkUnit

/-! A volume-preserving map of the real cylinder cover which commutes
with deck translations induces a measure-preserving cylinder map. The
proof compares genuine fundamental domains; it does not integrate a
nonzero periodic function over the whole real cover. -/

noncomputable section

namespace EulerCylinderMeasureDescent

open Set Function MeasureTheory EulerLiftedGradientSpace
open scoped Pointwise

variable (P : ℝ) [Fact (0 < P)]

local instance (priority := 2000) deckVAdd : VAdd (AddSubgroup.zmultiples P) LiftTangent where
  vadd c z := (z.1,(c : ℝ)+z.2)

local instance deckAction : AddAction (AddSubgroup.zmultiples P) LiftTangent where
  vadd := (· +ᵥ ·)
  zero_vadd z := by
    change (z.1,(0 : ℝ)+z.2)=z
    simp
  add_vadd c d z := by
    change (z.1,((c : ℝ)+(d : ℝ))+z.2) = (z.1,(c : ℝ)+((d : ℝ)+z.2))
    rw [add_assoc]

omit [Fact (0 < P)] in
theorem deck_apply (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    c +ᵥ z = (z.1,(c : ℝ)+z.2) := rfl

local instance deckMeasurable : MeasurableConstVAdd (AddSubgroup.zmultiples P) LiftTangent where
  measurable_const_vadd _c := measurable_fst.prodMk (measurable_const.add measurable_snd)

local instance deckInvariant : VAddInvariantMeasure (AddSubgroup.zmultiples P) LiftTangent volume where
  measure_preimage_vadd c s hs := by
    have hp := (MeasurePreserving.id (volume : Measure Vector3)).prod
      (measurePreserving_add_left (volume : Measure ℝ) (c : ℝ))
    exact hp.measure_preimage hs.nullMeasurableSet

omit [Fact (0 < P)] in
theorem coveringMap_deck (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    coveringMap P (c +ᵥ z) = coveringMap P z := by
  have hc : ((c : ℝ) : AddCircle P)=0 := (QuotientAddGroup.eq_zero_iff _).2 c.property
  simp only [deck_apply,coveringMap,AddCircle.coe_add,hc,zero_add]

def strip : Set LiftTangent := Prod.snd ⁻¹' Ioc (0 : ℝ) P

omit [Fact (0 < P)] in
theorem strip_measurable : MeasurableSet (strip P) := measurable_snd measurableSet_Ioc

theorem strip_fundamental : IsAddFundamentalDomain (AddSubgroup.zmultiples P) (strip P) volume := by
  have h := (isAddFundamentalDomain_Ioc (Fact.out : 0 < P) 0).preimage_of_equiv
    (G := AddSubgroup.zmultiples P) (H := AddSubgroup.zmultiples P)
    (f := (Prod.snd : LiftTangent → ℝ))
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Vector3)) (ν := volume))
    (e := id) Function.bijective_id (fun _ _ => rfl)
  convert! h using 1
  simp only [zero_add,strip]

theorem coveringMap_measurePreserving :
    MeasurePreserving (coveringMap P) (volume.restrict (strip P)) (liftMeasure P) := by
  have hm : (volume : Measure LiftTangent).restrict (strip P) =
      (volume : Measure Vector3).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) P)) := by
    change (volume.prod volume).restrict (Prod.snd ⁻¹' Ioc (0 : ℝ) P) = _
    rw [← univ_prod,← Measure.prod_restrict,Measure.restrict_univ]
  rw [hm]
  have hp := (MeasurePreserving.id (volume : Measure Vector3)).prod (AddCircle.measurePreserving_mk P 0)
  simp only [zero_add] at hp
  convert! hp using 1

theorem quotient_set_measure (s : Set (LiftDomain P)) (hs : MeasurableSet s) :
    liftMeasure P s = volume (coveringMap P ⁻¹' s ∩ strip P) := by
  have h := (coveringMap_measurePreserving P).measure_preimage hs.nullMeasurableSet
  rw [Measure.restrict_apply ((coveringMap_measurePreserving P).measurable hs)] at h
  exact h.symm

theorem measurePreserving_of_cover
    (f : LiftTangent → LiftTangent) (g : LiftDomain P → LiftDomain P)
    (hf : MeasurePreserving f volume volume) (hg : Measurable g)
    (hdeck : ∀ (c : AddSubgroup.zmultiples P) z,
      f (z.1,(c : ℝ)+z.2) = ((f z).1,(c : ℝ)+(f z).2))
    (hcover : ∀ z, coveringMap P (f z)=g (coveringMap P z)) :
    MeasurePreserving g (liftMeasure P) (liftMeasure P) := by
  have hequiv (c : AddSubgroup.zmultiples P) : Semiconj f (c +ᵥ ·) (c +ᵥ ·) := hdeck c
  have hfd := strip_fundamental P
  have hfd' : IsAddFundamentalDomain (AddSubgroup.zmultiples P) (f ⁻¹' strip P) volume :=
    hfd.preimage_of_equiv hf.quasiMeasurePreserving (e := id) Function.bijective_id hequiv
  refine ⟨hg,?_⟩
  ext s hs
  rw [Measure.map_apply hg hs,quotient_set_measure P (g ⁻¹' s) (hg hs),quotient_set_measure P s hs]
  have hset : coveringMap P ⁻¹' (g ⁻¹' s) = f ⁻¹' (coveringMap P ⁻¹' s) := by
    ext z
    simp only [mem_preimage,hcover]
  rw [hset]
  have hA : MeasurableSet (coveringMap P ⁻¹' s) := (coveringMap_measurePreserving P).measurable hs
  calc
    volume (f ⁻¹' (coveringMap P ⁻¹' s) ∩ strip P) =
        volume (f ⁻¹' (coveringMap P ⁻¹' s) ∩ f ⁻¹' strip P) := by
      apply hfd.measure_set_eq hfd' (hf.measurable hA)
      intro c
      ext z
      change coveringMap P (f (c +ᵥ z)) ∈ s ↔ coveringMap P (f z) ∈ s
      rw [hequiv c z,coveringMap_deck]
    _ = volume (f ⁻¹' ((coveringMap P ⁻¹' s) ∩ strip P)) := by rw [preimage_inter]
    _ = volume ((coveringMap P ⁻¹' s) ∩ strip P) :=
      hf.measure_preimage (hA.inter (strip_measurable P)).nullMeasurableSet

end EulerCylinderMeasureDescent
end
end EulerChunkUnit

section EulerChunkUnit

/-! Canonical descent of periodic cover fields and deck-equivariant maps
to the cylinder, with genuine continuity, inverse and volume properties. -/

noncomputable section

namespace EulerCylinderCoverDescent

open Set Function MeasureTheory EulerLiftedGradientSpace

variable (P : ℝ) [Fact (0 < P)]

def sectionPoint (q : LiftDomain P) : LiftTangent :=
  (q.1,(AddCircle.equivIoc P 0 q.2 : ℝ))

theorem coveringMap_sectionPoint (q : LiftDomain P) : coveringMap P (sectionPoint P q)=q := by
  simp only [sectionPoint,coveringMap,AddCircle.coe_equivIoc,Prod.mk.eta]

theorem sectionPoint_measurable : Measurable (sectionPoint P) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp
    (AddCircle.measurableEquivIoc P 0).measurable).comp measurable_snd)

def descend {V : Type*} (f : LiftTangent → V) (q : LiftDomain P) : V := f (sectionPoint P q)

theorem descend_cover {V : Type*} (f : LiftTangent → V)
    (hf : ∀ a b, coveringMap P a=coveringMap P b → f a=f b) (z : LiftTangent) :
    descend P f (coveringMap P z)=f z :=
  hf _ _ (coveringMap_sectionPoint P (coveringMap P z))

theorem descend_measurable {V : Type*} [MeasurableSpace V] (f : LiftTangent → V)
    (hf : Measurable f) : Measurable (descend P f) := hf.comp (sectionPoint_measurable P)

theorem descend_continuous {V : Type*} [TopologicalSpace V] (f : LiftTangent → V)
    (hf : Continuous f) (he : ∀ a b, coveringMap P a=coveringMap P b → f a=f b) :
    Continuous (descend P f) := by
  apply (coveringMap_isOpenQuotient P).isQuotientMap.continuous_iff.mpr
  have h : descend P f ∘ coveringMap P = f := funext (descend_cover P f he)
  rw [h]
  exact hf

theorem descend_joint_continuous {K V : Type*} [TopologicalSpace K] [TopologicalSpace V]
    (f : K → LiftTangent → V) (hf : Continuous (Function.uncurry f))
    (he : ∀ t a b, coveringMap P a=coveringMap P b → f t a=f t b) :
    Continuous (fun z : K × LiftDomain P => descend P (f z.1) z.2) := by
  apply (IsOpenQuotientMap.id.prodMap (coveringMap_isOpenQuotient P)).isQuotientMap.continuous_iff.mpr
  have h : (fun z : K × LiftDomain P => descend P (f z.1) z.2) ∘
      Prod.map id (coveringMap P) = Function.uncurry f := by
    funext z
    exact descend_cover P (f z.1) (he z.1) z.2
  rw [h]
  exact hf

omit [Fact (0 < P)] in
theorem fiber_constant_of_deck {V : Type*} (f : LiftTangent → V)
    (hf : ∀ (c : AddSubgroup.zmultiples P) z, f (z.1,(c : ℝ)+z.2)=f z)
    (a b : LiftTangent) (h : coveringMap P a=coveringMap P b) : f a=f b := by
  have h₁ : a.1=b.1 := congrArg (fun q : LiftDomain P => q.1) h
  have h₂ : (a.2 : AddCircle P)=(b.2 : AddCircle P) :=
    congrArg (fun q : LiftDomain P => q.2) h
  have hm : a.2-b.2 ∈ AddSubgroup.zmultiples P := QuotientAddGroup.eq_iff_sub_mem.mp h₂
  let c : AddSubgroup.zmultiples P := ⟨a.2-b.2,hm⟩
  have hz : (b.1,(c : ℝ)+b.2)=a := by
    apply Prod.ext
    · exact h₁.symm
    · exact sub_add_cancel a.2 b.2
  rw [← hz]
  exact hf c b

def descendMap (f : LiftTangent → LiftTangent) : LiftDomain P → LiftDomain P :=
  descend P (coveringMap P ∘ f)

variable (f : LiftTangent → LiftTangent)
  (hdeck : ∀ (c : AddSubgroup.zmultiples P) z,
    f (z.1,(c : ℝ)+z.2)=((f z).1,(c : ℝ)+(f z).2))

include hdeck in
omit [Fact (0 < P)] in
theorem map_fiber_constant (a b : LiftTangent) (h : coveringMap P a=coveringMap P b) :
    coveringMap P (f a)=coveringMap P (f b) := by
  apply fiber_constant_of_deck P (coveringMap P ∘ f) _ a b h
  intro c z
  change coveringMap P (f (z.1,(c : ℝ)+z.2))=coveringMap P (f z)
  rw [hdeck]
  exact EulerCylinderMeasureDescent.coveringMap_deck P c (f z)

include hdeck in
theorem descendMap_cover (z : LiftTangent) :
    descendMap P f (coveringMap P z)=coveringMap P (f z) :=
  descend_cover P (coveringMap P ∘ f) (map_fiber_constant P f hdeck) z

include hdeck in
theorem descendMap_continuous (hf : Continuous f) : Continuous (descendMap P f) :=
  descend_continuous P _ ((coveringMap_isOpenQuotient P).continuous.comp hf)
    (map_fiber_constant P f hdeck)

include hdeck in
theorem descendMap_measurePreserving (hf : MeasurePreserving f volume volume) :
    MeasurePreserving (descendMap P f) (liftMeasure P) (liftMeasure P) :=
  EulerCylinderMeasureDescent.measurePreserving_of_cover P f (descendMap P f) hf
    (descend_measurable P _ ((coveringMap_isOpenQuotient P).continuous.measurable.comp hf.measurable))
    hdeck (fun z => (descendMap_cover P f hdeck z).symm)

include hdeck in
theorem descendMap_leftInverse (g : LiftTangent → LiftTangent)
    (hg : ∀ (c : AddSubgroup.zmultiples P) z,
      g (z.1,(c : ℝ)+z.2)=((g z).1,(c : ℝ)+(g z).2))
    (hgf : Function.LeftInverse g f) :
    Function.LeftInverse (descendMap P g) (descendMap P f) := by
  intro q
  obtain ⟨z,rfl⟩ := (coveringMap_isOpenQuotient P).surjective q
  rw [descendMap_cover P f hdeck,descendMap_cover P g hg,hgf]

end EulerCylinderCoverDescent
end
end EulerChunkUnit

section EulerChunkUnit

/-! Descended cover tensors are the actual local spatial derivatives on
the cylinder. Their composition is the literal finite Taylor composition
used by the cylinder L² estimate. -/

noncomputable section

namespace EulerCylinderCoverDescent

open Set Function EulerLiftedGradientSpace EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (f : LiftTangent → W)
  (hperiod : ∀ (c : AddSubgroup.zmultiples P) z, f (z.1,(c : ℝ)+z.2)=f z)

include hperiod in
omit [Fact (0 < P)] in
theorem iteratedFDeriv_deck (n : ℕ) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    iteratedFDeriv ℝ n f (z.1,(c : ℝ)+z.2)=iteratedFDeriv ℝ n f z := by
  let a : LiftTangent := (0,(c : ℝ))
  have shift (w : LiftTangent) : w+a=(w.1,(c : ℝ)+w.2) := by
    apply Prod.ext <;> simp [a,add_comm]
  have he : (fun w => f (w+a))=f := by
    funext w
    rw [shift,hperiod]
  rw [← shift,← iteratedFDeriv_comp_add_right n a z,he]

def jetSeries (q : LiftDomain P) : FormalMultilinearSeries ℝ LiftTangent W :=
  fun n => descend P (iteratedFDeriv ℝ n f) q

include hperiod in
theorem jetSeries_cover (n : ℕ) (z : LiftTangent) :
    jetSeries P f (coveringMap P z) n=iteratedFDeriv ℝ n f z :=
  descend_cover P _ (fiber_constant_of_deck P _ (iteratedFDeriv_deck P f hperiod n)) z

include hperiod in
omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem localFieldLift_descend_cover (z : LiftTangent) :
    localFieldLift P (descend P f) (coveringMap P z)=fun h => f (z+h) := by
  have h0 : localFieldLift P (descend P f) 0=f := by
    funext h
    change descend P f ((0 : Vector3)+h.1,(0 : AddCircle P)+(h.2 : AddCircle P))=f h
    rw [zero_add,zero_add]
    exact descend_cover P f (fiber_constant_of_deck P f hperiod) h
  rw [localFieldLift_cover,h0]

include hperiod in
theorem descend_smooth (hf : ContDiff ℝ ∞ f) (q : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (descend P f) q) := by
  obtain ⟨z,rfl⟩ := (coveringMap_isOpenQuotient P).surjective q
  rw [localFieldLift_descend_cover P f hperiod]
  exact hf.comp (contDiff_const.add contDiff_id)

include hperiod in
theorem jetSeries_eq_local (q : LiftDomain P) (n : ℕ) :
    jetSeries P f q n=iteratedFDeriv ℝ n (localFieldLift P (descend P f) q) 0 := by
  obtain ⟨z,rfl⟩ := (coveringMap_isOpenQuotient P).surjective q
  rw [jetSeries_cover P f hperiod,localFieldLift_descend_cover P f hperiod,
    iteratedFDeriv_comp_add_left,add_zero]

theorem jetSeries_joint_continuous {K : Type*} [TopologicalSpace K]
    (F : K → LiftTangent → W)
    (hF : ∀ t (c : AddSubgroup.zmultiples P) z, F t (z.1,(c : ℝ)+z.2)=F t z)
    (n : ℕ)
    (hJ : Continuous (fun z : K × LiftTangent => iteratedFDeriv ℝ n (F z.1) z.2)) :
    Continuous (fun z : K × LiftDomain P => jetSeries P (F z.1) z.2 n) :=
  descend_joint_continuous P (fun t => iteratedFDeriv ℝ n (F t)) hJ
    (fun t => fiber_constant_of_deck P _ (iteratedFDeriv_deck P (F t) (hF t) n))

include hperiod in
omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem descend_comp_map (Φ : LiftTangent → LiftTangent) :
    descend P (f ∘ Φ) = descend P f ∘ descendMap P Φ := by
  funext q
  exact (descend_cover P f (fiber_constant_of_deck P f hperiod)
    (Φ (sectionPoint P q))).symm

include hperiod in
theorem jetSeries_comp (Φ : LiftTangent → LiftTangent)
    (hf : ContDiff ℝ ∞ f) (hΦ : ContDiff ℝ ∞ Φ) (q : LiftDomain P) (n : ℕ) :
    jetSeries P (f ∘ Φ) q n =
      (jetSeries P f (descendMap P Φ q)).taylorComp (jetSeries P Φ q) n := by
  have he : jetSeries P f (descendMap P Φ q) = ftaylorSeries ℝ f (Φ (sectionPoint P q)) := by
    funext j
    exact jetSeries_cover P f hperiod j (Φ (sectionPoint P q))
  rw [he]
  exact iteratedFDeriv_comp hf.contDiffAt hΦ.contDiffAt ENat.LEInfty.out

include hperiod in
omit [Fact (0 < P)] [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem comp_deck (Φ : LiftTangent → LiftTangent)
    (hΦ : ∀ (c : AddSubgroup.zmultiples P) z,
      Φ (z.1,(c : ℝ)+z.2)=((Φ z).1,(c : ℝ)+(Φ z).2))
    (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    (f ∘ Φ) (z.1,(c : ℝ)+z.2)=(f ∘ Φ) z := by
  simp only [Function.comp_def,hΦ,hperiod]

include hperiod in
theorem local_jet_comp (Φ : LiftTangent → LiftTangent)
    (hdeck : ∀ (c : AddSubgroup.zmultiples P) z,
      Φ (z.1,(c : ℝ)+z.2)=((Φ z).1,(c : ℝ)+(Φ z).2))
    (hf : ContDiff ℝ ∞ f) (hΦ : ContDiff ℝ ∞ Φ) (q : LiftDomain P) (n : ℕ) :
    iteratedFDeriv ℝ n (localFieldLift P (descend P f ∘ descendMap P Φ) q) 0 =
      (jetSeries P f (descendMap P Φ q)).taylorComp (jetSeries P Φ q) n := by
  rw [← descend_comp_map P f hperiod Φ,
    ← jetSeries_eq_local P (f ∘ Φ) (comp_deck P f hperiod Φ hdeck) q n]
  exact jetSeries_comp P f hperiod Φ hf hΦ q n

end EulerCylinderCoverDescent
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual integration of uniformly L²-bounded parameter families.
The result is proved directly on raw jointly measurable representatives,
without assuming a pre-existing Bochner path in the L² space. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace EulerLpParameterIntegral

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem integral_norm_sq_eq (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = (eLpNorm f 2 μ).toReal^2 := by
  have he := EulerLpBochnerRealization.norm_sq_eq_integral (hf.toLp f)
  rw [Lp.norm_toLp] at he
  apply Eq.trans _ he.symm
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- Bochner Cauchy--Schwarz against the constant function one. -/
theorem norm_integral_sq_le (ν : Measure α) [IsFiniteMeasure ν]
    (f : α → E) (hf : MemLp f 2 ν) :
    ‖∫ s, f s ∂ν‖^2 ≤ ν.real univ*(∫ s, ‖f s‖^2 ∂ν) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hn : MemLp (fun s => ‖f s‖) (ENNReal.ofReal (2 : ℝ)) ν := by simpa using hf.norm
  have ho : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) ν := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Eventually.of_forall (fun s => norm_nonneg (f s)))
    (Eventually.of_forall (fun _ => show (0 : ℝ) ≤ 1 by norm_num)) hn ho
  have hi : (∫ s, ‖f s‖ ∂ν) ≤
      Real.sqrt (∫ s, ‖f s‖^2 ∂ν)*Real.sqrt (ν.real univ) := by
    simpa only [mul_one, Real.rpow_two, Real.one_rpow, integral_const,
      smul_eq_mul, Real.sqrt_eq_rpow, one_pow] using h
  have hb := (norm_integral_le_integral_norm f).trans hi
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simpa only [mul_pow,
    Real.sq_sqrt (integral_nonneg (fun s => sq_nonneg ‖f s‖)),
    Real.sq_sqrt (measureReal_nonneg : 0 ≤ ν.real univ), mul_comm] using hs

/-- The integral of a raw family with uniform L² bound C has L² bound
`measure(parameter space) * C`.  This applies to time integration on a
finite interval and to periodic parameter averaging. -/
theorem integral_memLp_and_bound
    (ν : Measure α) [IsFiniteMeasure ν] (μ : Measure β) [SFinite μ]
    (f : α × β → E) (hf : AEStronglyMeasurable f (ν.prod μ))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ s ∂ν, MemLp (fun x => f (s,x)) 2 μ ∧
      (eLpNorm (fun x => f (s,x)) 2 μ).toReal ≤ C) :
    MemLp (fun x => ∫ s, f (s,x) ∂ν) 2 μ ∧
      (eLpNorm (fun x => ∫ s, f (s,x) ∂ν) 2 μ).toReal ≤ ν.real univ*C := by
  have hsq : AEStronglyMeasurable (fun p => ‖f p‖^2) (ν.prod μ) := hf.norm.pow 2
  have houterBound : ∀ᵐ s ∂ν, (∫ x, ‖f (s,x)‖^2 ∂μ) ≤ C^2 := by
    filter_upwards [hbound] with s hs
    rw [integral_norm_sq_eq μ _ hs.1]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hs.2 2
  have houter : Integrable (fun s => ∫ x, ‖f (s,x)‖^2 ∂μ) ν := by
    apply (integrable_const (C^2)).mono' hsq.integral_prod_right'
    filter_upwards [houterBound] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => sq_nonneg ‖f (s,x)‖))]
    exact hs
  have hprod : Integrable (fun p => ‖f p‖^2) (ν.prod μ) := by
    apply (integrable_prod_iff hsq).2
    constructor
    · filter_upwards [hbound] with s hs
      exact (memLp_two_iff_integrable_sq_norm hs.1.aestronglyMeasurable).1 hs.1
    · simpa only [norm_pow, norm_norm] using houter
  have htime : ∀ᵐ x ∂μ, MemLp (fun s => f (s,x)) 2 ν := by
    filter_upwards [hprod.prod_left_ae, hf.prodMk_right] with x hi hm
    exact (memLp_two_iff_integrable_sq_norm hm).2 hi
  have hg : AEStronglyMeasurable (fun x => ∫ s, f (s,x) ∂ν) μ :=
    hf.prod_swap.integral_prod_right'
  have hdom : ∀ᵐ x ∂μ, ‖∫ s, f (s,x) ∂ν‖^2 ≤
      ν.real univ*(∫ s, ‖f (s,x)‖^2 ∂ν) := by
    filter_upwards [htime] with x hx
    exact norm_integral_sq_le ν _ hx
  have hright : Integrable (fun x => ν.real univ*(∫ s, ‖f (s,x)‖^2 ∂ν)) μ :=
    hprod.integral_prod_right.const_mul _
  have hg2 : Integrable (fun x => ‖∫ s, f (s,x) ∂ν‖^2) μ := by
    apply hright.mono' (hg.norm.pow 2)
    filter_upwards [hdom] with x hx
    simpa only [Pi.pow_apply, norm_pow, norm_norm] using hx
  have hgLp : MemLp (fun x => ∫ s, f (s,x) ∂ν) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hg).2 hg2
  refine ⟨hgLp,?_⟩
  have hfinal : (eLpNorm (fun x => ∫ s, f (s,x) ∂ν) 2 μ).toReal^2 ≤
      (ν.real univ*C)^2 := by
    calc
      _ = ∫ x, ‖∫ s, f (s,x) ∂ν‖^2 ∂μ := (integral_norm_sq_eq μ _ hgLp).symm
      _ ≤ ∫ x, ν.real univ*(∫ s, ‖f (s,x)‖^2 ∂ν) ∂μ := integral_mono_ae hg2 hright hdom
      _ = ν.real univ*(∫ s, ∫ x, ‖f (s,x)‖^2 ∂μ ∂ν) := by
        rw [integral_const_mul]
        exact congrArg (fun r => ν.real univ*r) (integral_integral_swap hprod).symm
      _ ≤ ν.real univ*(∫ _ : α, C^2 ∂ν) :=
        mul_le_mul_of_nonneg_left (integral_mono_ae houter (integrable_const _) houterBound)
          measureReal_nonneg
      _ = _ := by rw [integral_const]; simp only [smul_eq_mul]; ring
  exact (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg measureReal_nonneg hC)).mp hfinal

theorem intervalIntegral_memLp_and_bound
    (T : ℝ) (hT : 0 ≤ T) (μ : Measure β) [SFinite μ]
    (f : ℝ × β → E)
    (hf : AEStronglyMeasurable f ((volume.restrict (Icc 0 T)).prod μ))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ s ∂volume.restrict (Icc 0 T), MemLp (fun x => f (s,x)) 2 μ ∧
      (eLpNorm (fun x => f (s,x)) 2 μ).toReal ≤ C) :
    MemLp (fun x => ∫ s in 0..T, f (s,x)) 2 μ ∧
      (eLpNorm (fun x => ∫ s in 0..T, f (s,x)) 2 μ).toReal ≤ T*C := by
  have he := integral_memLp_and_bound (volume.restrict (Icc 0 T)) μ f hf C hC hbound
  have hfun : (fun x => ∫ s in 0..T, f (s,x)) =
      (fun x => ∫ s in Icc 0 T, f (s,x)) := by
    funext x
    rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
  have hmass : (volume.restrict (Icc 0 T)).real univ = T := by
    simp only [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal hT]
  rw [hmass] at he
  rw [hfun]
  exact he

end EulerLpParameterIntegral
end
end EulerChunkUnit

section EulerChunkUnit

/-! A phase-independent L² trace estimate for actual descended tensors.
One extra angular derivative suffices, and its norm is controlled by
the next actual cover tensor. -/

noncomputable section

namespace EulerCylinderJetGraphTrace

open Set MeasureTheory Filter EulerLiftedGradientSpace EulerCylinderCoverDescent
  EulerMetricTransport EulerTransportDerivatives EulerCylinderGraphTrace
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (f : LiftTangent → W)
  (hperiod : ∀ (c : AddSubgroup.zmultiples P) z, f (z.1,(c : ℝ)+z.2)=f z)

include hperiod in
theorem fieldDerivative_descend (a : LiftTangent) (q : LiftDomain P) :
    fieldDerivative P a (descend P f) q = fderiv ℝ f (sectionPoint P q) a := by
  have he := localFieldLift_descend_cover P f hperiod (sectionPoint P q)
  rw [coveringMap_sectionPoint] at he
  change fderiv ℝ (localFieldLift P (descend P f) q) 0 a = _
  rw [he,fderiv_comp_add_left,add_zero]

include hperiod in
theorem jetSeries_smooth (hf : ContDiff ℝ ∞ f) (n : ℕ) (q : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (fun x => jetSeries P f x n) q) :=
  descend_smooth P (iteratedFDeriv ℝ n f) (iteratedFDeriv_deck P f hperiod n)
    (hf.iteratedFDeriv_right (m := ∞) le_rfl) q

include hperiod in
theorem angularJet_bound (n : ℕ) (q : LiftDomain P) :
    ‖fieldDerivative P (0,1) (fun x => jetSeries P f x n) q‖ ≤ ‖jetSeries P f q (n+1)‖ := by
  change ‖fieldDerivative P (0,1) (descend P (iteratedFDeriv ℝ n f)) q‖ ≤ _
  rw [fieldDerivative_descend P (iteratedFDeriv ℝ n f) (iteratedFDeriv_deck P f hperiod n)]
  change ‖fderiv ℝ (iteratedFDeriv ℝ n f) (sectionPoint P q) (0,1)‖ ≤
    ‖iteratedFDeriv ℝ (n+1) f (sectionPoint P q)‖
  have h := (fderiv ℝ (iteratedFDeriv ℝ n f) (sectionPoint P q)).le_opNorm (0,1)
  simpa only [norm_fderiv_iteratedFDeriv,Prod.norm_def,norm_zero,norm_one,
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1),mul_one] using h

include hperiod in
theorem angularJet_memLp_and_bound (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (hLp : MemLp (fun q => jetSeries P f q (n+1)) 2 (liftMeasure P)) :
    MemLp (fieldDerivative P (0,1) (fun q => jetSeries P f q n)) 2 (liftMeasure P) ∧
      (eLpNorm (fieldDerivative P (0,1) (fun q => jetSeries P f q n)) 2 (liftMeasure P)).toReal ≤
        (eLpNorm (fun q => jetSeries P f q (n+1)) 2 (liftMeasure P)).toReal := by
  have hc := smoothField_continuous P _ (fieldDerivative_smooth P (0,1) _
    (jetSeries_smooth P f hperiod hf n))
  have hb : ∀ᵐ q ∂liftMeasure P,
      ‖fieldDerivative P (0,1) (fun x => jetSeries P f x n) q‖ ≤ ‖jetSeries P f q (n+1)‖ :=
    Eventually.of_forall (angularJet_bound P f hperiod n)
  exact ⟨hLp.of_le hc.aestronglyMeasurable hb,
    ENNReal.toReal_mono hLp.eLpNorm_ne_top (eLpNorm_mono_ae hb)⟩

variable [CompleteSpace W]

theorem graph_norm_bound (g : LiftDomain P → W)
    (hg : ∀ q, ContDiff ℝ ∞ (localFieldLift P g q))
    (hLp : MemLp g 2 (liftMeasure P))
    (hDLp : MemLp (fieldDerivative P (0,1) g) 2 (liftMeasure P))
    (θ : Vector3 → AddCircle P) (hθ : Continuous θ) (C D : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hn : (eLpNorm g 2 (liftMeasure P)).toReal ≤ C)
    (hd : (eLpNorm (fieldDerivative P (0,1) g) 2 (liftMeasure P)).toReal ≤ D) :
    MemLp (fun x => g (x,θ x)) 2 volume ∧
      (eLpNorm (fun x => g (x,θ x)) 2 volume).toReal ≤ Real.sqrt (2/P+2*P)*(C+D) := by
  obtain ⟨hgraph,he⟩ := graph_memLp_and_energy_bound P g hg hLp hDLp θ hθ
  refine ⟨hgraph,?_⟩
  rw [EulerLpParameterIntegral.integral_norm_sq_eq volume _ hgraph,
    EulerLpParameterIntegral.integral_norm_sq_eq (liftMeasure P) _ hLp,
    EulerLpParameterIntegral.integral_norm_sq_eq (liftMeasure P) _ hDLp] at he
  have hP : 0 < P := Fact.out
  have hn' : (eLpNorm g 2 (liftMeasure P)).toReal^2 ≤ (C+D)^2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg (hn.trans (le_add_of_nonneg_right hD)) 2
  have hd' : (eLpNorm (fieldDerivative P (0,1) g) 2 (liftMeasure P)).toReal^2 ≤ (C+D)^2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg (hd.trans (le_add_of_nonneg_left hC)) 2
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hC hD))).mp
  calc
    _ ≤ (2/P)*(eLpNorm g 2 (liftMeasure P)).toReal^2+
        (2*P)*(eLpNorm (fieldDerivative P (0,1) g) 2 (liftMeasure P)).toReal^2 := he
    _ ≤ (2/P)*(C+D)^2+(2*P)*(C+D)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hn' (by positivity))
        (mul_le_mul_of_nonneg_left hd' (by positivity))
    _ = (Real.sqrt (2/P+2*P)*(C+D))^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      ring

include hperiod in
theorem jet_graph_memLp_and_bound (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (hLp : MemLp (fun q => jetSeries P f q n) 2 (liftMeasure P))
    (hLp₁ : MemLp (fun q => jetSeries P f q (n+1)) 2 (liftMeasure P))
    (θ : Vector3 → AddCircle P) (hθ : Continuous θ) (C D : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hn : (eLpNorm (fun q => jetSeries P f q n) 2 (liftMeasure P)).toReal ≤ C)
    (hd : (eLpNorm (fun q => jetSeries P f q (n+1)) 2 (liftMeasure P)).toReal ≤ D) :
    MemLp (fun x => jetSeries P f (x,θ x) n) 2 volume ∧
      (eLpNorm (fun x => jetSeries P f (x,θ x) n) 2 volume).toReal ≤
        Real.sqrt (2/P+2*P)*(C+D) := by
  obtain ⟨hDLp,hDn⟩ := angularJet_memLp_and_bound P f hperiod hf n hLp₁
  exact graph_norm_bound P _ (jetSeries_smooth P f hperiod hf n) hLp hDLp θ hθ C D hC hD hn (hDn.trans hd)

end EulerCylinderJetGraphTrace
end
end EulerChunkUnit


