-- Prove2me | Definitions.hex_2a.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices
-- name    : Development_EtaleCohomology_EtaleSheaves_LocalSlices
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:35.328165+00:00
-- url     : https://prove2.me/theorems/2adeada7-5461-5e7d-ba78-3ae76c5f4dfa
-- title:
--   Local Slices
-- statement:
--   Definitions and structural lemmas for Local Slices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalSlices.lean

import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 HomologicalComplex
namespace LateralTheory.E.LocSlicePf
section Gen
variable {C D : Type*} [Category* C] [Category* D]
section Ext
variable [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D] [HasZeroObject D]
  (G : C ⥤ D) [G.PreservesZeroMorphisms] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c) (e : c.Embedding c')
def mX : (o : Option ι) → G.obj (extend.X K o) ≅ extend.X ((G.mapHomologicalComplex c).obj K) o
  | some _ => Iso.refl _
  | none => IsZero.iso (G.map_isZero (extend.isZero_X K rfl)) (extend.isZero_X _ rfl)
def extIso : (G.mapHomologicalComplex c').obj (K.extend e) ≅ ((G.mapHomologicalComplex c).obj K).extend e :=
  Hom.isoOfComponents (fun i' => mX G K (e.r i')) (by
    intro i' j' _
    change (mX G K (e.r i')).hom ≫ extend.d _ (e.r i') (e.r j') = G.map (extend.d K (e.r i') (e.r j')) ≫ (mX G K (e.r j')).hom
    generalize e.r i' = a
    generalize e.r j' = b
    cases a <;> cases b
    · simp [extend.d]
    · simp [extend.d]
    · simp [extend.d]
    · exact (Category.id_comp _).trans (Category.comp_id _).symm)
end Ext
def hExt [Preadditive C] [HasZeroObject C] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {K L : HomologicalComplex C c} (h : HomotopyEquiv K L) (e : c.Embedding c') [e.IsRelIff] :
    HomotopyEquiv (K.extend e) (L.extend e) where
  hom := extendMap h.hom e
  inv := extendMap h.inv e
  homotopyHomInvId := by simpa [← extendMap_comp, extendMap_id] using h.homotopyHomInvId.extend e
  homotopyInvHomId := by simpa [← extendMap_comp, extendMap_id] using h.homotopyInvHomId.extend e
section Ab
variable [Abelian C] [Abelian D]
def hEq {X Y : D} (e : X ≅ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    HomotopyEquiv I.cocomplex J.cocomplex where
  hom := InjectiveResolution.desc e.hom J I
  inv := InjectiveResolution.desc e.inv I J
  homotopyHomInvId := (InjectiveResolution.descCompHomotopy e.hom e.inv I J I).symm.trans (by
    simpa using InjectiveResolution.descIdHomotopy _ I)
  homotopyInvHomId := (InjectiveResolution.descCompHomotopy e.inv e.hom J I J).symm.trans (by
    simpa using InjectiveResolution.descIdHomotopy _ J)
def mapInj (P : C ⥤ D) [P.Additive] [P.PreservesInjectiveObjects] [P.PreservesHomology] {Z : C}
    (I : InjectiveResolution Z) : InjectiveResolution (P.obj Z) where
  cocomplex := (P.mapHomologicalComplex _).obj I.cocomplex
  injective n := P.injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex P _ _).inv.app _ ≫ (P.mapHomologicalComplex _).map I.ι
  quasiIso := inferInstance
end Ab
end Gen
variable (R : Type) [CommRing R] (X : Scheme.{0})
instance : HasSheafify (Scheme.etaleTopology.{0}.over X) (ModuleCat.{1} (ULift.{1} R)) := by
  have : EssentiallySmall.{1} (Over X) := inferInstance
  infer_instance
instance : (Scheme.etaleTopology.{0}.overPullback (ModuleCat.{1} (ULift.{1} R)) X).Additive where
  map_add := rfl
instance : PreservesFiniteColimits (Scheme.etaleTopology.{0}.overPullback (ModuleCat.{1} (ULift.{1} R)) X) := by
  have := ((Over.forget X).sheafAdjunctionCocontinuous (ModuleCat.{1} (ULift.{1} R))
    (Scheme.etaleTopology.{0}.over X) Scheme.etaleTopology.{0}).leftAdjoint_preservesColimits
  infer_instance
def InjOver : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}),
  (Scheme.etaleTopology.{0}.overPullback (ModuleCat.{1} (ULift.{1} R)) X).PreservesInjectiveObjects
end LateralTheory.E.LocSlicePf


