-- Prove2me | solution 1 for LateralTheory.E.PullMonoPf.lanMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:59:44.632134+00:00
-- url     : https://prove2.me/submissions/25f7c856-3ea6-4b80-ab33-409b23d703d9

import Definitions.hex_d6.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices_LocSliceOf
import Definitions.hex_f7.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_PullMonoPf
import Theorems.hex_47.hex_b9.Thm_LateralTheory_E_PullMonoPf_colimMono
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
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.PullMonoPf
universe u
variable {X : Scheme.{0}} (V : Scheme.{0})
namespace LateralTheory.E.PullMonoPf
theorem _root_.solution (R : Type) [CommRing R] (X : Scheme.{0}) :
    ((Over.forget X).op.lan : ((Over X)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) ⥤ _).PreservesMonomorphisms where
  preserves {F F'} f _ := by
    rw [NatTrans.mono_iff_mono_app]; intro V
    have key : ((Over.forget X).op.lan.map f).app V ≫ ((Over.forget X).op.leftKanExtensionObjIsoColimit F' V).hom =
        ((Over.forget X).op.leftKanExtensionObjIsoColimit F V).hom ≫
          colimMap (Functor.whiskerLeft (CostructuredArrow.proj (Over.forget X).op V) f) := by
      refine (Iso.inv_comp_eq _).mp ?_
      apply colimit.hom_ext; intro j
      erw [Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc, ι_colimMap]
      have hn := ((Over.forget X).op.lan.map f).naturality j.hom
      have hu := congrArg (fun t => t.app j.left) ((Over.forget X).op.lanUnit.naturality f)
      dsimp [Functor.lanUnit] at hu hn
      have hu' : ((Over.forget X).op.leftKanExtensionUnit F).app j.left ≫
          ((Over.forget X).op.lan.map f).app ((Over.forget X).op.obj j.left) =
          f.app j.left ≫ ((Over.forget X).op.leftKanExtensionUnit F').app j.left := hu.symm
      erw [reassoc_of% hn]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hu')).trans ((Category.assoc _ _ _).trans
        (congrArg (f.app j.left ≫ ·) (Functor.ι_leftKanExtensionObjIsoColimit_hom (Over.forget X).op F' V j)))
    have hm : Mono (colimMap (Functor.whiskerLeft (CostructuredArrow.proj (Over.forget X).op V) f)) := by
      have : Mono (Functor.whiskerLeft (CostructuredArrow.proj (Over.forget X).op V) f) := by
        rw [NatTrans.mono_iff_mono_app]; intro k; dsimp; infer_instance
      exact colimMono (X := X) V.unop _
    have : Mono (((Over.forget X).op.lan.map f).app V ≫ ((Over.forget X).op.leftKanExtensionObjIsoColimit F' V).hom) := by
      rw [key]
      constructor; intro Z a b h
      have h2 : a ≫ ((Over.forget X).op.leftKanExtensionObjIsoColimit F V).hom =
          b ≫ ((Over.forget X).op.leftKanExtensionObjIsoColimit F V).hom :=
        hm.right_cancellation _ _ ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm))
      have h3 := congrArg (· ≫ ((Over.forget X).op.leftKanExtensionObjIsoColimit F V).inv) h2
      have hc : ∀ c : Z ⟶ _, (c ≫ ((Over.forget X).op.leftKanExtensionObjIsoColimit F V).hom) ≫
          ((Over.forget X).op.leftKanExtensionObjIsoColimit F V).inv = c := fun c =>
        (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id c))
      exact (hc a).symm.trans (h3.trans (hc b))
    exact mono_of_mono _ ((Over.forget X).op.leftKanExtensionObjIsoColimit F' V).hom
end LateralTheory.E.PullMonoPf
