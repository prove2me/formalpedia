-- Prove2me | solution 1 for LateralTheory.E.SheafPushoutSquare.LeafSheafPush_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:56:51.312673+00:00
-- url     : https://prove2.me/submissions/5754fb53-060d-44d5-8a5f-c81e876137b4

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_5d.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_SheafPushoutSquare
import Theorems.hex_20.hex_96.Thm_LateralTheory_E_SheafPushoutSquare_pushout_elem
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.SheafPushoutSquare
namespace LateralTheory.E.SheafPushoutSquare
theorem _root_.solution : LeafSheafPush := by
  intro R _ MA MB MC MD a b c d w hon hker
  let φ := pushout.desc c d w
  have hinl : ∀ T x, (φ.app T).hom (((pushout.inl a b).app T).hom x) = (c.app T).hom x := fun T x => by
    change ((pushout.inl a b ≫ φ).app T).hom x = _
    rw [pushout.inl_desc]
  have hinr : ∀ T y, (φ.app T).hom (((pushout.inr a b).app T).hom y) = (d.app T).hom y := fun T y => by
    change ((pushout.inr a b ≫ φ).app T).hom y = _
    rw [pushout.inr_desc]
  have hs : Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} φ := by
    constructor
    intro T z
    obtain ⟨S, hS, hP⟩ := hon T z
    refine Scheme.etaleTopology.superset_covering ?_ hS
    intro V k hk
    obtain ⟨x, y, hxy⟩ := hP V k hk
    refine ⟨((pushout.inl a b).app _).hom x + ((pushout.inr a b).app _).hom y, ?_⟩
    change (φ.app _).hom _ = _
    rw [map_add, hinl, hinr]
    exact hxy
  have hi : Presheaf.IsLocallyInjective Scheme.etaleTopology.{0} φ := by
    constructor
    intro T u v huv
    obtain ⟨x, y, hxy⟩ := pushout_elem a b T (u - v)
    have h0 : (c.app T).hom x + (d.app T).hom y = 0 := by
      rw [← hinl, ← hinr, ← map_add, hxy, map_sub]
      exact sub_eq_zero.2 huv
    obtain ⟨S, hS, hP⟩ := hker T.unop x y h0
    refine Scheme.etaleTopology.superset_covering ?_ hS
    intro V k hk
    obtain ⟨w', hw1, hw2⟩ := hP V k hk
    change ((pushout a b).map k.op).hom u = ((pushout a b).map k.op).hom v
    rw [← sub_eq_zero, ← map_sub, ← hxy, map_add]
    have n1 : ((pushout a b).map k.op).hom (((pushout.inl a b).app T).hom x) =
        ((pushout.inl a b).app _).hom ((MB.map k.op).hom x) := by
      change ((pushout.inl a b).app T ≫ (pushout a b).map k.op).hom x = _
      rw [← NatTrans.naturality]; rfl
    have n2 : ((pushout a b).map k.op).hom (((pushout.inr a b).app T).hom y) =
        ((pushout.inr a b).app _).hom ((MC.map k.op).hom y) := by
      change ((pushout.inr a b).app T ≫ (pushout a b).map k.op).hom y = _
      rw [← NatTrans.naturality]; rfl
    have hc : ((pushout.inl a b).app (op V)).hom ((a.app (op V)).hom w') =
        ((pushout.inr a b).app (op V)).hom ((b.app (op V)).hom w') := by
      change ((a ≫ pushout.inl a b).app (op V)).hom w' = ((b ≫ pushout.inr a b).app (op V)).hom w'
      rw [pushout.condition]
    have hy : (MC.map k.op).hom y = -(b.app (op V)).hom w' := by rw [hw2, neg_neg]
    rw [n1, n2, ← hw1, hy, map_neg, hc, add_neg_cancel]
  have : EssentiallySmall.{1} Scheme.{0} := inferInstance
  have hW : Scheme.etaleTopology.{0}.W φ := Scheme.etaleTopology.W_of_isLocallyBijective φ
  have hiso : IsIso ((presheafToSheaf Scheme.etaleTopology.{0} _).map φ) := (GrothendieckTopology.W_iff _ φ).1 hW
  have h := (IsPushout.of_hasPushout a b).map (presheafToSheaf Scheme.etaleTopology.{0} (ModuleCat.{1} (ULift.{1} R)))
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso ((presheafToSheaf _ _).map φ)) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp only [asIso_hom, Iso.refl_hom, Category.id_comp, ← Functor.map_comp, φ, pushout.inl_desc]
  · simp only [asIso_hom, Iso.refl_hom, Category.id_comp, ← Functor.map_comp, φ, pushout.inr_desc]
end LateralTheory.E.SheafPushoutSquare
