-- Prove2me | Definitions.hex_17.hex_a7.Def_Lean4_dipath_subtype
-- name    : Lean4_dipath_subtype
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:31:17.298105+00:00
-- url     : https://prove2.me/theorems/17a730b5-fe01-5730-b9c0-87237f7f46d0
-- title:
--   dipath subtype
-- statement:
--   Definitions and structural lemmas for dipath subtype, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dipath_subtype.lean

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Theorems.hex_fc.hex_22.Thm_Dipath_trans_range
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe


set_option autoImplicit true
open Set
open scoped FundamentalCategory unitInterval
attribute [local instance] Dipath.Dihomotopic.setoid
namespace DiSubtype
variable {X : dTopCat} {X₀ : Set X}
lemma subtypeHom_eq_coe (x : X₀) : (dTopCat.DirectedSubtypeHom X₀) x = (x : X) := rfl
lemma range_dipath_map_inclusion {x y : X₀} (γ : Dipath x y) : range (γ.map (DirectedSubtypeInclusion X₀)) ⊆ X₀ := by
  rintro z ⟨t, ht⟩
  rw [←ht]
  show (dTopCat.DirectedSubtypeHom X₀) (γ t) ∈ X₀
  rw [subtypeHom_eq_coe]
  exact Subtype.mem (γ t)
variable {x y z : X}
lemma source_elt_of_image_subset {γ : Dipath x y} (hγ : range γ ⊆ X₀) : x ∈ X₀ := γ.source ▸ (hγ (mem_range_self 0))
lemma target_elt_of_image_subset {γ : Dipath x y} (hγ : range γ ⊆ X₀) : y ∈ X₀ := γ.target ▸ (hγ (mem_range_self 1))
def SubtypePath {γ : Dipath x y} (hγ : range γ ⊆ X₀) :
    Path (⟨x, source_elt_of_image_subset hγ⟩ : X₀) ⟨y, target_elt_of_image_subset hγ⟩ where
  toFun := fun t => ⟨γ t, hγ (mem_range_self t)⟩
  continuous_toFun := Continuous.subtype_mk γ.continuous (fun t => hγ (mem_range_self t))
  source' := by simp
  target' := by simp
def SubtypeDipath (γ : Dipath x y) (hγ : range γ ⊆ X₀) :
    Dipath (⟨x, source_elt_of_image_subset hγ⟩ : X₀) ⟨y, target_elt_of_image_subset hγ⟩ where
  toPath := SubtypePath hγ
  dipath_toPath := γ.dipath_toPath
lemma range_refl_subset_of_mem {x : X} (hx : x ∈ X₀) : range (Dipath.refl x) ⊆ X₀ := by
  rw [Dipath.refl_range]
  exact singleton_subset_iff.mpr hx
lemma subsets_of_trans_subset {γ₁ : Dipath x y} {γ₂ : Dipath y z} (hγ : range (γ₁.trans γ₂) ⊆ X₀) :
    range γ₁ ⊆ X₀ ∧ range γ₂ ⊆ X₀ := by
  rw [Dipath.trans_range] at hγ
  exact ⟨subset_trans subset_union_left hγ, subset_trans subset_union_right hγ⟩
def DihomotopyOfSubtype {γ γ' : Dipath x y} (hγ : range γ ⊆ X₀) (hγ' : range γ' ⊆ X₀)
  {F : Dipath.Dihomotopy γ γ'} (hF : range F ⊆ X₀) :
    Dipath.Dihomotopy (SubtypeDipath γ hγ) (SubtypeDipath γ' hγ') where
  toFun := fun t => ⟨F t, hF (mem_range_self t)⟩
  directed_toFun := fun a b p hp => F.directed_toFun _ hp
  map_zero_left := fun t => by simp; rfl
  map_one_left := fun t => by simp; rfl
  prop' := fun t p hp => by
    have := F.prop' t p hp
    ext
    show _ = (γ.toDirectedMap) p
    rw [←this]
    rfl
end DiSubtype


