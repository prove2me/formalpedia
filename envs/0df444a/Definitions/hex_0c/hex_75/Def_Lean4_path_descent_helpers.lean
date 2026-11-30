-- Prove2me | Definitions.hex_0c.hex_75.Def_Lean4_path_descent_helpers
-- name    : Lean4_path_descent_helpers
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:56:37.047236+00:00
-- url     : https://prove2.me/theorems/0c75cab7-e39d-5add-8810-40cb1619ddb4
-- title:
--   path descent helpers
-- statement:
--   Definitions and structural lemmas for path descent helpers, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/path_descent_helpers.lean

import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Definitions.hex_b9.hex_73.Def_Lean4_pushout_alternative
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Definitions.hex_dc.hex_f6.Def_Lean4_morphism_aux
import Theorems.hex_e9.hex_dc.Thm_DiSubtype_dihomSubtype_of_dihom_range_subset
import Theorems.hex_56.hex_d5.Thm_DiSubtype_reparam_subset_of_subset
import Theorems.hex_be.hex_e0.Thm_DiSubtype_subtype_refl
import Theorems.hex_b8.hex_4e.Thm_DiSubtype_subtype_reparam
import Theorems.hex_f5.hex_5e.Thm_DiSubtype_subtype_trans
import Theorems.hex_c6.hex_6a.Thm_DihomToPathDihom_dihom_to_path_dihom_range
import Theorems.hex_a8.hex_84.Thm_Dipath_Dihomotopic_comp_lift
import Theorems.hex_63.hex_99.Thm_Dipath_Dihomotopy_covered_left_of_covered
import Theorems.hex_f1.hex_76.Thm_Dipath_Dihomotopy_covered_right_of_covered
import Theorems.hex_33.hex_d8.Thm_Dipath_Dihomotopy_dihomotopicCovered_exists_of_preDihomotopic
import Theorems.hex_42.hex_39.Thm_Dipath_Dihomotopy_dihomotopicCovered_split
import Theorems.hex_ca.hex_9d.Thm_Dipath_Dihomotopy_range_left_subset
import Theorems.hex_12.hex_32.Thm_Dipath_Dihomotopy_range_right_subset
import Theorems.hex_26.hex_11.Thm_Dipath_cast_apply
import Theorems.hex_1e.hex_df.Thm_Dipath_covered_covered_cast_iff
import Theorems.hex_90.hex_15.Thm_Dipath_covered_covered_of_covered_trans
import Theorems.hex_99.hex_f1.Thm_Dipath_covered_covered_refl
import Theorems.hex_a5.hex_08.Thm_Dipath_covered_covered_reparam_iff
import Theorems.hex_a6.hex_6f.Thm_Dipath_covered_covered_split_path
import Theorems.hex_b7.hex_ef.Thm_Dipath_covered_partwise_covered_partwise_cast_iff
import Theorems.hex_97.hex_aa.Thm_Dipath_covered_partwise_covered_partwise_first_part_d
import Theorems.hex_7c.hex_ac.Thm_Dipath_covered_partwise_covered_partwise_first_part_end_split
import Theorems.hex_7e.hex_0a.Thm_Dipath_covered_partwise_covered_partwise_of_covered
import Theorems.hex_31.hex_59.Thm_Dipath_covered_partwise_covered_partwise_of_equal
import Theorems.hex_f7.hex_b5.Thm_Dipath_covered_partwise_covered_partwise_refine
import Theorems.hex_42.hex_c5.Thm_Dipath_covered_partwise_covered_partwise_second_part_d
import Theorems.hex_6f.hex_f4.Thm_Dipath_covered_partwise_covered_partwise_trans
import Theorems.hex_d3.hex_2f.Thm_Dipath_covered_partwise_covered_second_part_end_split
import Theorems.hex_29.hex_a5.Thm_Dipath_covered_partwise_has_subpaths
import Theorems.hex_f3.hex_c7.Thm_Dipath_dipath_of_directed_map_of_to_dimap
import Theorems.hex_3e.hex_0f.Thm_Dipath_range_reparam
import Theorems.hex_55.hex_e8.Thm_DirectedMap_Dihomotopy_coveredPartwise_first_hpart
import Theorems.hex_90.hex_03.Thm_DirectedMap_Dihomotopy_coveredPartwise_second_hpart
import Theorems.hex_34.hex_b2.Thm_DirectedMap_Dihomotopy_covered_of_coveredPartwise
import Theorems.hex_a8.hex_b1.Thm_DirectedMap_Dihomotopy_path_covered_partiwse_of_dihomotopy_coveredPartwise_left
import Theorems.hex_f1.hex_08.Thm_DirectedMap_Dihomotopy_path_covered_partiwse_of_dihomotopy_coveredPartwise_right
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
import Theorems.hex_0e.hex_82.Thm_FractionEqualities_cancel_common_factor
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_54.hex_7d.Thm_Fraction_ofPos_lt_one
import Theorems.hex_fd.hex_49.Thm_Fraction_ofPos_pos
import Theorems.hex_30.hex_d4.Thm_FundamentalCategory_comp_eq
import Theorems.hex_3a.hex_94.Thm_FundamentalCategory_id_eq_path_refl
import Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
import Theorems.hex_f8.hex_3b.Thm_P2M_SplitProperties_AuxEqualities_h__d78dd5b921d0
import Theorems.hex_b9.hex_b0.Thm_SplitDihomotopy_fph_eval_0
import Theorems.hex_02.hex_45.Thm_SplitDihomotopy_fph_eval_1
import Theorems.hex_8c.hex_23.Thm_SplitDihomotopy_sph_eval_0
import Theorems.hex_9d.hex_a5.Thm_SplitDihomotopy_sph_eval_1
import Theorems.hex_84.hex_69.Thm_SplitDipath_first_trans_second_reparam_eq_self
import Theorems.hex_5e.hex_15.Thm_SplitPath_first_trans_second_reparam_eq_self
import Theorems.hex_8f.hex_f5.Thm_SplitProperties_firstPart_eq_of_point_eq
import Theorems.hex_54.hex_e5.Thm_SplitProperties_firstPart_of_firstPart
import Theorems.hex_be.hex_1a.Thm_SplitProperties_first_part_of_second_part
import Theorems.hex_e0.hex_51.Thm_SplitProperties_first_part_trans
import Theorems.hex_94.hex_e7.Thm_SplitProperties_secondPart_eq_of_point_eq
import Theorems.hex_e1.hex_b7.Thm_SplitProperties_second_part_of_second_part
import Theorems.hex_53.hex_92.Thm_SplitProperties_second_part_trans
import Theorems.hex_e4.hex_bc.Thm_SplitProperties_second_part_trans_eval_at_end
import Theorems.hex_a2.hex_ab.Thm_SplitProperties_trans_first_part
import Theorems.hex_9b.hex_55.Thm_SplitProperties_trans_first_part_of_second_part
import Theorems.hex_de.hex_e6.Thm_SplitProperties_trans_image_inv_eq_first
import Theorems.hex_e6.hex_55.Thm_SplitProperties_trans_second_part_second_part
import Theorems.hex_b1.hex_7c.Thm_eq_of_morphism
import Theorems.hex_56.hex_c6.Thm_map_eq_map_of_eq
import Theorems.hex_6e.hex_5a.Thm_unitIAux_zero_le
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
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped unitInterval Classical FundamentalCategory
attribute [local instance] Dipath.Dihomotopic.setoid
noncomputable section
namespace DirectedVanKampen
open FundamentalCategory DiSubtype CategoryTheory
variable {X : dTopCat.{u}} {X₁ X₂ : Set X}
variable (hX : X₁ ∪ X₂ = Set.univ)
variable (X₁_open : IsOpen X₁) (X₂_open : IsOpen X₂)
local notation "i₁" => dTopCat.DirectedSubsetHom $ Set.inter_subset_left
local notation "i₂" => dTopCat.DirectedSubsetHom $ Set.inter_subset_right
local notation "j₁" => dTopCat.DirectedSubtypeHom X₁
local notation "j₂" => dTopCat.DirectedSubtypeHom X₂
namespace PushoutFunctor
open Dipath Dipath.covered Dipath.covered_partwise
variable {x y : X} {C : CategoryTheory.Cat.{u, u}}
variable (F₁ : (dπₓ (dTopCat.of X₁) ⟶ C)) (F₂ : (dπₓ (dTopCat.of X₂) ⟶ C))
variable (h_comm : (dπₘ (dTopCat.DirectedSubsetHom $ Set.inter_subset_left)) ≫ F₁ =
                  ((dπₘ (dTopCat.DirectedSubsetHom $ Set.inter_subset_right)) ≫ F₂))
section FunctorProps
open CategoryTheory
variable {Y : dTopCat.{u}} {Y₀ : Set Y} {F : dπₓ (dTopCat.of Y₀) ⥤ C}
lemma subset_functor_trans {x y z : Y} {γ₁ : Dipath x y} {γ₂ : Dipath y z} (hγ : range (γ₁.trans γ₂) ⊆ Y₀) :
    (F.map ⟦SubtypeDipath γ₁ (subsets_of_trans_subset hγ).1⟧ ≫ F.map ⟦SubtypeDipath γ₂ (subsets_of_trans_subset hγ).2⟧) =
      F.map ⟦SubtypeDipath (γ₁.trans γ₂) hγ⟧ := by
  rw [←subtype_trans hγ, Dipath.Dihomotopic.comp_lift]
  exact (F.map_comp _ _).symm
lemma subset_functor_reparam {x y : Y} {γ : Dipath x y} (hγ : range γ ⊆ Y₀) {f : D(I, I)} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    F.map ⟦SubtypeDipath (γ.reparam f hf₀ hf₁)
        (show range (γ.reparam f hf₀ hf₁) ⊆ Y₀ by exact (Dipath.range_reparam γ f hf₀ hf₁).symm ▸ hγ)⟧ =
        F.map ⟦SubtypeDipath γ hγ⟧ := by
  congr 1
  rw [subtype_reparam hγ hf₀ hf₁]
  symm
  exact Quotient.eq.mpr (Dipath.Dihomotopic.reparam (SubtypeDipath γ hγ) f hf₀ hf₁)
end FunctorProps
def FunctorOnObj (x : dπₓ X) : C :=
  if hx₁ : x.as ∈ X₁ then
    F₁.toFunctor.obj ⟨x.as, hx₁⟩
  else
    F₂.toFunctor.obj ⟨x.as,
      ((Set.mem_union x.as X₁ X₂).mp (Filter.mem_top.mpr hX x.as)).resolve_left hx₁⟩
local notation "F_obj" => FunctorOnObj hX F₁ F₂
variable {F₁ F₂}
lemma functorOnObj_apply_one (_h_comm : (dπₘ i₁) ≫ F₁ = (dπₘ i₂) ≫ F₂)
    {x : X} (hx : x ∈ X₁) : F₁.toFunctor.obj ⟨x, hx⟩ = F_obj ⟨x⟩ := by
  change F₁.toFunctor.obj ⟨x, hx⟩ =
    (if hx₁ : x ∈ X₁ then F₁.toFunctor.obj ⟨x, hx₁⟩ else _)
  rw [dif_pos hx]
lemma functorOnObj_apply_two (h_comm : (dπₘ i₁) ≫ F₁ = (dπₘ i₂) ≫ F₂)
    {x : X} (hx₂ : x ∈ X₂) : F₂.toFunctor.obj ⟨x, hx₂⟩ = F_obj ⟨x⟩ := by
  by_cases hx₁ : x ∈ X₁
  case pos =>
    have hx₀ : x ∈ X₁ ∩ X₂ := ⟨hx₁, hx₂⟩
    have : F₁.toFunctor.obj ((dπₘ i₁).toFunctor.obj ⟨x, hx₀⟩) = F₂.toFunctor.obj ((dπₘ i₂).toFunctor.obj ⟨x, hx₀⟩) :=
      show ((dπₘ i₁) ≫ F₁).toFunctor.obj ⟨x, hx₀⟩ = ((dπₘ i₂) ≫ F₂).toFunctor.obj ⟨x, hx₀⟩ by rw [h_comm]

    have : F₁.toFunctor.obj ⟨x, hx₁⟩ = F₂.toFunctor.obj (⟨x, hx₂⟩) :=
      calc F₁.toFunctor.obj ⟨x, hx₁⟩
        _ = F₁.toFunctor.obj ((dπₘ i₁).toFunctor.obj ⟨x, hx₀⟩) := rfl
        _ = F₂.toFunctor.obj ((dπₘ i₂).toFunctor.obj ⟨x, hx₀⟩) := this
        _ = F₂.toFunctor.obj (⟨x, hx₂⟩) := rfl

    change F₂.toFunctor.obj ⟨x, hx₂⟩ =
      (if hx : x ∈ X₁ then F₁.toFunctor.obj ⟨x, hx⟩ else _)
    rw [dif_pos hx₁]
    exact this.symm
  case neg =>
    have hx₂' : x ∈ X₂ :=
      ((Set.mem_union x X₁ X₂).mp (Filter.mem_top.mpr hX x)).resolve_left hx₁
    change F₂.toFunctor.obj ⟨x, hx₂⟩ =
      (if hx : x ∈ X₁ then F₁.toFunctor.obj ⟨x, hx⟩ else F₂.toFunctor.obj ⟨x, hx₂'⟩)
    rw [dif_neg hx₁]
def FunctorOnHomOfCoveredAux₁ (h_comm : (dπₘ i₁) ≫ F₁ = (dπₘ i₂) ≫ F₂)
    {γ : Dipath x y} (hγ : range γ ⊆ X₁) :
    F_obj ⟨x⟩ ⟶ F_obj ⟨y⟩ :=
  (eqToHom (functorOnObj_apply_one hX h_comm (source_elt_of_image_subset hγ)).symm) ≫
  (F₁.toFunctor.map ⟦SubtypeDipath γ hγ⟧) ≫
  (eqToHom (functorOnObj_apply_one hX h_comm (target_elt_of_image_subset hγ)))
def FunctorOnHomOfCoveredAux₂ (h_comm : (dπₘ i₁) ≫ F₁ = (dπₘ i₂) ≫ F₂)
    {γ : Dipath x y} (hγ : range γ ⊆ X₂) :
    F_obj ⟨x⟩ ⟶ F_obj ⟨y⟩ :=
  (eqToHom (functorOnObj_apply_two hX h_comm (source_elt_of_image_subset hγ)).symm) ≫
  (F₂.toFunctor.map ⟦SubtypeDipath γ hγ⟧) ≫
  (eqToHom (functorOnObj_apply_two hX h_comm (target_elt_of_image_subset hγ)))
lemma functorOnHomOfCoveredAux₁_trans {x y z : X} {γ₁ : Dipath x y} {γ₂ : Dipath y z} (hγ : range (γ₁.trans γ₂) ⊆ X₁) :
    FunctorOnHomOfCoveredAux₁ hX h_comm hγ =
      FunctorOnHomOfCoveredAux₁ hX h_comm (subsets_of_trans_subset hγ).1
      ≫ FunctorOnHomOfCoveredAux₁ hX h_comm (subsets_of_trans_subset hγ).2 := by
  unfold FunctorOnHomOfCoveredAux₁
  rw [(subset_functor_trans hγ).symm]
  simp
lemma functorOnHomOfCoveredAux₂_trans {x y z : X} {γ₁ : Dipath x y} {γ₂ : Dipath y z} (hγ : range (γ₁.trans γ₂) ⊆ X₂) :
    FunctorOnHomOfCoveredAux₂ hX h_comm hγ =
      FunctorOnHomOfCoveredAux₂ hX h_comm (subsets_of_trans_subset hγ).1
      ≫ FunctorOnHomOfCoveredAux₂ hX h_comm (subsets_of_trans_subset hγ).2 := by
  unfold FunctorOnHomOfCoveredAux₂
  rw [(subset_functor_trans hγ).symm]
  simp
lemma functorOnHomOfCoveredAux₁_reparam {x y : X} {γ : Dipath x y} (hγ : range γ ⊆ X₁)
  {f : D(I, I)} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    FunctorOnHomOfCoveredAux₁ hX h_comm hγ = FunctorOnHomOfCoveredAux₁ hX h_comm (reparam_subset_of_subset hγ hf₀ hf₁) := by
  unfold FunctorOnHomOfCoveredAux₁
  rw [subset_functor_reparam hγ hf₀ hf₁]
lemma functorOnHomOfCoveredAux₂_reparam {x y : X} {γ : Dipath x y} (hγ : range γ ⊆ X₂)
  {f : D(I, I)} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    FunctorOnHomOfCoveredAux₂ hX h_comm hγ = FunctorOnHomOfCoveredAux₂ hX h_comm (reparam_subset_of_subset hγ hf₀ hf₁) := by
  unfold FunctorOnHomOfCoveredAux₂
  rw [subset_functor_reparam hγ hf₀ hf₁]
lemma functorOnHomOfCoveredAux₁_refl {x : X} (hx : x ∈ X₁) :
  FunctorOnHomOfCoveredAux₁ hX h_comm (range_refl_subset_of_mem hx) = 𝟙 (F_obj ⟨x⟩) := by
  unfold FunctorOnHomOfCoveredAux₁
  rw [subtype_refl, ←id_eq_path_refl, F₁.toFunctor.map_id]
  simp
  all_goals exact hx
lemma functorOnHomOfCoveredAux₂_refl {x : X} (hx : x ∈ X₂) :
  FunctorOnHomOfCoveredAux₂ hX h_comm (range_refl_subset_of_mem hx) = 𝟙 (F_obj ⟨x⟩) := by
  unfold FunctorOnHomOfCoveredAux₂
  rw [subtype_refl, ←id_eq_path_refl, F₂.toFunctor.map_id]
  simp
  all_goals exact hx
lemma functorOnHomOfCoveredAux_equal {γ : Dipath x y} (hγ₁ : range γ ⊆ X₁) (hγ₂ : range γ ⊆ X₂) :
    FunctorOnHomOfCoveredAux₁ hX h_comm hγ₁ = FunctorOnHomOfCoveredAux₂ hX h_comm hγ₂ := by
  unfold FunctorOnHomOfCoveredAux₁ FunctorOnHomOfCoveredAux₂
  have hγ₀ : range γ ⊆ X₁ ∩ X₂ := subset_inter hγ₁ hγ₂
  apply (eqToHom_comp_iff _ _ _).mpr
  apply (comp_eqToHom_iff _ _ _).mpr
  simp
  exact map_eq_map_of_eq (congrArg CategoryTheory.Cat.Hom.toFunctor h_comm) ⟦SubtypeDipath γ hγ₀⟧
def FunctorOnHomOfCovered {γ : Dipath x y} (hγ : covered hX γ) :
    F_obj ⟨x⟩ ⟶ F_obj ⟨y⟩ :=
  Or.by_cases hγ
    (fun hγ => FunctorOnHomOfCoveredAux₁ hX h_comm hγ)
    (fun hγ => FunctorOnHomOfCoveredAux₂ hX h_comm hγ)
local notation "F₀" => FunctorOnHomOfCovered hX h_comm
section FunctorOnHomOfCoveredProperties
lemma functorOnHomOfCovered_apply_left {γ : Dipath x y} (hγ : range γ ⊆ X₁) :
    F₀ (Or.inl hγ) = FunctorOnHomOfCoveredAux₁ hX h_comm hγ := dif_pos hγ
lemma functorOnHomOfCovered_apply_right {γ : Dipath x y} (hγ : range γ ⊆ X₂) :
    F₀ (Or.inr hγ) = FunctorOnHomOfCoveredAux₂ hX h_comm hγ := by
  by_cases hγ₁ : range γ ⊆ X₁
  · rw [functorOnHomOfCovered_apply_left hX h_comm hγ₁]
    exact functorOnHomOfCoveredAux_equal hX h_comm hγ₁ hγ
  · apply dif_neg hγ₁
lemma functorOnHomOfCovered_equal {γ₁ γ₂ : Dipath x y} (h : γ₁ = γ₂) (hγ₁ : covered hX γ₁) (hγ₂ : covered hX γ₂) :
    F₀ hγ₁ = F₀ hγ₂ := by subst_vars; rfl
lemma functorOnHomOfCovered_refl : F₀ (covered_refl x hX) = 𝟙 (F_obj ⟨x⟩) := by
  cases ((Set.mem_union x X₁ X₂).mp (Filter.mem_top.mpr hX x))
  case inl hx₁ =>
    rw [←functorOnHomOfCoveredAux₁_refl hX h_comm hx₁]
    exact functorOnHomOfCovered_apply_left hX h_comm (DiSubtype.range_refl_subset_of_mem hx₁)
  case inr hx₂ =>
    rw [←functorOnHomOfCoveredAux₂_refl hX h_comm hx₂]
    exact functorOnHomOfCovered_apply_right hX h_comm (DiSubtype.range_refl_subset_of_mem hx₂)
lemma functorOnHomOfCovered_trans {x y z : X} {γ₁ : Dipath x y} {γ₂ : Dipath y z} (hγ : covered hX (γ₁.trans γ₂)) :
    F₀ hγ = (F₀ (covered_of_covered_trans hγ).1) ≫ (F₀ (covered_of_covered_trans hγ).2) := by
  cases hγ
  case inl hγ => -- γ is covered by X₁
    rw [functorOnHomOfCovered_apply_left _ _ hγ]
    rw [functorOnHomOfCoveredAux₁_trans]
    congr
    · exact (functorOnHomOfCovered_apply_left _ _ _).symm
    · exact (functorOnHomOfCovered_apply_left _ _ _).symm
  case inr hγ => -- γ is covered by X₂
    rw [functorOnHomOfCovered_apply_right _ _ hγ]
    rw [functorOnHomOfCoveredAux₂_trans]
    congr
    exact (functorOnHomOfCovered_apply_right _ _ (subsets_of_trans_subset hγ).1).symm
    exact (functorOnHomOfCovered_apply_right _ _ (subsets_of_trans_subset hγ).2).symm
lemma functorOnHomOfCovered_reparam {x y : X} {γ : Dipath x y} (hγ : covered hX γ)
  {f : D(I, I)} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    F₀ hγ = F₀ ((covered_reparam_iff γ hX f hf₀ hf₁).mp hγ) := by
  cases hγ
  case inl hγ =>
    have : range (γ.reparam f hf₀ hf₁) ⊆ X₁ := by rw [Dipath.range_reparam γ f hf₀ hf₁]; exact hγ
    rw [functorOnHomOfCovered_apply_left]
    rw [functorOnHomOfCoveredAux₁_reparam hX h_comm hγ hf₀ hf₁]
    rw [←functorOnHomOfCovered_apply_left hX h_comm this]
    assumption
  case inr hγ =>
    have : range (γ.reparam f hf₀ hf₁) ⊆ X₂ := by rw [Dipath.range_reparam γ f hf₀ hf₁]; exact hγ
    rw [functorOnHomOfCovered_apply_right]
    rw [functorOnHomOfCoveredAux₂_reparam hX h_comm hγ hf₀ hf₁]
    rw [←functorOnHomOfCovered_apply_right hX h_comm this]
    assumption
lemma functorOnHomOfCovered_cast_left {x y x' : X} {γ : Dipath x y} (hγ : covered hX γ) (hx : x' = x) :
    F₀ ((covered_cast_iff γ hX hx rfl).mp hγ) =
      (eqToHom (show F_obj ⟨x'⟩ = F_obj ⟨x⟩ by rw [hx])) ≫ (F₀ hγ) := by
  subst_vars
  rw [eqToHom_refl, Category.id_comp]
lemma functorOnHomOfCovered_cast_right {x y y' : X} {γ : Dipath x y} (hγ : covered hX γ) (hy : y' = y) :
  F₀ ((covered_cast_iff γ hX rfl hy).mp hγ) =
    (F₀ hγ) ≫ (eqToHom (show F_obj ⟨y⟩ = F_obj ⟨y'⟩ by rw [hy])) := by
  subst_vars
  rw [eqToHom_refl, Category.comp_id]
lemma functorOnHomOfCovered_split_comp {x y : X} {γ : Dipath x y} (hγ : covered hX γ) {T : I} (hT₀ : 0 < T) (hT₁ : T < 1) :
    F₀ hγ = (F₀ (covered_split_path hT₀ hT₁ hγ).1) ≫ (F₀ (covered_split_path hT₀ hT₁ hγ).2) := by
  have : covered hX ((SplitDipath.FirstPart γ T).trans (SplitDipath.SecondPart γ T)) := by
    rw [SplitDipath.first_trans_second_reparam_eq_self γ hT₀ hT₁] at hγ
    exact (covered_reparam_iff _ hX _ _ _).mpr hγ

  rw [←functorOnHomOfCovered_trans hX h_comm this]
  rw [functorOnHomOfCovered_reparam hX h_comm this
      (SplitDipath.trans_reparam_map_zero hT₀ hT₁)
      (SplitDipath.trans_reparam_map_one hT₀ hT₁)]
  congr
  apply SplitDipath.first_trans_second_reparam_eq_self
lemma functorOnHomOfCovered_dihomotopic {x y : X} {γ γ' : Dipath x y} {F : Dihomotopy γ γ'}
  (hF : Dipath.Dihomotopy.covered hX F) :
    F₀ (Dipath.Dihomotopy.covered_left_of_covered hF) = F₀ (Dipath.Dihomotopy.covered_right_of_covered hF) := by
  cases hF
  case inl hF =>
    have hγ := subset_trans (Dipath.Dihomotopy.range_left_subset F) hF
    have hγ' := subset_trans (Dipath.Dihomotopy.range_right_subset F) hF
    rw [functorOnHomOfCovered_equal hX h_comm rfl _ (Or.inl hγ)]
    rw [functorOnHomOfCovered_equal hX h_comm rfl _ (Or.inl hγ')]
    rw [functorOnHomOfCovered_apply_left hX h_comm hγ]
    rw [functorOnHomOfCovered_apply_left hX h_comm hγ']
    unfold FunctorOnHomOfCoveredAux₁
    rw [dihomSubtype_of_dihom_range_subset hγ hγ' hF]
  case inr hF =>
    have hγ := subset_trans (Dipath.Dihomotopy.range_left_subset F) hF
    have hγ' := subset_trans (Dipath.Dihomotopy.range_right_subset F) hF
    rw [functorOnHomOfCovered_equal hX h_comm rfl _ (Or.inr hγ)]
    rw [functorOnHomOfCovered_equal hX h_comm rfl _ (Or.inr hγ')]
    rw [functorOnHomOfCovered_apply_right hX h_comm hγ]
    rw [functorOnHomOfCovered_apply_right hX h_comm hγ']
    unfold FunctorOnHomOfCoveredAux₂
    rw [dihomSubtype_of_dihom_range_subset hγ hγ' hF]
end FunctorOnHomOfCoveredProperties
def FunctorOnHomOfCoveredPartwiseAux {n : ℕ} :
    ∀ (x y : X) (γ : Dipath x y) (_ : covered_partwise hX γ n), F_obj ⟨x⟩ ⟶ F_obj ⟨y⟩ :=
  Nat.recOn n
    (fun _ _ _ hγ => F₀ hγ)
    (fun _ ih _ _ _ hγ => (F₀ hγ.1) ≫ (ih _ _ _ hγ.2))
abbrev FunctorOnHomOfCoveredPartwise {n : ℕ} {x y : X} {γ : Dipath x y} (hγ : covered_partwise hX γ n) :=
  FunctorOnHomOfCoveredPartwiseAux hX h_comm x y γ hγ
local notation "Fₙ" => FunctorOnHomOfCoveredPartwise hX h_comm
lemma functorOnHomOfCoveredPartwise_apply_0 {x y : X} {γ : Dipath x y} (hγ : covered_partwise hX γ 0) :
    Fₙ hγ = F₀ hγ := rfl
lemma functorOnHomOfCoveredPartwise_apply_succ {n : ℕ} {x y : X} {γ : Dipath x y} (hγ : covered_partwise hX γ n.succ) :
    Fₙ hγ = (F₀ hγ.left) ≫ (Fₙ hγ.right) := rfl
lemma functorOnHomOfCoveredPartwise_equal {n : ℕ} {γ₁ γ₂ : Dipath x y} (h : γ₁ = γ₂)
  (hγ₁ : covered_partwise hX γ₁ n) (hγ₂ : covered_partwise hX γ₂ n) :
    Fₙ hγ₁ = Fₙ hγ₂ := by subst_vars; rfl
lemma functorOnHomOfCoveredPartwise_equal' {n m : ℕ} {γ₁ γ₂ : Dipath x y} (h₁ : γ₁ = γ₂)
  (h₂ : n = m) (hγ₁ : covered_partwise hX γ₁ n) (hγ₂ : covered_partwise hX γ₂ m) :
    Fₙ hγ₁ = Fₙ hγ₂ := by subst_vars; rfl
lemma functorOnHomOfCoveredPartwise_cast_params {n m : ℕ} {γ₁ γ₂ : Dipath x y} (h₁ : γ₁ = γ₂)
  (h₂ : n = m) (hγ₁ : covered_partwise hX γ₁ n) :
    Fₙ hγ₁ = Fₙ (covered_partwise_of_equal hX h₁ h₂ hγ₁) := by subst_vars; rfl
lemma functorOnHomOfCoveredPartwise_cast {x y x' y' : X} {n : ℕ} {γ : Dipath x y}
  (hγ : covered_partwise hX γ n) (hx : x' = x) (hy : y' = y) :
    Fₙ ((covered_partwise_cast_iff hX γ hx hy).mp hγ) =
      (eqToHom (by rw [hx])) ≫ (Fₙ hγ) ≫ (eqToHom (by rw [hy])) := by
  subst_vars
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  apply functorOnHomOfCoveredPartwise_equal
  rfl
lemma functorOnHomOfCoveredPartwise_cast_left {x y x' : X} {n : ℕ} {γ : Dipath x y}
  (hγ : covered_partwise hX γ n) (hx : x' = x) :
    Fₙ ((covered_partwise_cast_iff hX γ hx rfl).mp hγ) = (eqToHom (by rw [hx])) ≫ (Fₙ hγ) := by
  subst_vars
  rw [eqToHom_refl, Category.id_comp]
  apply functorOnHomOfCoveredPartwise_equal
  rfl
lemma functorOnHomOfCoveredPartwise_cast_right {x y y' : X} {n : ℕ} {γ : Dipath x y} (hγ : covered_partwise hX γ n) (hy : y' = y) :
    Fₙ ((covered_partwise_cast_iff hX γ rfl hy).mp hγ) = (Fₙ hγ) ≫ (eqToHom (by rw [hy])) := by
  subst_vars
  rw [eqToHom_refl, Category.comp_id]
  apply functorOnHomOfCoveredPartwise_equal
  rfl
lemma functorOnHomOfCoveredPartwise_refine_of_covered (k : ℕ):
  Π {x y : X} {γ : Dipath x y} (hγ : covered hX γ),
    Fₙ (covered_partwise_of_covered 0 hγ) = Fₙ (covered_partwise_of_covered k hγ) := by
  induction k
  case zero =>
    intro x y γ hγ
    rfl
  case succ k ih =>
    intro x y γ hγ
    rw [functorOnHomOfCoveredPartwise_apply_succ hX h_comm (covered_partwise_of_covered k.succ hγ)]
    show (FunctorOnHomOfCovered hX h_comm hγ) = _
    have : 1 < k + 2 := by linarith
    rw [functorOnHomOfCovered_split_comp hX h_comm hγ (Fraction.ofPos_pos (lt_trans zero_lt_one this)) (Fraction.ofPos_lt_one this)]
    congr
    apply ih
    exact (covered_split_path (Fraction.ofPos_pos (lt_trans zero_lt_one this)) (Fraction.ofPos_lt_one this) hγ).2
lemma functorOnHomOfCoveredPartwise_split {n : ℕ} :
    Π {d : ℕ} (hdn : n > d) {x y : X} {γ : Dipath x y} (hγ : covered_partwise hX γ n),
    Fₙ hγ = Fₙ (covered_partwise_first_part_d hX (Nat.succ_lt_succ hdn) hγ) ≫
          Fₙ (covered_partwise_second_part_d hX (Nat.succ_lt_succ hdn) hγ) := by
  induction n
  case zero =>
    intro d hd
    linarith
  case succ n ih_n =>
    intro d hdn
    induction d
    case zero =>
        intro x y γ hγ
        rfl
    case succ d _ =>
      intro x y γ hγ
      rw [functorOnHomOfCoveredPartwise_apply_succ hX h_comm hγ]
      have : n > d := Nat.succ_lt_succ_iff.mp hdn
      rw [ih_n this _]
      rw [functorOnHomOfCoveredPartwise_apply_succ hX h_comm _]
      rw [Category.assoc]
      show F₀ _ ≫ (Fₙ _ ≫ Fₙ _) =  F₀ _ ≫ (Fₙ _ ≫ Fₙ _)
      apply eq_of_morphism
      · apply (comp_eqToHom_iff _ _ _).mp
        rw [←functorOnHomOfCovered_cast_right]
        apply functorOnHomOfCovered_equal
        rw [SplitProperties.firstPart_of_firstPart γ (Nat.succ_lt_succ hdn) (Nat.succ_pos d.succ)]
      · rw [←Category.assoc]
        apply eq_of_morphism
        · apply (comp_eqToHom_iff _ _ _).mp
          apply (eqToHom_comp_iff _ _ _).mp
          rw [←functorOnHomOfCoveredPartwise_cast]
          apply functorOnHomOfCoveredPartwise_equal
          rw [SplitProperties.first_part_of_second_part γ (hdn) (Nat.succ_pos d)]
        · rw [←functorOnHomOfCoveredPartwise_cast_left]
          apply functorOnHomOfCoveredPartwise_equal'
          rw [SplitProperties.second_part_of_second_part γ (Nat.lt_of_succ_lt_succ hdn)]
          rw [Nat.succ_sub_succ]
lemma functorOnHomOfCoveredPartwise_refine_apply (n k : ℕ) {x y : X} {γ : Dipath x y} (hγ : covered_partwise hX γ n.succ) :
    Fₙ (covered_partwise_refine hX n.succ k hγ) =
      (Fₙ $ covered_partwise_of_covered k hγ.left) ≫ (Fₙ $ covered_partwise_refine hX n k hγ.right) := by
  have h₀ : k + 1 < (n+1+1) * (k + 1) := by
    have : n + 1 + 1 > 1 := by linarith
    convert Nat.mul_lt_mul_of_pos_right (this) (Nat.succ_pos k) using 1
    exact (one_mul k.succ).symm

  have h₁ : (n+1+1)*(k+1) - 1 > (k + 1) - 1 := Nat.pred_lt_pred (ne_of_gt (Nat.succ_pos k)) h₀
  have h₂ := FractionEqualities.cancel_common_factor (Nat.succ_pos k) (le_of_lt (Nat.succ_lt_succ h₁))
  rw [functorOnHomOfCoveredPartwise_split hX h_comm h₁ (covered_partwise_refine hX n.succ k hγ)]

  apply eq_of_morphism
  · rw [←functorOnHomOfCoveredPartwise_cast_right hX h_comm _ (congr_arg γ h₂.symm)]
    apply functorOnHomOfCoveredPartwise_equal hX h_comm
    ext t
    rw [Dipath.cast_apply]
    exact SplitProperties.firstPart_eq_of_point_eq _ h₂.symm _
  · rw [←functorOnHomOfCoveredPartwise_cast_left hX h_comm _ (congr_arg γ h₂.symm)]
    apply functorOnHomOfCoveredPartwise_equal' hX h_comm
    ext t
    rw [Dipath.cast_apply]
    exact SplitProperties.secondPart_eq_of_point_eq _ h₂.symm _
    simp
    rw [Nat.succ_mul, Nat.sub_right_comm, Nat.add_sub_cancel]
lemma functorOnHomOfCoveredPartwise_refine {n : ℕ} (k : ℕ) :
    Π {x y : X} {γ : Dipath x y} (hγ_n : covered_partwise hX γ n),
      Fₙ hγ_n = Fₙ (covered_partwise_refine hX n k hγ_n) := by
  induction n
  case zero => apply functorOnHomOfCoveredPartwise_refine_of_covered
  case succ n ih =>
    intros x y γ hγ
    rw [functorOnHomOfCoveredPartwise_refine_apply hX h_comm n k hγ]
    rw [← functorOnHomOfCoveredPartwise_refine_of_covered hX h_comm _ hγ.left]
    rw [functorOnHomOfCoveredPartwise_apply_succ hX h_comm hγ]
    rw [ih hγ.right]
    rfl
lemma functorOnHomOfCoveredPartwise_apply_right_side {x y : X} {γ : Dipath x y} {n : ℕ} (hγ : covered_partwise hX γ n.succ) :
    Fₙ hγ = Fₙ (covered_partwise_first_part_end_split hX hγ) ≫
            F₀ (covered_second_part_end_split hX hγ) := by
  rw [functorOnHomOfCoveredPartwise_split hX h_comm (Nat.lt_succ_self n)]
  rw [functorOnHomOfCoveredPartwise_equal' hX h_comm rfl (Nat.sub_self n.succ)]
  rw [functorOnHomOfCoveredPartwise_apply_0]
lemma functorOnHomOfCoveredPartwise_trans_case_0 {x y z : X} {γ₁ : Dipath x y} {γ₂ : Dipath y z}
  (hγ₁ : covered_partwise hX γ₁ 0) (hγ₂ : covered_partwise hX γ₂ 0) :
    Fₙ (covered_partwise_trans hγ₁ hγ₂) = (Fₙ hγ₁) ≫ (Fₙ hγ₂) := by
  rw [functorOnHomOfCoveredPartwise_apply_0]
  rw [functorOnHomOfCoveredPartwise_apply_0]
  rw [functorOnHomOfCoveredPartwise_apply_succ]
  rw [functorOnHomOfCoveredPartwise_apply_0]
  rw [functorOnHomOfCovered_equal hX h_comm (SplitProperties.first_part_trans γ₁ γ₂) _ ((covered_cast_iff γ₁ hX _ _).mp hγ₁)]
  rw [functorOnHomOfCovered_equal hX h_comm (SplitProperties.second_part_trans γ₁ γ₂) _ ((covered_cast_iff γ₂ hX _ _).mp hγ₂)]
  rw [functorOnHomOfCovered_cast_right hX h_comm hγ₁]
  rw [functorOnHomOfCovered_cast_left hX h_comm hγ₂]
  simp
lemma functorOnHomOfCoveredPartwise_trans {n : ℕ} :
    Π {x y z : X} {γ₁ : Dipath x y} {γ₂ : Dipath y z} (hγ₁ : covered_partwise hX γ₁ n) (hγ₂ : covered_partwise hX γ₂ n),
      Fₙ (covered_partwise_trans hγ₁ hγ₂) = (Fₙ hγ₁) ≫ (Fₙ hγ₂) := by
  induction n
  case zero =>
    intro x y z γ₁ γ₂ hγ₁ hγ₂
    exact functorOnHomOfCoveredPartwise_trans_case_0 hX h_comm hγ₁ hγ₂
  case succ n ih =>
    intros x y z γ₁ γ₂ hγ₁ hγ₂
    rw [functorOnHomOfCoveredPartwise_apply_succ hX h_comm]
    rw [functorOnHomOfCoveredPartwise_apply_succ hX h_comm hγ₁]
    rw [Category.assoc]
    apply eq_of_morphism
    · rw [←functorOnHomOfCovered_cast_right]
      apply functorOnHomOfCovered_equal
      ext t
      rw [Dipath.cast_apply]
      exact SplitProperties.trans_first_part γ₁ γ₂ n.succ t
      exact SplitProperties.trans_image_inv_eq_first γ₁ γ₂ n.succ
    · rw [functorOnHomOfCoveredPartwise_apply_right_side hX h_comm hγ₂]
      rw [functorOnHomOfCoveredPartwise_cast_params hX h_comm rfl (Nat.pred_succ n)]
      rw [←Category.assoc (Fₙ _) _ _]
      rw [←ih _ _]
      have : (n.succ + n.succ).succ - 1 = (n + n).succ.succ := by
        rw [Nat.sub_one]
        rw [Nat.pred_succ (n.succ + n.succ)]
        rw [Nat.succ_add]
        rw [Nat.add_succ]
      rw [functorOnHomOfCoveredPartwise_cast_params hX h_comm rfl this]
      rw [←Category.assoc _ _]
      rw [←functorOnHomOfCoveredPartwise_cast_left]
      rw [functorOnHomOfCoveredPartwise_apply_right_side hX h_comm _]
      apply eq_of_morphism
      · rw [←functorOnHomOfCoveredPartwise_cast_right]
        apply functorOnHomOfCoveredPartwise_equal' hX h_comm _ rfl
        pick_goal 3
        ext t
        rw [Dipath.cast_apply]
        rw [Dipath.cast_apply]
        exact SplitProperties.trans_first_part_of_second_part γ₁ γ₂ n t
        exact SplitProperties.trans_image_inv_eq_first γ₁ γ₂ n.succ
        exact SplitProperties.second_part_trans_eval_at_end γ₁ γ₂ n
      · rw [←functorOnHomOfCovered_cast_left]
        apply functorOnHomOfCovered_equal
        ext t
        rw [Dipath.cast_apply]
        exact SplitProperties.trans_second_part_second_part γ₁ γ₂ n t
        exact SplitProperties.second_part_trans_eval_at_end γ₁ γ₂ n
lemma functorOnHomOfCoveredPartwise_unique {n m : ℕ} {γ : Dipath x y}
  (hγ_n : covered_partwise hX γ n) (hγ_m : covered_partwise hX γ m) :
    Fₙ hγ_n = Fₙ hγ_m := by
  rw [functorOnHomOfCoveredPartwise_refine hX h_comm m hγ_n]
  rw [functorOnHomOfCoveredPartwise_refine hX h_comm n hγ_m]
  congr 2
  exact mul_comm _ _
def FunctorOnHomAux (γ : Dipath x y) : F_obj ⟨x⟩ ⟶ F_obj ⟨y⟩ :=
  Fₙ (Classical.choose_spec (has_subpaths hX X₁_open X₂_open γ))
local notation "Fh_aux" => FunctorOnHomAux hX X₁_open X₂_open h_comm
lemma functorOnHomAux_apply {n : ℕ} {γ : Dipath x y} (hγ : covered_partwise hX γ n) :
    Fh_aux γ = Fₙ hγ := functorOnHomOfCoveredPartwise_unique hX h_comm _ _
lemma functorOnHomAux_refl {x : X} : Fh_aux (Dipath.refl x) = 𝟙 (F_obj ⟨x⟩) := by
  have : covered_partwise hX (Dipath.refl x) 0 := covered_refl x hX
  rw [functorOnHomAux_apply _ _ _ _ this]
  rw [functorOnHomOfCoveredPartwise_apply_0]
  apply functorOnHomOfCovered_refl
lemma functorOnHomAux_cast {x y x' y' : X} (γ : Dipath x y) (hx : x' = x) (hy : y' = y) :
    Fh_aux (γ.cast hx hy) = (eqToHom (by rw [hx])) ≫ Fh_aux γ ≫ (eqToHom (by rw [hy])) := by
  subst_vars
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  apply congr_arg
  ext t
  rfl
lemma functorOnHomAux_trans {x y z : X} (γ₁ : Dipath x y) (γ₂ : Dipath y z) :
    Fh_aux (γ₁.trans γ₂) = Fh_aux γ₁ ≫ Fh_aux γ₂ := by
  cases has_subpaths hX X₁_open X₂_open γ₁
  cases has_subpaths hX X₁_open X₂_open γ₂
  rename_i n hn m hm
  have hn' : covered_partwise hX γ₁ ((n + 1) * (m + 1) - 1) := covered_partwise_refine hX n m hn
  have hm' : covered_partwise hX γ₂ ((n + 1) * (m + 1) - 1) := (mul_comm (m + 1) _) ▸ covered_partwise_refine hX m n hm

  rw [functorOnHomAux_apply hX X₁_open X₂_open h_comm hn']
  rw [functorOnHomAux_apply hX X₁_open X₂_open h_comm hm']
  rw [functorOnHomAux_apply hX X₁_open X₂_open h_comm (covered_partwise_trans hn' hm')]
  rw [functorOnHomOfCoveredPartwise_trans]
lemma functorOnHomAux_split_of_covered_partwise {x y : X} {γ : Dipath x y} {n : ℕ} (hγ : covered_partwise hX γ n.succ) :
    Fh_aux γ =  Fh_aux (SplitDipath.FirstPart γ (Fraction (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le n.succ))))
      ≫ Fh_aux (SplitDipath.SecondPart γ (Fraction (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le n.succ)))) := by
  -- Rewrite L.H.S.
  rw [functorOnHomAux_apply hX _ _ h_comm hγ]
  rw [functorOnHomOfCoveredPartwise_apply_succ hX h_comm hγ]

  --Rewrite R.H.S.
  have : covered_partwise hX (SplitDipath.FirstPart γ _) 0 := hγ.left
  rw [functorOnHomAux_apply hX _ _ h_comm this]
  rw [functorOnHomOfCoveredPartwise_apply_0]
  rw [functorOnHomAux_apply hX _ _ h_comm hγ.right]
lemma functorOnHomAux_of_covered_dihomotopic {x y : X} {γ γ' : Dipath x y} {F : Dihomotopy γ γ'}
  (hF : Dipath.Dihomotopy.covered hX F) :
    Fh_aux γ = Fh_aux γ' := by
  have : covered_partwise hX γ 0 := Dipath.Dihomotopy.covered_left_of_covered hF
  rw [functorOnHomAux_apply _ _ _ _ this]
  rw [functorOnHomOfCoveredPartwise_apply_0]
  have : covered_partwise hX γ' 0 := Dipath.Dihomotopy.covered_right_of_covered hF
  rw [functorOnHomAux_apply _ _ _ _ this]
  rw [functorOnHomOfCoveredPartwise_apply_0]
  exact functorOnHomOfCovered_dihomotopic hX h_comm hF
lemma functorOnHomAux_of_homotopic_dimaps_0 {f g : D(I, X)} {H : DirectedMap.Dihomotopy f g}
  (hcov : DirectedMap.Dihomotopy.coveredPartwise hX H 0 0) :
    Fh_aux (Dipath.of_directedMap f) ≫ Fh_aux (H.eval_at_right 1) =
    Fh_aux (H.eval_at_right 0) ≫ Fh_aux (Dipath.of_directedMap g) := by
  let Γ := DihomToPathDihom.dihom_to_path_dihom H
  have Γ_cov : Dipath.Dihomotopy.covered hX Γ := by
    unfold Dipath.Dihomotopy.covered
    cases DirectedMap.Dihomotopy.covered_of_coveredPartwise hcov
    case inl h =>
      left
      exact subset_trans (DihomToPathDihom.dihom_to_path_dihom_range _) h
    case inr h =>
      right
      exact subset_trans (DihomToPathDihom.dihom_to_path_dihom_range _) h

  calc Fh_aux (Dipath.of_directedMap f) ≫ Fh_aux (H.eval_at_right 1)
    _ = (𝟙 (F_obj ⟨f 0⟩) ≫ Fh_aux (of_directedMap f)) ≫ Fh_aux (H.eval_at_right 1)
          := by rw [Category.id_comp]
    _ = (Fh_aux (Dipath.refl (f 0)) ≫ Fh_aux (of_directedMap f)) ≫ Fh_aux (H.eval_at_right 1)
          := by rw [functorOnHomAux_refl]
    _ = Fh_aux ((Dipath.refl (f 0)).trans (of_directedMap f)) ≫ Fh_aux (H.eval_at_right 1)
          := by rw [functorOnHomAux_trans]
    _ = Fh_aux (((Dipath.refl (f 0)).trans (of_directedMap f)).trans (H.eval_at_right 1))
          := by rw [←functorOnHomAux_trans]
    _ = Fh_aux (((H.eval_at_right 0).trans (of_directedMap g)).trans (refl (g 1)))
          := functorOnHomAux_of_covered_dihomotopic hX X₁_open X₂_open h_comm Γ_cov
    _ = Fh_aux ((H.eval_at_right 0).trans (of_directedMap g)) ≫ Fh_aux (refl (g 1))
          := by rw [functorOnHomAux_trans]
    _ = Fh_aux ((H.eval_at_right 0).trans (of_directedMap g)) ≫ 𝟙 (F_obj ⟨g 1⟩)
          := by rw [functorOnHomAux_refl]
    _ = Fh_aux ((H.eval_at_right 0).trans (of_directedMap g))
          := by rw [Category.comp_id]
    _ = Fh_aux (H.eval_at_right 0) ≫ Fh_aux (Dipath.of_directedMap g)
          := by rw [functorOnHomAux_trans]
lemma functorOnHomAux_of_homotopic_dimaps {m : ℕ} :
    Π  {f g : D(I, X)} {H : DirectedMap.Dihomotopy f g} (_ : DirectedMap.Dihomotopy.coveredPartwise hX H 0 m),
      Fh_aux (Dipath.of_directedMap f) ≫ Fh_aux (H.eval_at_right 1) =
      Fh_aux (H.eval_at_right 0) ≫ Fh_aux (Dipath.of_directedMap g) := by
  induction m
  case zero => exact fun hcov => functorOnHomAux_of_homotopic_dimaps_0 _ _ _ _ hcov

  case succ m ih =>
    intro f g H hcov
    have f_cov : covered_partwise hX (Dipath.of_directedMap f) m.succ :=
      DirectedMap.Dihomotopy.path_covered_partiwse_of_dihomotopy_coveredPartwise_left hcov
    have g_cov : covered_partwise hX (Dipath.of_directedMap g) m.succ :=
      DirectedMap.Dihomotopy.path_covered_partiwse_of_dihomotopy_coveredPartwise_right hcov

    -- Split at 1/(m.succ + 1)
    let T := Fraction (Nat.succ_pos m.succ) (Nat.succ_le_succ (Nat.zero_le m.succ))

    let f₁ := (SplitDipath.FirstPart (Dipath.of_directedMap f) T)
    let f₂ := (SplitDipath.SecondPart (Dipath.of_directedMap f) T)

    let g₁ := (SplitDipath.FirstPart (Dipath.of_directedMap g) T)
    let g₂ := (SplitDipath.SecondPart (Dipath.of_directedMap g) T)

    have h₁ : Fh_aux f₂ ≫ Fh_aux (H.eval_at_right 1) = Fh_aux (H.eval_at_right T) ≫ Fh_aux g₂ := by
      have := ih (DirectedMap.Dihomotopy.coveredPartwise_second_hpart hcov)
      have hT : T = Fraction.ofPos (Nat.succ_pos m.succ) := by
        apply Subtype.ext
        simp [T, Fraction.Fraction_coe, Fraction.ofPos_coe]
      rw [SplitDihomotopy.sph_eval_0] at this
      rw [SplitDihomotopy.sph_eval_1] at this
      rw [Dipath.dipath_of_directed_map_of_to_dimap] at this
      rw [Dipath.dipath_of_directed_map_of_to_dimap] at this
      rw [functorOnHomAux_cast] at this
      rw [functorOnHomAux_cast] at this
      rw [functorOnHomAux_cast] at this
      rw [functorOnHomAux_cast] at this
      simp at this
      have := (eqToHom_comp_iff _ _ _).mp this
      rw [←Category.assoc] at this
      have := (comp_eqToHom_iff _ _ _).mp this
      rw [this]
      cases hT
      simp [T, g₂, Category.assoc]

    have h₂ : Fh_aux f₁ ≫ Fh_aux (H.eval_at_right T) = Fh_aux (H.eval_at_right 0) ≫ Fh_aux g₁ := by
      have := functorOnHomAux_of_homotopic_dimaps_0 hX X₁_open X₂_open h_comm
            (DirectedMap.Dihomotopy.coveredPartwise_first_hpart hcov)
      have hT : T = Fraction.ofPos (Nat.succ_pos m.succ) := by
        apply Subtype.ext
        simp [T, Fraction.Fraction_coe, Fraction.ofPos_coe]
      rw [SplitDihomotopy.fph_eval_0] at this
      rw [SplitDihomotopy.fph_eval_1] at this
      rw [Dipath.dipath_of_directed_map_of_to_dimap] at this
      rw [Dipath.dipath_of_directed_map_of_to_dimap] at this
      rw [functorOnHomAux_cast] at this
      rw [functorOnHomAux_cast] at this
      rw [functorOnHomAux_cast] at this
      rw [functorOnHomAux_cast] at this
      simp at this
      have := (eqToHom_comp_iff _ _ _).mp this
      rw [←Category.assoc] at this
      have := (comp_eqToHom_iff _ _ _).mp this
      rw [this]
      cases hT
      simp [T, g₁, Category.assoc]

    calc Fh_aux (Dipath.of_directedMap f) ≫ Fh_aux (H.eval_at_right 1)
      _ = (Fh_aux f₁ ≫ Fh_aux f₂) ≫ Fh_aux (H.eval_at_right 1)
            := by rw [functorOnHomAux_split_of_covered_partwise _ _ _ _ f_cov]
      _ = Fh_aux f₁ ≫ (Fh_aux f₂ ≫ Fh_aux (H.eval_at_right 1))
            := by rw [Category.assoc]
      _ = Fh_aux f₁ ≫ (Fh_aux (H.eval_at_right T) ≫ Fh_aux g₂)
            := by rw [h₁]
      _ = (Fh_aux f₁ ≫ Fh_aux (H.eval_at_right T)) ≫ Fh_aux g₂
            := by rw [Category.assoc]
      _ = (Fh_aux (H.eval_at_right 0) ≫ Fh_aux g₁) ≫ Fh_aux g₂
            := by rw [h₂]
      _ = Fh_aux (H.eval_at_right 0) ≫ (Fh_aux g₁ ≫ Fh_aux g₂)
            := by rw [Category.assoc]
      _ = Fh_aux (H.eval_at_right 0) ≫ Fh_aux (Dipath.of_directedMap g)
            := by rw [functorOnHomAux_split_of_covered_partwise _ _ _ _ g_cov]
lemma functorOnHomAux_of_covered_dihomotopic_zero_m {m : ℕ} {x y : X} {γ γ' : Dipath x y}
  (h : Dipath.Dihomotopy.dihomotopicCovered hX γ γ' 0 m) :
    Fh_aux γ = Fh_aux γ' := by
  cases h
  rename_i G HG
  have h₁ : Fh_aux ((G.eval_at_right 0)) = (eqToHom (by simp)) ≫
            (𝟙 (F_obj ⟨x⟩)) ≫ (eqToHom (by simp)) := by
    have : G.eval_at_right 0 = (Dipath.refl x).cast γ.source γ'.source := by
      ext t
      show G (t, 0) = x
      simp
    rw [this]
    rw [functorOnHomAux_cast]
    rw [functorOnHomAux_refl]

  have h₂ : Fh_aux ((G.eval_at_right 1)) = (eqToHom (by simp)) ≫
            (𝟙 (F_obj ⟨y⟩)) ≫ (eqToHom (by simp)) := by
    have : G.eval_at_right 1 = (Dipath.refl y).cast γ.target γ'.target := by
      ext t
      show G (t, 1) = y
      simp
    rw [this]
    rw [functorOnHomAux_cast]
    rw [functorOnHomAux_refl]

  have := functorOnHomAux_of_homotopic_dimaps hX X₁_open X₂_open h_comm HG
  rw [h₁, h₂] at this
  rw [Dipath.dipath_of_directed_map_of_to_dimap] at this
  rw [Dipath.dipath_of_directed_map_of_to_dimap] at this
  rw [functorOnHomAux_cast] at this
  rw [functorOnHomAux_cast] at this
  simp at this
  have := (comp_eqToHom_iff _ _ _).mp ((eqToHom_comp_iff _ _ _).mp this)
  simp at this
  exact this
lemma functorOnHomAux_of_partwise_covered_dihomotopic :
    Π {n m : ℕ} {x y : X} {γ γ' : Dipath x y} (_ : Dipath.Dihomotopy.dihomotopicCovered hX γ γ' n m),
    Fh_aux γ = Fh_aux γ' := by
  intro n m
  induction n
  case zero =>
    intro x y γ γ' h
    exact functorOnHomAux_of_covered_dihomotopic_zero_m hX X₁_open X₂_open h_comm h
  case succ n ih =>
    rintro x y γ γ' ⟨F, hF⟩
    have ⟨h₁, h₂⟩ := Dipath.Dihomotopy.dihomotopicCovered_split hX hF
    rw [functorOnHomAux_of_covered_dihomotopic_zero_m hX X₁_open X₂_open h_comm h₁]
    exact ih h₂
lemma functorOnHomAux_of_pre_dihomotopic {γ γ' : Dipath x y} (h : γ.PreDihomotopic γ') :
    Fh_aux γ = Fh_aux γ' := by
  rcases Dipath.Dihomotopy.dihomotopicCovered_exists_of_preDihomotopic hX h X₁_open X₂_open with ⟨n, m, h⟩
  exact functorOnHomAux_of_partwise_covered_dihomotopic hX X₁_open X₂_open h_comm h
lemma functorOnHomAux_of_dihomotopic (γ γ' : Dipath x y) (h : γ.Dihomotopic γ') :
    Fh_aux γ = Fh_aux γ' :=
  Relation.EqvGen.rec
    (fun _ _ h => functorOnHomAux_of_pre_dihomotopic _ _ _ _ h)
    (fun _ => rfl)
    (fun _ _ _ h => h.symm)
    (fun _ _ _ _ _ h₁ h₂ => Eq.trans h₁ h₂)
  h
def FunctorOnHom {x y : dπₓ X} (γ : x ⟶ y) : F_obj x ⟶ F_obj y :=
 Quotient.liftOn γ Fh_aux (functorOnHomAux_of_dihomotopic hX X₁_open X₂_open h_comm)
local notation "F_hom" => FunctorOnHom hX X₁_open X₂_open h_comm
lemma functorOnHom_apply (γ : Dipath x y) :
  F_hom ⟦γ⟧ = Fh_aux γ := rfl
lemma functorOnHom_trans {x y z : X} (γ₁ : Dipath x y) (γ₂ : Dipath y z) :
    F_hom ⟦γ₁.trans γ₂⟧ = F_hom ⟦γ₁⟧ ≫ F_hom ⟦γ₂⟧ := by
  repeat { rw [functorOnHom_apply] }
  exact functorOnHomAux_trans hX X₁_open X₂_open h_comm γ₁ γ₂
lemma functorOnHom_id (x : dπₓ X) : F_hom (𝟙 x) = 𝟙 (F_obj x) := by
  rw [id_eq_path_refl]
  rw [functorOnHom_apply]
  apply functorOnHomAux_refl
lemma functorOnHom_comp_path {x y z  : X} (γ₁ : Dipath x y) (γ₂ : Dipath y z) :
    F_hom (⟦γ₁⟧ ≫ ⟦γ₂⟧) = F_hom ⟦γ₁⟧ ≫ F_hom ⟦γ₂⟧ := by
  rw [functorOnHom_apply]
  rw [functorOnHom_apply]
  rw [comp_eq]
  rw [←Dipath.Dihomotopic.comp_lift]
  exact functorOnHom_trans hX X₁_open X₂_open h_comm γ₁ γ₂
lemma functorOnHom_comp {x y z  : dπₓ X} (γ₁ : x ⟶ y) (γ₂ : y ⟶ z) :
    F_hom (γ₁ ≫ γ₂) = F_hom γ₁ ≫ F_hom γ₂ := by
  have := functorOnHom_comp_path hX X₁_open X₂_open h_comm (γ₁.out) (γ₂.out)
  rw [Quotient.out_eq] at this
  rw [Quotient.out_eq] at this
  exact this
def Functor : (dπₓ X) ⟶ C where
  toFunctor := {
    obj := F_obj
    map γ := F_hom γ
    map_id x := functorOnHom_id hX X₁_open X₂_open h_comm x
    map_comp γ₁ γ₂ := functorOnHom_comp hX X₁_open X₂_open h_comm γ₁ γ₂
  }
local notation "F" => Functor hX X₁_open X₂_open h_comm
lemma functorObj_def {x : dπₓ X} : (F).toFunctor.obj x = F_obj x := rfl
lemma functor_comp_left_object (x : X₁) : (F).toFunctor.obj ((dπₘ j₁).toFunctor.obj ⟨x⟩) = F₁.toFunctor.obj ⟨x⟩ := by
  show F_obj ⟨j₁ _⟩ = _
  rw [←functorOnObj_apply_one hX h_comm]
  congr 1
  change (x : X) ∈ X₁
  exact x.property
lemma functor_comp_right_object (x : X₂) : (F).toFunctor.obj ((dπₘ j₂).toFunctor.obj ⟨x⟩) = F₂.toFunctor.obj ⟨x⟩ := by
  show F_obj ⟨j₂ _⟩ = _
  rw [←functorOnObj_apply_two hX h_comm]
  congr 1
  change (x : X) ∈ X₂
  exact x.property
lemma functor_uniq_aux_obj (F' : (dπₓ X) ⟶ C) (h₁ : (dπₘ j₁) ≫ F' = F₁) (h₂ : (dπₘ j₂) ≫ F' = F₂) (x : X) :
    F'.toFunctor.obj ⟨x⟩ = (F).toFunctor.obj ⟨x⟩ := by
  rw [functorObj_def]
  cases ((Set.mem_union x X₁ X₂).mp (Filter.mem_top.mpr hX x))
  case inl hx₁ =>
    rw [←functorOnObj_apply_one hX h_comm hx₁]
    rw [obj_eq_obj_of_eq (congrArg CategoryTheory.Cat.Hom.toFunctor h₁.symm)]
    show F'.toFunctor.obj _ = F'.toFunctor.obj _
    apply congrArg
    rfl
  case inr hx₂ =>
    rw [←functorOnObj_apply_two hX h_comm hx₂]
    rw [obj_eq_obj_of_eq (congrArg CategoryTheory.Cat.Hom.toFunctor h₂.symm)]
    show F'.toFunctor.obj _ = F'.toFunctor.obj _
    apply congrArg
    rfl
end PushoutFunctor
end DirectedVanKampen


