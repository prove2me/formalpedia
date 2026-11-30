-- Prove2me | solution 1 for GroundTheory.GroupCoh.tateAcyclic_cohTrivial_of_isZero_of_isZero_of_noTorsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T08:00:56.703276+00:00
-- url     : https://prove2.me/submissions/ae3a9453-cbfd-45a6-bd7d-f4847ff257d3

import Mathlib
import Definitions.hex_4e.hex_24.Def_GroundTheory_TateCohomology_PGroupCohTrivialInt
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
import Theorems.hex_5c.hex_e9.Thm_GroundTheory_GroupCoh_hom_nsmul_apply
import Theorems.hex_39.hex_c1.Thm_GroundTheory_GroupCoh_tateAcyclic_of_shortExact_of_comp_eq_nsmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_b7.hex_4a.Thm_GroundTheory_GroupCoh_nsmul_id_hom_apply
import Theorems.hex_c5.hex_bc.Thm_GroundTheory_GroupCoh_tateAcyclic_cohTrivial_of_isZero_of_nsmul_eq_zero
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
namespace GroundTheory.GroupCoh
theorem _root_.solution (hG : IsPGroup p G)
    (A : Rep ℤ G) (hA : ∀ x : A, p • x = 0 → x = 0) (q : ℤ)
    (h₁ : IsZero (tateCohomology A q)) (h₂ : IsZero (tateCohomology A (q + 1))) :
    TateAcyclic A ∧ CohTrivial A := by
  let f : A ⟶ A := p • 𝟙 A
  have hf : Function.Injective f.hom := fun a b hab => by
    have h : p • (a - b) = 0 := by
      rw [smul_sub, sub_eq_zero]
      simpa [f, nsmul_id_hom_apply] using hab
    exact sub_eq_zero.mp (hA _ h)
  have : Mono f := (Rep.mono_iff_injective f).2 hf
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
      mono_f := inferInstanceAs (Mono f)
      epi_g := coequalizer.π_epi }
  have hC : IsZero (tateCohomology S.X₃ q) :=
    (TateCohomology.exact₃ hS q).isZero_X₂ (h₁.eq_of_src _ _) (h₂.eq_of_tgt _ _)
  have hCt : ∀ y : S.X₃, p • y = 0 := by
    have hsurj : Function.Surjective (cokernel.π f).hom :=
      (Rep.epi_iff_surjective _).1 coequalizer.π_epi
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have h0 := congrArg (fun φ : A ⟶ cokernel f => φ.hom x) (cokernel.condition f)
    simp only [Rep.hom_comp, Rep.zero_hom] at h0
    rw [← hom_nsmul_apply, ← nsmul_id_hom_apply]
    exact h0
  obtain ⟨tC, cC⟩ := tateAcyclic_cohTrivial_of_isZero_of_nsmul_eq_zero hG S.X₃ hCt q hC
  have hf0 : S.f ≫ (Iso.refl S.X₁).hom = p • 𝟙 S.X₁ := Category.comp_id _
  have t := tateAcyclic_of_shortExact_of_comp_eq_nsmul hG hS (Iso.refl S.X₁) hf0 tC
  refine ⟨t, ?_⟩
  intro H _
  have hS' : (S.map (resFunctor H.subtype)).ShortExact := (shortExact_res H.subtype).2 hS
  have h₃ : TateAcyclic (S.map (resFunctor H.subtype)).X₃ := by
    rw [ShortComplex.map_X₃]; exact cC H
  have hf' : (S.map (resFunctor H.subtype)).f ≫ (Iso.refl (S.map (resFunctor H.subtype)).X₁).hom =
      p • 𝟙 (S.map (resFunctor H.subtype)).X₁ := by
    show (resFunctor H.subtype).map (p • 𝟙 A) ≫ 𝟙 _ = _
    rw [Category.comp_id, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  have c := tateAcyclic_of_shortExact_of_comp_eq_nsmul (hG.to_subgroup H) hS'
    (Iso.refl (S.map (resFunctor H.subtype)).X₁) hf' h₃
  rw [ShortComplex.map_X₁] at c
  exact c
end GroundTheory.GroupCoh
