-- Prove2me | solution 1 for GroundTheory.GroupCoh.tateAcyclic_of_shortExact_of_comp_eq_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T07:04:21.228664+00:00
-- url     : https://prove2.me/submissions/51d6c3ac-1faf-437e-88cc-e47facf48193

import Mathlib
import Definitions.hex_4e.hex_24.Def_GroundTheory_TateCohomology_PGroupCohTrivialInt
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
import Theorems.hex_c9.hex_14.Thm_GroundTheory_GroupCoh_isZero_tateCohomology_of_nsmul_injective
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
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
theorem _root_.solution {H : Type} [Group H] [Fintype H]
    (hH : IsPGroup p H) {S : ShortComplex (Rep ℤ H)} (hS : S.ShortExact) (e : S.X₂ ≅ S.X₁)
    (hf : S.f ≫ e.hom = p • 𝟙 S.X₁) (h₃ : TateAcyclic S.X₃) : TateAcyclic S.X₁ := by
  intro n
  have hmono : Mono ((tateCohomologyFunctor n).map S.f) := by
    have h : Mono ((tateCohomologyFunctor (n - 1 + 1)).map S.f) :=
      (TateCohomology.exact₁ hS (n - 1)).mono_g ((h₃ (n - 1)).eq_of_src _ _)
    rwa [sub_add_cancel] at h
  have : (tateCohomologyFunctor (R := ℤ) (G := H) n).Additive := by
    unfold tateCohomologyFunctor; infer_instance
  have hmono' : Mono ((tateCohomologyFunctor n).map (p • 𝟙 S.X₁)) := by
    rw [← hf, Functor.map_comp]
    infer_instance
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at hmono'
  have hinj := (ModuleCat.mono_iff_injective _).1 hmono'
  refine isZero_tateCohomology_of_nsmul_injective hH S.X₁ n fun a b hab => hinj ?_
  simpa using hab
end GroundTheory.GroupCoh
