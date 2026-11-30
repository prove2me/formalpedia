-- Prove2me | solution 1 for GroundTheory.GroupCoh.cohTrivial_of_sylow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:26:55.22292+00:00
-- url     : https://prove2.me/submissions/c7777204-2afd-46d1-b0fe-088ee17776b7

import Mathlib
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
import Definitions.hex_9c.hex_9b.Def_GroundTheory_TateCohomology_TateGroupIso
import Definitions.hex_49.hex_55.Def_GroundTheory_TateCohomology_CoresRes
import Definitions.hex_3f.hex_eb.Def_GroundTheory_TateCohomology_CohTrivial
import Theorems.hex_a7.hex_aa.Thm_GroundTheory_GroupCoh_isZero_tateCohomology_of_index
import Theorems.hex_49.hex_fc.Thm_GroundTheory_GroupCoh_tateAcyclic_res_res_iff
import Theorems.hex_d5.hex_04.Thm_GroundTheory_GroupCoh_tateAcyclic_res_of_le
import Theorems.hex_da.hex_ff.Thm_GroundTheory_GroupCoh_cohTrivial_of_isZero_of_isZero
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_79.hex_64.Thm_GroundTheory_GroupCoh_tateAcyclic_res_conj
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
universe u
variable {G : Type} [Group G] [Fintype G]
namespace GroundTheory.GroupCoh
theorem _root_.solution (A : Rep ℤ G)
    (h : ∀ p : ℕ, p.Prime → ∃ (P : Sylow p G) (q : ℤ), ∀ [Fintype (P : Subgroup G)],
      IsZero (tateCohomology (res (P : Subgroup G).subtype A) q) ∧
        IsZero (tateCohomology (res (P : Subgroup G).subtype A) (q + 1))) :
    CohTrivial A := by
  classical

  have hSyl : ∀ p : ℕ, p.Prime → ∃ P : Sylow p G, CohTrivial (res (P : Subgroup G).subtype A) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, q, hPq⟩ := h p hp
    let _ : Fintype (P : Subgroup G) := Fintype.ofFinite _
    exact ⟨P, cohTrivial_of_isZero_of_isZero P.isPGroup' _ q (hPq).1 (hPq).2⟩

  have hp_sub : ∀ (p : ℕ), p.Prime → ∀ (U : Subgroup G) [Fintype U], IsPGroup p U →
      TateAcyclic (res U.subtype A) := by
    intro p hp U _ hU
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hP⟩ := hSyl p hp
    obtain ⟨Q, hUQ⟩ := hU.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
    let V : Subgroup G := U.comap (MulAut.conj g).toMonoidHom
    let _ : Fintype V := Fintype.ofFinite _
    have hVP : V ≤ P := by
      intro y hy
      have h1 : g * y * g⁻¹ ∈ ((g • P : Sylow p G) : Subgroup G) := hUQ hy
      rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h1
      simpa [mul_assoc] using h1
    refine tateAcyclic_res_conj U V g (fun x => ?_) (tateAcyclic_res_of_le hP hVP)
    simp [V, mul_assoc]
  intro S _ n
  refine isZero_tateCohomology_of_index (res S.subtype A) n fun p hp _ => ?_
  have : Fact p.Prime := ⟨hp⟩
  let T : Sylow p S := default
  refine ⟨T, T.not_dvd_index, fun {_} => ?_⟩
  let _ : Fintype ((T : Subgroup S).map S.subtype) := Fintype.ofFinite _
  refine ((tateAcyclic_res_res_iff A S T _ rfl).2 ?_) n
  exact hp_sub p hp _ (T.isPGroup'.map S.subtype)
end GroundTheory.GroupCoh
