-- Prove2me | solution 1 for Scott1980.Neighborhood.transfer_double_subset_iffE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:16:38.475946+00:00
-- url     : https://prove2.me/submissions/6f1fe8bd-1627-4bf4-b06e-bdf0350ccdce

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
import Theorems.hex_bb.hex_8e.Thm_Scott1980_Neighborhood_atomE_zero
import Theorems.hex_9f.hex_92.Thm_Scott1980_Neighborhood_transfer_empty_iffE
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_2b.hex_c6.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans
import Theorems.hex_7f.hex_07.Thm_Scott1980_Neighborhood_atomU_zero
import Theorems.hex_fc.hex_6c.Thm_Scott1980_Neighborhood_decodeInt_encodeInt
import Theorems.hex_8c.hex_f8.Thm_Scott1980_Neighborhood_decodeQPairList_encodeQPairList
import Theorems.hex_1e.hex_a5.Thm_Scott1980_Neighborhood_decodeRatPair_encodeRatPair
import Theorems.hex_1f.hex_ee.Thm_Scott1980_Neighborhood_decodeRat_encodeRat
import Theorems.hex_88.hex_94.Thm_Scott1980_Neighborhood_decodeRat_oneCode
import Theorems.hex_75.hex_e1.Thm_Scott1980_Neighborhood_decodeRat_zeroCode
import Theorems.hex_4e.hex_6a.Thm_Scott1980_Neighborhood_fixedNbhd_mem
import Theorems.hex_4e.hex_86.Thm_Scott1980_Neighborhood_isRetraction_idMap
import Theorems.hex_59.hex_4e.Thm_Scott1980_Neighborhood_toElementMap_sectionMap_principal
attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero
attribute [local simp] Domain.Recursive.natEqChar_eq_one_iff
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.consistentB_iff
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.atomU_zero
attribute [local simp] Scott1980.Neighborhood.decodeInt_encodeInt
attribute [local simp] Scott1980.Neighborhood.decodeQPairList_encodeQPairList
attribute [local simp] Scott1980.Neighborhood.decodeRatPair_encodeRatPair
attribute [local simp] Scott1980.Neighborhood.decodeRat_encodeRat
attribute [local simp] Scott1980.Neighborhood.decodeRat_oneCode
attribute [local simp] Scott1980.Neighborhood.decodeRat_zeroCode
attribute [local simp] Scott1980.Neighborhood.fixedNbhd_mem
attribute [local simp] Scott1980.Neighborhood.isRetraction_idMap
attribute [local simp] Scott1980.Neighborhood.toElementMap_sectionMap_principal


attribute [local simp] Scott1980.Neighborhood.atomE_zero

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution (i j k : ℕ) :
    Δ ∩ X i ∩ X j ⊆ X k ↔
      E.master ∩ YseqE E split X Δ i ∩ YseqE E split X Δ j ⊆ YseqE E split X Δ k := by
  have key := transfer_empty_iffE E split X Δ hΔ hEmne hsplit
    (cs := [(i, true), (j, true), (k, false)]) (n := max i (max j k) + 1)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl) <;>
          simp [
            (Nat.le_max_left j k).trans (Nat.le_max_right i (max j k)),
            (Nat.le_max_right j k).trans (Nat.le_max_right i (max j k))])
  have hLHS : {x ∈ Δ | ∀ p ∈ [(i, true), (j, true), (k, false)], (p.2 = true ↔ x ∈ X p.1)}
      = (Δ ∩ X i ∩ X j) \ X k := by
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hRHS : {y ∈ E.master |
      ∀ p ∈ [(i, true), (j, true), (k, false)], (p.2 = true ↔ y ∈ YseqE E split X Δ p.1)}
      = (E.master ∩ YseqE E split X Δ i ∩ YseqE E split X Δ j) \ YseqE E split X Δ k := by
    ext y
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [hLHS, hRHS] at key
  rw [← Set.sdiff_eq_empty, ← Set.sdiff_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    ← Set.not_nonempty_iff_eq_empty, not_iff_not]
  exact key
end Scott1980.Neighborhood
