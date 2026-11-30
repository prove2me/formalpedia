-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_ComputableBisection_splitFromBisection_isSplitSpec__ed0a5b166abf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:56:03.762977+00:00
-- url     : https://prove2.me/submissions/6f2096b2-aef0-46f7-87ee-3787bea221bb

import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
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
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_7f.hex_07.Thm_Scott1980_Neighborhood_atomU_zero
import Theorems.hex_fc.hex_6c.Thm_Scott1980_Neighborhood_decodeInt_encodeInt
import Theorems.hex_8c.hex_f8.Thm_Scott1980_Neighborhood_decodeQPairList_encodeQPairList
import Theorems.hex_1e.hex_a5.Thm_Scott1980_Neighborhood_decodeRatPair_encodeRatPair
import Theorems.hex_1f.hex_ee.Thm_Scott1980_Neighborhood_decodeRat_encodeRat
import Theorems.hex_88.hex_94.Thm_Scott1980_Neighborhood_decodeRat_oneCode
import Theorems.hex_75.hex_e1.Thm_Scott1980_Neighborhood_decodeRat_zeroCode
import Theorems.hex_4e.hex_6a.Thm_Scott1980_Neighborhood_fixedNbhd_mem
import Theorems.hex_4e.hex_86.Thm_Scott1980_Neighborhood_isRetraction_idMap
import Theorems.hex_c6.hex_21.Thm_Scott1980_Neighborhood_iterPresentation_X
import Theorems.hex_42.hex_49.Thm_Scott1980_Neighborhood_projN_rel
import Theorems.hex_a3.hex_e0.Thm_Scott1980_Neighborhood_sumPresentation_X
import Theorems.hex_bc.hex_8e.Thm_Scott1980_Neighborhood_toElementMap_projN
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
attribute [local simp] Scott1980.Neighborhood.iterPresentation_X
attribute [local simp] Scott1980.Neighborhood.projN_rel
attribute [local simp] Scott1980.Neighborhood.sumPresentation_X
attribute [local simp] Scott1980.Neighborhood.toElementMap_projN
attribute [local simp] Scott1980.Neighborhood.toElementMap_sectionMap_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
open Scott1980.Neighborhood.ComputableBisection
variable {α γ : Type*} {V : NeighborhoodSystem α} {W : NeighborhoodSystem γ}
  (P : ComputablePresentation V) (hDiff : IsComputableDiff P)
  {Q : ComputablePresentation W} (B : ComputableBisection Q) (hWnomin : W.NoMinimal)
namespace Scott1980.Neighborhood.ComputableBisection
theorem _root_.solution (hpos : V.IsPositive) (hnomin : V.NoMinimal)
    (hdiffClosed : V.DiffClosed) (hQne : ∀ j, Q.X j ≠ ∅) :
    SplitSpec' W (splitFromBisection P hDiff B hWnomin) := by
  intro A B' hAB hBW Xn
  by_cases h : ∃ n m k, A = P.X n ∧ B' = Q.X m ∧ Xn = P.X k
  · obtain ⟨n, m, k, rfl, rfl, rfl⟩ := h
    rw [splitFromBisection_eq P hDiff B hWnomin hpos hnomin hdiffClosed n m k]
    by_cases h1 : emptyInterDec P (Nat.pair n k) = 1
    · have hInterEmpty : P.X n ∩ P.X k = ∅ := (emptyInterDec_eq_one_iff P hpos hnomin n k).mp h1
      have hdiffEq : P.X n \ P.X k = P.X n := by
        ext x
        simp only [Set.mem_sdiff]
        exact ⟨fun hx => hx.1, fun hx =>
          ⟨hx, fun hxk => Set.eq_empty_iff_forall_notMem.mp hInterEmpty x ⟨hx, hxk⟩⟩⟩
      rw [if_pos h1]
      refine ⟨Or.inl rfl, hBW, iff_of_true hInterEmpty rfl, ?_, Set.empty_union _,
        Set.empty_inter _⟩
      rw [hdiffEq]; exact hAB
    · by_cases h2 : emptyDiffDec P hDiff (Nat.pair n k) = 1
      · have hDiffEmpty : P.X n \ P.X k = ∅ :=
          (emptyDiffDec_eq_one_iff P hDiff hdiffClosed hnomin n k).mp h2
        have hInterEq : P.X n ∩ P.X k = P.X n := by
          ext x
          simp only [Set.mem_inter_iff]
          refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
          by_contra hxk
          exact Set.eq_empty_iff_forall_notMem.mp hDiffEmpty x ⟨hx, hxk⟩
        rw [if_neg h1, if_pos h2]
        refine ⟨hBW, Or.inl rfl, ?_, iff_of_true hDiffEmpty rfl, Set.union_empty _,
          Set.inter_empty _⟩
        rw [hInterEq]; exact hAB
      · have h1' : P.X n ∩ P.X k ≠ ∅ :=
          fun he => h1 ((emptyInterDec_eq_one_iff P hpos hnomin n k).mpr he)
        have h2' : P.X n \ P.X k ≠ ∅ :=
          fun he => h2 ((emptyDiffDec_eq_one_iff P hDiff hdiffClosed hnomin n k).mpr he)
        rw [if_neg h1, if_neg h2]
        exact ⟨Or.inr (Q.mem_X _), Or.inr (Q.mem_X _), iff_of_false h1' (hQne _),
          iff_of_false h2' (hQne _), B.union m, B.disjoint m⟩
  · unfold splitFromBisection
    rw [dif_neg h]
    exact splitChoice'_isSplitSpec W hWnomin hAB hBW Xn
end Scott1980.Neighborhood.ComputableBisection
