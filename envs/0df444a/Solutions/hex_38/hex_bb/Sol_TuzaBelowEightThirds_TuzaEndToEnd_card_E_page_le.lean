-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.card_E_page_le
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:04.388863+00:00
-- url     : https://prove2.me/submissions/33ee771f-b012-45d5-957d-5d569562cb4d

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    (E_page lt).card + (Q_L lt).card + (repeatedSources lt).card + (Q_L_priv lt).card ≤
      3 * (lt.A.card + lt.P.card) + (H_L lt).card := by
  have hdisj_omit : Disjoint (Q_L lt) (repeatedSources lt) :=
    (disjoint_single_repeated lt).mono_left (Q_L_subset_singleSources lt)
  have homit_sub_Q : omittedSources lt ⊆ lt.Q :=
    Finset.union_subset (Q_L_subset_Q lt) (repeatedSources_subset_Q lt)
  have homit_gates_sub : omittedGates lt ⊆ packEdges lt.K := by
    intro e he
    obtain ⟨q, hq, heq⟩ := Finset.mem_biUnion.mp he
    exact mem_packEdges_iff.mpr ⟨q, lt.Q_subset_K (homit_sub_Q hq),
      sourceGates_subset_triEdges lt.O q heq⟩
  have hcard_omit_gates : (omittedGates lt).card =
      2 * ((Q_L lt).card + (repeatedSources lt).card) := by
    unfold omittedGates
    have hpw : Set.PairwiseDisjoint (omittedSources lt : Set (Finset V)) (sourceGates lt.O) :=
      fun q₁ h1 q₂ h2 hne =>
        (lt.Q_pack_G.2 (homit_sub_Q h1) (homit_sub_Q h2) hne).mono
          (sourceGates_subset_triEdges _ _) (sourceGates_subset_triEdges _ _)
    rw [Finset.card_biUnion hpw]
    have hsum : ∑ q ∈ omittedSources lt, (sourceGates lt.O q).card =
        ∑ _q ∈ omittedSources lt, 2 :=
      Finset.sum_congr rfl (fun q hq =>
        card_sourceGates (lt.Q_pack_G.1 q (homit_sub_Q hq)).card_eq
          (mem_Q_iff.mp (homit_sub_Q hq)).2)
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, omittedSources,
      Finset.card_union_of_disjoint hdisj_omit]
  have hcard_K : (packEdges lt.K).card = 3 * (lt.A.card + lt.P.card) := by
    rw [card_packEdges_of_packing lt.K_pack, Finset.card_union_of_disjoint lt.disjoint_A_P]
  have hcard_K_sdiff : (packEdges lt.K \ omittedGates lt).card + (omittedGates lt).card =
      (packEdges lt.K).card := by
    have hle := Finset.card_le_card homit_gates_sub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr homit_gates_sub]
    omega
  -- Bound |allDelta| + |Q_L_priv| ≤ |Q_L| + |H_L|
  have hcard_delta : (allDelta lt).card + (Q_L_priv lt).card ≤ (Q_L lt).card + (H_L lt).card := by
    have hsplit : allDelta lt ⊆
        (Q_L lt \ Q_L_priv lt).biUnion (deltaEdges lt) ∪ H_L lt := by
      intro e he
      obtain ⟨q, hq, heq⟩ := Finset.mem_biUnion.mp he
      by_cases hp : q ∈ Q_L_priv lt
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨q, hp, (Finset.mem_inter.mp heq).1⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hq, hp⟩, heq⟩)
    have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have h2 : ((Q_L lt \ Q_L_priv lt).biUnion (deltaEdges lt)).card ≤
        (Q_L lt \ Q_L_priv lt).card := by
      calc
        ((Q_L lt \ Q_L_priv lt).biUnion (deltaEdges lt)).card
            ≤ ∑ q ∈ Q_L lt \ Q_L_priv lt, (deltaEdges lt q).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ Q_L lt \ Q_L_priv lt, 1 := Finset.sum_le_sum (fun q hq => by
            calc
              (deltaEdges lt q).card ≤ (hingeEdgeSet lt q).card :=
                Finset.card_le_card Finset.inter_subset_left
              _ = 1 := card_hingeEdgeSet
                (Q_L_subset_singleSources lt (Finset.mem_sdiff.mp hq).1))
        _ = (Q_L lt \ Q_L_priv lt).card := by simp
    have hsub_priv : Q_L_priv lt ⊆ Q_L lt := Q_L_priv_subset lt
    have hle_priv := Finset.card_le_card hsub_priv
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_priv] at h2
    omega
  -- Bound new edges added by Q0_page and Qrep_page
  have hEpage_sub : E_page lt ⊆
      E0_page lt ∪
      (Q0_page lt).biUnion (fun q => sourceGates lt.O q \ E0_page lt) ∪
      (Qrep_page lt).biUnion (sourceGates lt.O) := by
    intro e he
    unfold E_page at he
    rw [Finset.mem_union, Finset.mem_union] at he
    rcases he with (he0 | heQ0) | heQrep
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ he0)
    · by_cases h0 : e ∈ E0_page lt
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
      · obtain ⟨q, hq, heq⟩ := Finset.mem_biUnion.mp heQ0
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_sdiff.mpr ⟨heq, h0⟩⟩))
    · exact Finset.mem_union_right _ heQrep
  have hcard_Q0_new :
      ((Q0_page lt).biUnion (fun q => sourceGates lt.O q \ E0_page lt)).card ≤ (Q0_page lt).card := by
    calc
      ((Q0_page lt).biUnion (fun q => sourceGates lt.O q \ E0_page lt)).card
          ≤ ∑ q ∈ Q0_page lt, (sourceGates lt.O q \ E0_page lt).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q0_page lt, 1 := Finset.sum_le_sum (fun q hq => by
          have hqR : q ∈ repeatedSources lt := (Finset.mem_filter.mp hq).1
          have hqQ : q ∈ lt.Q := repeatedSources_subset_Q lt hqR
          have hnd : ¬ Disjoint (sourceGates lt.O q) (E0_page lt) := (Finset.mem_filter.mp hq).2
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨e, heG, he0⟩ := hnd
          have hinter_pos : 1 ≤ (sourceGates lt.O q ∩ E0_page lt).card :=
            Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨heG, he0⟩⟩
          have hsum := Finset.card_inter_add_card_sdiff (sourceGates lt.O q) (E0_page lt)
          rw [card_sourceGates (lt.Q_pack_G.1 q hqQ).card_eq (mem_Q_iff.mp hqQ).2] at hsum
          omega)
      _ = (Q0_page lt).card := by simp
  have hcard_Qrep_new :
      ((Qrep_page lt).biUnion (sourceGates lt.O)).card ≤ 2 * (Qrep_page lt).card := by
    calc
      ((Qrep_page lt).biUnion (sourceGates lt.O)).card
          ≤ ∑ q ∈ Qrep_page lt, (sourceGates lt.O q).card := Finset.card_biUnion_le
      _ = ∑ _q ∈ Qrep_page lt, 2 := Finset.sum_congr rfl (fun q hq => by
          have hqR : q ∈ repeatedSources lt :=
            (Finset.mem_sdiff.mp ((Qrep_page_spec lt).1 hq)).1
          have hqQ : q ∈ lt.Q := repeatedSources_subset_Q lt hqR
          exact card_sourceGates (lt.Q_pack_G.1 q hqQ).card_eq (mem_Q_iff.mp hqQ).2)
      _ = 2 * (Qrep_page lt).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hQ0_sub : Q0_page lt ⊆ repeatedSources lt := Finset.filter_subset _ _
  have hQ0_add_rep : (Q0_page lt).card + 2 * (Qrep_page lt).card ≤ (repeatedSources lt).card := by
    have hhalf := (Qrep_page_spec lt).2.1
    have hle := Finset.card_le_card hQ0_sub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ0_sub] at hhalf
    omega
  have hE0_le : (E0_page lt).card ≤ (packEdges lt.K \ omittedGates lt).card + (allDelta lt).card :=
    Finset.card_union_le _ _
  have hEp_le : (E_page lt).card ≤
      (E0_page lt).card +
      ((Q0_page lt).biUnion (fun q => sourceGates lt.O q \ E0_page lt)).card +
      ((Qrep_page lt).biUnion (sourceGates lt.O)).card := by
    calc
      (E_page lt).card
          ≤ (E0_page lt ∪ (Q0_page lt).biUnion (fun q => sourceGates lt.O q \ E0_page lt) ∪
              (Qrep_page lt).biUnion (sourceGates lt.O)).card := Finset.card_le_card hEpage_sub
      _ ≤ (E0_page lt ∪ (Q0_page lt).biUnion (fun q => sourceGates lt.O q \ E0_page lt)).card +
            ((Qrep_page lt).biUnion (sourceGates lt.O)).card := Finset.card_union_le _ _
      _ ≤ (E0_page lt).card +
            ((Q0_page lt).biUnion (fun q => sourceGates lt.O q \ E0_page lt)).card +
            ((Qrep_page lt).biUnion (sourceGates lt.O)).card := by
        have := Finset.card_union_le (E0_page lt)
          ((Q0_page lt).biUnion (fun q => sourceGates lt.O q \ E0_page lt))
        omega
  omega
