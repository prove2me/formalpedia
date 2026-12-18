-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_paired_single_occ_ge
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:13.961727+00:00
-- url     : https://prove2.me/submissions/0ede011b-b57e-4032-afed-73aee6501a83

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_c6.hex_29.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_all_blue_meets_le_two_paired

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} (lt : LexTriple G) :
    let c1P := (pairedRoots lt.O lt.A).filter (fun R => (triEdges R ∩ packEdges lt.K).card = 1)
    (lt.A.card : ℤ) - (touchedPairedRoots lt.O lt.A lt.Q).card -
      2 * ((lt.P.card : ℤ) - lt.Q.card) ≤ c1P.card := by
  intro c1P
  have hP_card : (pairedRoots lt.O lt.A).card = lt.A.card :=
    card_pairedRoots_eq lt.valid.O_pack (fun _ h => lt.card_le_O_card h)
      lt.valid.A_pack lt.valid.A_one_blue
  have hR_inter_A : ∀ R ∈ pairedRoots lt.O lt.A, (triEdges R ∩ packEdges lt.A).card = 1 := by
    intro R hR
    have hEq : triEdges R ∩ packEdges lt.A = spineEdgeSet lt.O lt.A R := by
      ext e
      simp only [spineEdgeSet, Finset.mem_inter, mem_packEdges_iff]
      constructor
      · rintro ⟨heR, T, hTA, heT⟩
        have hTeq : outerPageOf lt.O lt.A R = T :=
          outerPageOf_eq_of_mem lt.valid.O_pack (fun _ h => lt.card_le_O_card h)
            lt.valid.A_pack lt.valid.A_one_blue (pairedRoots_subset lt.O lt.A hR) hTA
            (Finset.not_disjoint_iff.mpr ⟨e, heT, heR⟩)
        exact ⟨heR, hTeq.symm ▸ heT⟩
      · rintro ⟨heR, heA⟩
        exact ⟨heR, outerPageOf lt.O lt.A R, outerPageOf_mem hR, heA⟩
    rw [hEq, spineEdgeSet_eq_singleton lt.valid.O_pack lt.valid.A_pack lt.valid.A_one_blue hR,
      Finset.card_singleton]
  have hdiff_sub : pairedRoots lt.O lt.A \ c1P ⊆
      touchedPairedRoots lt.O lt.A lt.Q ∪
      (lt.P \ lt.Q).biUnion (fun T =>
        (pairedRoots lt.O lt.A).filter (fun R => ¬ Disjoint (triEdges T) (triEdges R))) := by
    intro R hR
    rw [Finset.mem_sdiff] at hR
    have hRp : R ∈ pairedRoots lt.O lt.A := hR.1
    have hne1 : (triEdges R ∩ packEdges lt.K).card ≠ 1 := fun h1 =>
      hR.2 (Finset.mem_filter.mpr ⟨hRp, h1⟩)
    have hsplit : triEdges R ∩ packEdges lt.K =
        (triEdges R ∩ packEdges lt.A) ∪ (triEdges R ∩ packEdges lt.P) := by
      rw [packEdges_union, Finset.inter_union_distrib_left]
    have hdisj : Disjoint (triEdges R ∩ packEdges lt.A) (triEdges R ∩ packEdges lt.P) :=
      lt.disjoint_packEdges_P_A.symm.mono Finset.inter_subset_right Finset.inter_subset_right
    have hRP_pos : 0 < (triEdges R ∩ packEdges lt.P).card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hR_inter_A R hRp] at hne1
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hRP_pos
    rw [Finset.mem_inter] at he
    obtain ⟨T, hTP, heT⟩ := mem_packEdges_iff.mp he.2
    by_cases hTQ : T ∈ lt.Q
    · exact Finset.mem_union_left _ (mem_touchedPairedRoots_iff.mpr
        ⟨hRp, T, hTQ, Finset.not_disjoint_iff.mpr ⟨e, heT, he.1⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨T, Finset.mem_sdiff.mpr ⟨hTP, hTQ⟩,
         Finset.mem_filter.mpr ⟨hRp, Finset.not_disjoint_iff.mpr ⟨e, heT, he.1⟩⟩⟩)
  have hbiU_le :
      ((lt.P \ lt.Q).biUnion (fun T =>
        (pairedRoots lt.O lt.A).filter (fun R => ¬ Disjoint (triEdges T) (triEdges R)))).card ≤
      2 * (lt.P \ lt.Q).card := by
    calc
      ((lt.P \ lt.Q).biUnion _).card
          ≤ ∑ T ∈ lt.P \ lt.Q,
              ((pairedRoots lt.O lt.A).filter (fun R => ¬ Disjoint (triEdges T) (triEdges R))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ lt.P \ lt.Q, 2 := Finset.sum_le_sum (fun T hT =>
        sec56_all_blue_meets_le_two_paired lt hT)
      _ = 2 * (lt.P \ lt.Q).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_diff_le : (pairedRoots lt.O lt.A \ c1P).card ≤
      (touchedPairedRoots lt.O lt.A lt.Q).card + 2 * (lt.P \ lt.Q).card :=
    (Finset.card_le_card hdiff_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hbiU_le _))
  have hc1P_sub : c1P ⊆ pairedRoots lt.O lt.A := Finset.filter_subset _ _
  have hadd_c1P : (pairedRoots lt.O lt.A \ c1P).card + c1P.card = (pairedRoots lt.O lt.A).card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hc1P_sub]
  have hPQ_add : (lt.P \ lt.Q).card + lt.Q.card = lt.P.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset lt.Q_subset_P]
  omega
