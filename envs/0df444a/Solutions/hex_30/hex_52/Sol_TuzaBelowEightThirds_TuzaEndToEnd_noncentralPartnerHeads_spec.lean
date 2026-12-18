-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.noncentralPartnerHeads_spec
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:04:23.712723+00:00
-- url     : https://prove2.me/submissions/d5c5b798-4aa2-4836-b59b-5a3416d05f64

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
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Theorems.hex_d8.hex_75.Thm_TuzaBelowEightThirds_TuzaEndToEnd_greedyGroups_noncentral_partners_le

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (idx : Fin (greedyGroups lt).length) {q : Finset V}
    (hq : q ∈ (greedyGroups lt)[idx.1].sources) :
    let g := (greedyGroups lt)[idx.1]
    have hqs : q ∈ singleSources lt :=
      (greedyGroups_spec lt).union_eq ▸ mem_groupUnion_iff.mpr ⟨g, List.getElem_mem idx.2, hq⟩
    have hc : g.center ∈ singleSides lt q :=
      (greedyGroups_spec lt).center_mem_each g (List.getElem_mem idx.2) q hq
    have hcards := central_noncentral_cards hqs hc
    let b := uniqElem hcards.2.1
    let z := uniqElem hcards.2.2.2.2.2
    let S := noncentralPartnerHeads lt idx q hq
    b ≠ z ∧ b ∉ S ∧ z ∉ S ∧ S.card ≤ g.sources.card - 1 := by
  classical
  set g := (greedyGroups lt)[idx.1]
  have hspec := greedyGroups_spec lt
  have hqs : q ∈ singleSources lt :=
    hspec.union_eq ▸ mem_groupUnion_iff.mpr ⟨g, List.getElem_mem idx.2, hq⟩
  have hc : g.center ∈ singleSides lt q := hspec.center_mem_each g (List.getElem_mem idx.2) q hq
  have hcards := central_noncentral_cards hqs hc
  obtain ⟨a, b0, z0, x, hab, haz, hbz, hax, hbx, _, hq_eq, hq_base, _, hq_verts, hq_apex,
      hq_free, _, hq_sides, hce, _⟩ := single_source_group_destruct hqs hc
  obtain ⟨_, hnct, _, hncg, hncs⟩ :=
    central_noncentral_sets_eq hab hax hbx hq_verts hq_apex hq_sides
  rw [← hce] at hnct hncg hncs
  have hb_eq : uniqElem hcards.2.1 = b0 := uniqElem_eq hcards.2.1 hnct
  have hz_eq : uniqElem hcards.2.2.2.2.2 = z0 := uniqElem_eq hcards.2.2.2.2.2 hq_apex
  have henc_eq : uniqElem hcards.2.2.2.2.1 = s(b0, x) := uniqElem_eq hcards.2.2.2.2.1 hncs
  let rem := groupUnion ((greedyGroups lt).drop idx.1)
  let cands := ((sideSources lt rem (uniqElem hcards.2.2.2.2.1)).erase q).filter (fun q' =>
    ∃ J ∈ triFinset G, IsCheckTri lt J ∧ checkSources lt J = {q, q'} ∧
      ¬ Disjoint (triEdges J) (noncentralGateSet lt g.center q))
  have hcands_sub : cands ⊆ (sideSources lt rem (uniqElem hcards.2.2.2.2.1)).erase q :=
    Finset.filter_subset _ _
  have hS_def : noncentralPartnerHeads lt idx q hq = cands.biUnion (sourceApexSet lt.O) := rfl
  have hS_avoid : ∀ v ∈ noncentralPartnerHeads lt idx q hq, b0 ≠ v ∧ z0 ≠ v := by
    intro v hv
    rw [hS_def, Finset.mem_biUnion] at hv
    obtain ⟨q', hq'c, hvq'⟩ := hv
    have hq'_er : q' ∈ (sideSources lt rem (uniqElem hcards.2.2.2.2.1)).erase q :=
      hcands_sub hq'c
    have hne : q ≠ q' := (Finset.mem_erase.mp hq'_er).1.symm
    obtain ⟨J, _, hJ, hcs, hhit⟩ := (Finset.mem_filter.mp hq'c).2
    have hbz_J : s(b0, z0) ∈ triEdges J := by
      rw [Finset.not_disjoint_iff] at hhit
      obtain ⟨ed, hedJ, hedG⟩ := hhit
      rw [hncg, Finset.mem_singleton] at hedG
      exact hedG ▸ hedJ
    obtain ⟨v', hv'_apex, hbv', hzv', _⟩ := two_gate_contact_of_gate_mem hJ hcs hne hab.symm
      hbz haz (hq_eq.trans (Finset.insert_comm a b0 {z0})) (by rw [hq_base, Sym2.eq_swap])
      (hq_verts.trans (Finset.pair_comm a b0)) hq_apex hq_free hbz_J
    rw [hv'_apex, Finset.mem_singleton] at hvq'
    subst hvq'
    exact ⟨hbv', hzv'⟩
  have hS_card : (noncentralPartnerHeads lt idx q hq).card ≤ g.sources.card - 1 := by
    rw [hS_def]
    calc
      (cands.biUnion (sourceApexSet lt.O)).card
          ≤ ∑ q' ∈ cands, (sourceApexSet lt.O q').card := Finset.card_biUnion_le
      _ = ∑ _q' ∈ cands, 1 := Finset.sum_congr rfl (fun q' hq' => by
          obtain ⟨J, _, hJ, hcs, _⟩ := (Finset.mem_filter.mp hq').2
          have hq'Q : q' ∈ lt.Q := checkSources_subset_Q lt J (by rw [hcs]; simp)
          exact card_sourceApexSet (lt.Q_pack_G.1 q' hq'Q).card_eq (mem_Q_iff.mp hq'Q).2)
      _ = cands.card := by simp
      _ ≤ ((sideSources lt rem (uniqElem hcards.2.2.2.2.1)).erase q).card :=
          Finset.card_le_card hcands_sub
      _ ≤ g.sources.card - 1 :=
          greedyGroups_noncentral_partners_le lt idx.2 hq (by rw [henc_eq, hq_sides]; simp)
  refine ⟨hb_eq ▸ hz_eq ▸ hbz, ?_, ?_, hS_card⟩
  · intro hbS; exact (hS_avoid _ (hb_eq ▸ hbS)).1 rfl
  · intro hzS; exact (hS_avoid _ (hz_eq ▸ hzS)).2 rfl
