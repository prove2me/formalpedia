-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.centralGroupRules_covers
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:04.659987+00:00
-- url     : https://prove2.me/submissions/604f6191-8e0c-4fe4-ab7a-7a047fec1670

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
import Definitions.hex_19.hex_76.Def_TuzaBelowEightThirds_Contacts
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgeLemmas

variable {V : Type*} [DecidableEq V]


end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


 theorem centralRuleFor_covers [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    {q q' : Finset V} (hq : q ∈ g.sources) (hq' : q' ∈ g.sources) (hne : q ≠ q')
    {partners : Finset (Finset V)} (hq'_part : q' ∈ partners)
    {J : Finset V} (hJ : IsCheckTri lt J) (hcs : checkSources lt J = {q, q'})
    (hhit1 : ¬ Disjoint (triEdges J) (centralGateSet lt g.center q))
    {c : V → Bool}
    (huncov : Disjoint (triEdges J) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges J) (firedEdges [centralRuleFor lt hg hq partners] c) := by
  have hspec := greedyGroups_spec lt
  have hqs : q ∈ singleSources lt := hspec.union_eq ▸ mem_groupUnion_iff.mpr ⟨g, hg, hq⟩
  have hc : g.center ∈ singleSides lt q := hspec.center_mem_each g hg q hq
  have hcards := central_noncentral_cards hqs hc
  obtain ⟨w, u1, u2, hct1, _, hap1, hap2, hwu1, hwu2, hu12, hJ_eq, hcg1, hcg2, _, _⟩ :=
    centralAdj_geom hg hq hq' hne hJ hcs hhit1
  have hw_eq : uniqElem hcards.1 = w := uniqElem_eq hcards.1 hct1
  have hu_eq : uniqElem hcards.2.2.2.2.2 = u1 := uniqElem_eq hcards.2.2.2.2.2 hap1
  have hu2_S : u2 ∈ partners.biUnion (sourceApexSet lt.O) :=
    Finset.mem_biUnion.mpr ⟨q', hq'_part, by rw [hap2]; simp⟩
  have hE_J : triEdges J = {s(w, u1), s(w, u2), s(u1, u2)} :=
    hJ_eq ▸ triEdges_triple hwu1 hwu2 hu12
  have hwu1_blue : s(w, u1) ∈ packEdges lt.O := by
    have hqQ := singleSources_subset_Q lt hqs
    have hg1 : s(w, u1) ∈ sourceGates lt.O q := by
      rw [← centralGateSet_union_noncentralGateSet hqs hc]
      exact Finset.mem_union_left _ (by rw [hcg1]; simp)
    exact (Finset.mem_inter.mp hg1).2
  have hwu2_blue : s(w, u2) ∈ packEdges lt.O := by
    have hq's : q' ∈ singleSources lt := hspec.union_eq ▸ mem_groupUnion_iff.mpr ⟨g, hg, hq'⟩
    have hc' : g.center ∈ singleSides lt q' := hspec.center_mem_each g hg q' hq'
    have hg2 : s(w, u2) ∈ sourceGates lt.O q' := by
      rw [← centralGateSet_union_noncentralGateSet hq's hc']
      exact Finset.mem_union_left _ (by rw [hcg2]; simp)
    exact (Finset.mem_inter.mp hg2).2
  have hcr1 : c w ≠ c u1 :=
    (isCross_mk_eq_true c w u1).mp (checkTri_blue_crosses lt (by rw [hE_J]; simp) hwu1_blue huncov)
  have hcr2 : c w ≠ c u2 :=
    (isCross_mk_eq_true c w u2).mp (checkTri_blue_crosses lt (by rw [hE_J]; simp) hwu2_blue huncov)
  intro hdisj
  apply Finset.disjoint_left.mp hdisj (by rw [hE_J]; simp : s(w, u1) ∈ triEdges J)
  refine mem_firedEdges_iff.mpr ⟨centralRuleFor lt hg hq partners, List.mem_singleton_self _, ?_, ?_⟩
  · unfold centralRuleFor gatePartnersRule
    dsimp only
    rw [hw_eq, hu_eq, decide_eq_true_eq]
    exact ⟨hcr1, u2, hu2_S, hcr2⟩
  · unfold centralRuleFor gatePartnersRule
    dsimp only
    rw [hw_eq, hu_eq]


 theorem contacts_covers_imp (cg : TuzaContacts.Graph) (a b c d : Bool)
    (h : TuzaContacts.covers cg a b c d = true) :
    (cg.ab = true → a = true ∨ b = true) ∧
    (cg.ac = true → a = true ∨ c = true) ∧
    (cg.ad = true → a = true ∨ d = true) ∧
    (cg.bc = true → b = true ∨ c = true) ∧
    (cg.bd = true → b = true ∨ d = true) ∧
    (cg.cd = true → c = true ∨ d = true) := by
  simp only [TuzaContacts.covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hab; rcases h.1.1.1.1.1 with (h0 | ha) | hb
    · exact absurd (hab.symm.trans h0) (by decide)
    · exact Or.inl ha
    · exact Or.inr hb
  · intro hac; rcases h.1.1.1.1.2 with (h0 | ha) | hc
    · exact absurd (hac.symm.trans h0) (by decide)
    · exact Or.inl ha
    · exact Or.inr hc
  · intro had; rcases h.1.1.1.2 with (h0 | ha) | hd
    · exact absurd (had.symm.trans h0) (by decide)
    · exact Or.inl ha
    · exact Or.inr hd
  · intro hbc; rcases h.1.1.2 with (h0 | hb) | hc
    · exact absurd (hbc.symm.trans h0) (by decide)
    · exact Or.inl hb
    · exact Or.inr hc
  · intro hbd; rcases h.1.2 with (h0 | hb) | hd
    · exact absurd (hbd.symm.trans h0) (by decide)
    · exact Or.inl hb
    · exact Or.inr hd
  · intro hcd; rcases h.2 with (h0 | hc) | hd
    · exact absurd (hcd.symm.trans h0) (by decide)
    · exact Or.inl hc
    · exact Or.inr hd


 theorem threeCoverBits_spec (ab ac bc : Bool)
    (htf : TuzaContacts.triangleFree ⟨ab, ac, false, bc, false, false⟩ = true) :
    let t := threeCoverBits ab ac bc htf
    (ab = true → t.1 = true ∨ t.2.1 = true) ∧
    (ac = true → t.1 = true ∨ t.2.2 = true) ∧
    (bc = true → t.2.1 = true ∨ t.2.2 = true) ∧
    TuzaContacts.cost ⟨ab, ac, false, bc, false, false⟩ t.1 t.2.1 t.2.2 false ≤ 3 := by
  unfold threeCoverBits
  dsimp only
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (TuzaContacts.three_gate_cover ab ac bc htf)))
  have hi := contacts_covers_imp _ _ _ _ _ hsp.1
  exact ⟨hi.1, hi.2.1, hi.2.2.2.1, hsp.2.1⟩


 theorem fourCoverBits_spec (cg : TuzaContacts.Graph)
    (htf : TuzaContacts.triangleFree cg = true) :
    let t := fourCoverBits cg htf
    (cg.ab = true → t.1 = true ∨ t.2.1 = true) ∧
    (cg.ac = true → t.1 = true ∨ t.2.2.1 = true) ∧
    (cg.ad = true → t.1 = true ∨ t.2.2.2 = true) ∧
    (cg.bc = true → t.2.1 = true ∨ t.2.2.1 = true) ∧
    (cg.bd = true → t.2.1 = true ∨ t.2.2.2 = true) ∧
    (cg.cd = true → t.2.2.1 = true ∨ t.2.2.2 = true) ∧
    TuzaContacts.cost cg t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ 6 := by
  unfold fourCoverBits
  dsimp only
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (TuzaContacts.four_gate_cover cg htf))))
  have hi := contacts_covers_imp _ _ _ _ _ hsp.1
  exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2, hsp.2.1⟩


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]


end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    (hge2 : 2 ≤ g.sources.card)
    {q₁ q₂ J : Finset V} (hq1 : q₁ ∈ selectedSet g) (hq2 : q₂ ∈ selectedSet g) (hne : q₁ ≠ q₂)
    (hJ : IsCheckTri lt J) (hcs : checkSources lt J = {q₁, q₂})
    (hh1 : ¬ Disjoint (triEdges J) (centralGateSet lt g.center q₁))
    (hh2 : ¬ Disjoint (triEdges J) (centralGateSet lt g.center q₂))
    {c : V → Bool}
    (huncov : Disjoint (triEdges J) (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) c)) :
    ¬ Disjoint (triEdges J) (firedEdges (centralGroupRules lt hg) c) := by
  have hadj12 : CentralAdj lt g q₁ q₂ :=
    ⟨selectedSet_subset g hq1, selectedSet_subset g hq2, hne,
      J, mem_triFinset_iff.mpr (isNClique_deleteEdges_iff.mp hJ.1).1, hJ, hcs, hh1, hh2⟩
  have hlen : (selectedList g).length = min g.sources.card 4 := selectedList_length g
  obtain ⟨i1, hi1, hq1_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hq1)
  obtain ⟨i2, hi2, hq2_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hq2)
  have hine : i1 ≠ i2 := fun h => by
    apply hne
    rw [← hq1_eq, ← hq2_eq]
    congr 1
  -- Reusable cover dispatcher for any pair (qa, qb) with bitA ∨ bitB
  have hdispatch : ∀ {L : List (ColorRule V)} {qa qb : Finset V}
      (hqa : qa ∈ g.sources) (hqb : qb ∈ g.sources)
      (pa pb : Finset (Finset V)) (ba bb : Bool),
      qa ≠ qb → checkSources lt J = {qa, qb} →
      ¬ Disjoint (triEdges J) (centralGateSet lt g.center qa) →
      ¬ Disjoint (triEdges J) (centralGateSet lt g.center qb) →
      qb ∈ pa → qa ∈ pb →
      (ba = true → centralRuleFor lt hg hqa pa ∈ L) →
      (bb = true → centralRuleFor lt hg hqb pb ∈ L) →
      (ba = true ∨ bb = true) →
      ¬ Disjoint (triEdges J) (firedEdges L c) := by
    intro L qa qb hqa hqb pa pb ba bb hne' hcs' hhA hhB hbp hap hLA hLB hor
    rcases hor with hba | hbb
    · exact lift_single_rule_hit (hLA hba)
        (centralRuleFor_covers lt hg hqa hqb hne' hbp hJ hcs' hhA huncov)
    · exact lift_single_rule_hit (hLB hbb)
        (centralRuleFor_covers lt hg hqb hqa hne'.symm hap hJ (hcs'.trans (Finset.pair_comm _ _)) hhB huncov)
  have hlen_cases : (selectedList g).length = 2 ∨ (selectedList g).length = 3 ∨
      (selectedList g).length = 4 := by omega
  rcases hlen_cases with h2 | h3 | h4
  · -- Length 2
    unfold centralGroupRules
    rw [dif_pos h2]
    unfold centralGroupRules2
    let q0 := (selectedList g)[0]'(by omega)
    let q1 := (selectedList g)[1]'(by omega)
    have hq0_g : q0 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
    have hq1_g : q1 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
    have hidx : (i1 = 0 ∧ i2 = 1) ∨ (i1 = 1 ∧ i2 = 0) := by omega
    rcases hidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h01 : centralAdjB lt g ((selectedList g)[0]'(by omega)) ((selectedList g)[1]'(by omega)) = true :=
        centralAdjB_eq_true.mpr (by rw [hq1_eq, hq2_eq]; exact hadj12)
      simp only [h01, ↓reduceIte]
      have hq1' : q0 = q₁ := hq1_eq
      have hq2' : q1 = q₂ := hq2_eq
      exact centralRuleFor_covers lt hg hq0_g hq1_g
        (by rw [hq1', hq2']; exact hne) (Finset.mem_singleton_self q1) hJ
        (by rw [hq1', hq2']; exact hcs) (by rw [hq1']; exact hh1) huncov
    · have h01 : centralAdjB lt g ((selectedList g)[0]'(by omega)) ((selectedList g)[1]'(by omega)) = true :=
        centralAdjB_eq_true.mpr (centralAdj_symm (by rw [hq1_eq, hq2_eq]; exact hadj12))
      simp only [h01, ↓reduceIte]
      have hq1' : q1 = q₁ := hq1_eq
      have hq2' : q0 = q₂ := hq2_eq
      exact centralRuleFor_covers lt hg hq0_g hq1_g
        (by rw [hq1', hq2']; exact hne.symm) (Finset.mem_singleton_self q1) hJ
        (by rw [hq1', hq2']; exact hcs.trans (Finset.pair_comm q₁ q₂))
        (by rw [hq2']; exact hh2) huncov
  · -- Length 3
    have hnot2 : ¬ ((selectedList g).length = 2) := by omega
    unfold centralGroupRules
    rw [dif_neg hnot2, dif_pos h3]
    unfold centralGroupRules3
    set q0 := (selectedList g)[0]'(by omega)
    set q1 := (selectedList g)[1]'(by omega)
    set q2 := (selectedList g)[2]'(by omega)
    have hq0_g : q0 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
    have hq1_g : q1 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
    have hq2_g : q2 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
    set t := threeCoverBits (centralAdjB lt g q0 q1) (centralAdjB lt g q0 q2)
      (centralAdjB lt g q1 q2) (triangleFree_3 hg q0 q1 q2)
    have ⟨hab_cov, hac_cov, hbc_cov, _⟩ :=
      threeCoverBits_spec (centralAdjB lt g q0 q1) (centralAdjB lt g q0 q2)
        (centralAdjB lt g q1 q2) (triangleFree_3 hg q0 q1 q2)
    have h12_eq : ∀ {a b : Finset V}, q₁ = a → q₂ = b →
        a ≠ b ∧ CentralAdj lt g a b ∧ checkSources lt J = {a, b} ∧
        ¬ Disjoint (triEdges J) (centralGateSet lt g.center a) ∧
        ¬ Disjoint (triEdges J) (centralGateSet lt g.center b) := by
      rintro a b rfl rfl; exact ⟨hne, hadj12, hcs, hh1, hh2⟩
    set p0 := centralPartners lt g q0 {q1, q2}
    set p1 := centralPartners lt g q1 {q0, q2}
    set p2 := centralPartners lt g q2 {q0, q1}
    have hi1c : i1 = 0 ∨ i1 = 1 ∨ i1 = 2 := by omega
    have hi2c : i2 = 0 ∨ i2 = 1 ∨ i2 = 2 := by omega
    rcases hi1c with rfl | rfl | rfl <;> rcases hi2c with rfl | rfl | rfl
    · exact (hine rfl).elim
    · obtain ⟨h01ne, h01a, h01c, hh0, hh1'⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq0_g hq1_g p0 p1 t.1 t.2.1 h01ne h01c hh0 hh1'
        (mem_centralPartners_iff.mpr ⟨by simp, h01a⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm h01a⟩)
        (fun h => by simp [h]) (fun h => by simp [h]) (hab_cov (centralAdjB_eq_true.mpr h01a))
    · obtain ⟨h02ne, h02a, h02c, hh0, hh2'⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq0_g hq2_g p0 p2 t.1 t.2.2 h02ne h02c hh0 hh2'
        (mem_centralPartners_iff.mpr ⟨by simp, h02a⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm h02a⟩)
        (fun h => by simp [h]) (fun h => by simp [h]) (hac_cov (centralAdjB_eq_true.mpr h02a))
    · obtain ⟨h10ne, h10a, h10c, hh1', hh0⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq1_g hq0_g p1 p0 t.2.1 t.1 h10ne h10c hh1' hh0
        (mem_centralPartners_iff.mpr ⟨by simp, h10a⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm h10a⟩)
        (fun h => by simp [h]) (fun h => by simp [h])
        (Or.symm (hab_cov (centralAdjB_eq_true.mpr (centralAdj_symm h10a))))
    · exact (hine rfl).elim
    · obtain ⟨h12ne, h12a, h12c, hh1', hh2'⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq1_g hq2_g p1 p2 t.2.1 t.2.2 h12ne h12c hh1' hh2'
        (mem_centralPartners_iff.mpr ⟨by simp, h12a⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm h12a⟩)
        (fun h => by simp [h]) (fun h => by simp [h]) (hbc_cov (centralAdjB_eq_true.mpr h12a))
    · obtain ⟨h20ne, h20a, h20c, hh2', hh0⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq2_g hq0_g p2 p0 t.2.2 t.1 h20ne h20c hh2' hh0
        (mem_centralPartners_iff.mpr ⟨by simp, h20a⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm h20a⟩)
        (fun h => by simp [h]) (fun h => by simp [h])
        (Or.symm (hac_cov (centralAdjB_eq_true.mpr (centralAdj_symm h20a))))
    · obtain ⟨h21ne, h21a, h21c, hh2', hh1'⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq2_g hq1_g p2 p1 t.2.2 t.2.1 h21ne h21c hh2' hh1'
        (mem_centralPartners_iff.mpr ⟨by simp, h21a⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm h21a⟩)
        (fun h => by simp [h]) (fun h => by simp [h])
        (Or.symm (hbc_cov (centralAdjB_eq_true.mpr (centralAdj_symm h21a))))
    · exact (hine rfl).elim
  · -- Length 4
    have hnot2 : ¬ ((selectedList g).length = 2) := by omega
    have hnot3 : ¬ ((selectedList g).length = 3) := by omega
    unfold centralGroupRules
    rw [dif_neg hnot2, dif_neg hnot3,
      dif_pos h4]
    unfold centralGroupRules4
    set q0 := (selectedList g)[0]'(by omega)
    set q1 := (selectedList g)[1]'(by omega)
    set q2 := (selectedList g)[2]'(by omega)
    set q3 := (selectedList g)[3]'(by omega)
    have hq0_g : q0 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
    have hq1_g : q1 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
    have hq2_g : q2 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
    have hq3_g : q3 ∈ g.sources := selectedSet_subset g (by rw [selectedSet, List.mem_toFinset]; exact List.getElem_mem _)
    let cg : TuzaContacts.Graph :=
      ⟨centralAdjB lt g q0 q1, centralAdjB lt g q0 q2, centralAdjB lt g q0 q3,
       centralAdjB lt g q1 q2, centralAdjB lt g q1 q3, centralAdjB lt g q2 q3⟩
    let t := fourCoverBits cg (triangleFree_4 hg q0 q1 q2 q3)
    have ⟨hab_cov, hac_cov, had_cov, hbc_cov, hbd_cov, hcd_cov, _⟩ :=
      fourCoverBits_spec cg (triangleFree_4 hg q0 q1 q2 q3)
    have h12_eq : ∀ {a b : Finset V}, q₁ = a → q₂ = b →
        a ≠ b ∧ CentralAdj lt g a b ∧ checkSources lt J = {a, b} ∧
        ¬ Disjoint (triEdges J) (centralGateSet lt g.center a) ∧
        ¬ Disjoint (triEdges J) (centralGateSet lt g.center b) := by
      rintro a b rfl rfl; exact ⟨hne, hadj12, hcs, hh1, hh2⟩
    set p0 := centralPartners lt g q0 {q1, q2, q3}
    set p1 := centralPartners lt g q1 {q0, q2, q3}
    set p2 := centralPartners lt g q2 {q0, q1, q3}
    set p3 := centralPartners lt g q3 {q0, q1, q2}
    have hi1c : i1 = 0 ∨ i1 = 1 ∨ i1 = 2 ∨ i1 = 3 := by omega
    have hi2c : i2 = 0 ∨ i2 = 1 ∨ i2 = 2 ∨ i2 = 3 := by omega
    rcases hi1c with rfl | rfl | rfl | rfl <;> rcases hi2c with rfl | rfl | rfl | rfl
    · exact (hine rfl).elim
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq0_g hq1_g p0 p1 t.1 t.2.1 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (hab_cov (centralAdjB_eq_true.mpr ha))
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq0_g hq2_g p0 p2 t.1 t.2.2.1 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (hac_cov (centralAdjB_eq_true.mpr ha))
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq0_g hq3_g p0 p3 t.1 t.2.2.2 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (had_cov (centralAdjB_eq_true.mpr ha))
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq1_g hq0_g p1 p0 t.2.1 t.1 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (Or.symm (hab_cov (centralAdjB_eq_true.mpr (centralAdj_symm ha))))
    · exact (hine rfl).elim
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq1_g hq2_g p1 p2 t.2.1 t.2.2.1 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (hbc_cov (centralAdjB_eq_true.mpr ha))
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq1_g hq3_g p1 p3 t.2.1 t.2.2.2 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (hbd_cov (centralAdjB_eq_true.mpr ha))
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq2_g hq0_g p2 p0 t.2.2.1 t.1 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (Or.symm (hac_cov (centralAdjB_eq_true.mpr (centralAdj_symm ha))))
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq2_g hq1_g p2 p1 t.2.2.1 t.2.1 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (Or.symm (hbc_cov (centralAdjB_eq_true.mpr (centralAdj_symm ha))))
    · exact (hine rfl).elim
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq2_g hq3_g p2 p3 t.2.2.1 t.2.2.2 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (hcd_cov (centralAdjB_eq_true.mpr ha))
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq3_g hq0_g p3 p0 t.2.2.2 t.1 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (Or.symm (had_cov (centralAdjB_eq_true.mpr (centralAdj_symm ha))))
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq3_g hq1_g p3 p1 t.2.2.2 t.2.1 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (Or.symm (hbd_cov (centralAdjB_eq_true.mpr (centralAdj_symm ha))))
    · obtain ⟨hne', ha, hc', hhA, hhB⟩ := h12_eq hq1_eq.symm hq2_eq.symm
      exact hdispatch hq3_g hq2_g p3 p2 t.2.2.2 t.2.2.1 hne' hc' hhA hhB
        (mem_centralPartners_iff.mpr ⟨by simp, ha⟩)
        (mem_centralPartners_iff.mpr ⟨by simp, centralAdj_symm ha⟩)
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (fun h => by dsimp only [t, cg, q0, q1, q2, q3] at h; simp [h])
        (Or.symm (hcd_cov (centralAdjB_eq_true.mpr (centralAdj_symm ha))))
    · exact (hine rfl).elim
