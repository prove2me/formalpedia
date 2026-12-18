-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.repeated_source_no_untouched_boundary
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:40.099978+00:00
-- url     : https://prove2.me/submissions/0637a542-a9be-4a26-9703-31878644f032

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Theorems.hex_7c.hex_e8.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_meets_source_iff_blue
import Theorems.hex_08.hex_2c.Thm_TuzaBelowEightThirds_TuzaEndToEnd_untouched_boundary_source_and_free_page

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section BridgeLemmas

variable {V : Type*} [DecidableEq V]


theorem isFreePageA_iff_isFreePage {G : SimpleGraph V} {lt : LexTriple G}
    {q F : Finset V} (hq : q ∈ lt.Q) :
    IsFreePageA G lt.O lt.A lt.P q F ↔ IsFreePage lt q F := by
  have hred : redCount lt.O q = 1 := (mem_Q_iff.mp hq).2
  have hbase_eq : sourceBaseSet lt.O q = {sourceBase lt.O q hred} :=
    sourceBaseSet_eq_singleton hred
  constructor
  · rintro ⟨hFH, e, heq, heRed, heF, hother⟩
    have he_in_base : e ∈ sourceBaseSet lt.O q := Finset.mem_sdiff.mpr ⟨heq, heRed⟩
    rw [hbase_eq, Finset.mem_singleton] at he_in_base
    refine ⟨hq, hFH, ?_, ?_⟩
    · rw [hbase_eq, Finset.singleton_subset_iff, ← he_in_base]
      exact heF
    · intro e' he'
      rw [Finset.mem_sdiff, hbase_eq, Finset.mem_singleton, ← he_in_base] at he'
      exact Finset.mem_sdiff.mpr (hother e' he'.1 he'.2)
  · rintro ⟨_, hFH, hbase_sub, hsides⟩
    refine ⟨hFH, sourceBase lt.O q hred, sourceBase_mem_triEdges hred,
      sourceBase_isRed hred, hbase_sub (by rw [hbase_eq]; simp), ?_⟩
    intro e' he'F he'ne
    have hmem : e' ∈ triEdges F \ sourceBaseSet lt.O q := by
      rw [hbase_eq]
      exact Finset.mem_sdiff.mpr ⟨he'F, by simp [he'ne]⟩
    exact Finset.mem_sdiff.mp (hsides hmem)


end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]

/-- Helper: four elements inside a 3-element finset cannot be pairwise distinct. -/
 theorem fourth_eq_in_triple_local {T : Finset V} {y w b z : V}
    (hT : T.card = 3) (hy : y ∈ T) (hw : w ∈ T) (hb : b ∈ T) (hz : z ∈ T)
    (hyw : y ≠ w) (hyb : y ≠ b) (hyz : y ≠ z) (hbz : b ≠ z) :
    w = b ∨ w = z := by
  by_contra h
  push Not at h
  have hsub : ({y, w, b, z} : Finset V) ⊆ T := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({y, w, b, z} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbz]
    · simp [h.1, h.2]
    · simp [hyw, hyb, hyz]
  have hle := Finset.card_le_card hsub
  omega


/-- Helper: the outer gate `g` of a boundary triangle lies in `outerPageOf (posOfBoundary T)`
and differs from its spine. -/
 theorem boundary_outerGate_mem_outerPage [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hT : IsBoundaryTri G lt.O lt.A lt.P T)
    {g e rho : Sym2 V} (hET : triEdges T = {g, e, rho})
    (hg : g ∈ packEdges lt.A \ packEdges lt.O)
    (heNotA : e ∉ packEdges lt.A)
    (hrho : rho ∉ E_init G lt.O lt.A (Q lt.O lt.P)) :
    g ∈ triEdges (outerPageOf lt.O lt.A (posOfBoundary lt.O lt.A T)) ∧
    g ≠ spineOf lt.O lt.A (posOfBoundary_spec lt hT).1 := by
  have hspec := posOfBoundary_spec lt hT
  have hm := hspec.2.1
  rw [Finset.not_disjoint_iff] at hm
  obtain ⟨x, hxT, hxAR⟩ := hm
  have hxA : x ∈ packEdges lt.A :=
    mem_packEdges_iff.mpr ⟨_, outerPageOf_mem hspec.1, hxAR⟩
  have hrhoNotA : rho ∉ packEdges lt.A := fun h =>
    hrho (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxT
  have hgAR : g ∈ triEdges (outerPageOf lt.O lt.A (posOfBoundary lt.O lt.A T)) := by
    rcases hxT with rfl | rfl | rfl
    · exact hxAR
    · exact (heNotA hxA).elim
    · exact (hrhoNotA hxA).elim
  refine ⟨hgAR, fun hEq => ?_⟩
  have hsp_R := (Finset.mem_inter.mp (spineOf_mem_spineEdgeSet hspec.1)).1
  have hsp_O : spineOf lt.O lt.A hspec.1 ∈ packEdges lt.O :=
    mem_packEdges_iff.mpr ⟨_, pairedRoots_subset _ _ hspec.1, hsp_R⟩
  exact (Finset.mem_sdiff.mp hg).2 (hEq ▸ hsp_O)


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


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
    (lt : LexTriple G) {Theta : Finset V}
    (hTheta : IsBoundaryTri G lt.O lt.A lt.P Theta)
    (hR'_unt : posOfBoundary lt.O lt.A Theta ∈ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P)) :
    boundarySource lt.O lt.P Theta ∉ repeatedSources lt := by
  intro hq_rep
  set q := boundarySource lt.O lt.P Theta
  set R' := posOfBoundary lt.O lt.A Theta
  have hR'p : R' ∈ pairedRoots lt.O lt.A := untouchedPairedRoots_subset _ _ _ hR'_unt
  have hR'O : R' ∈ lt.O := pairedRoots_subset _ _ hR'p
  have hR'_card : R'.card = 3 := (lt.valid.O_pack.1 R' hR'O).card_eq
  set A_R' := outerPageOf lt.O lt.A R'
  have hAR'_mem : A_R' ∈ lt.A := outerPageOf_mem hR'p
  have hAR'_card : A_R'.card = 3 := (lt.valid.A_pack.1 A_R' hAR'_mem).card_eq
  set s' := spineOf lt.O lt.A hR'p
  have hs'_sp := Finset.mem_inter.mp (spineOf_mem_spineEdgeSet hR'p)
  have hs'_R' : s' ∈ triEdges R' := hs'_sp.1
  have hs'_AR' : s' ∈ triEdges A_R' := hs'_sp.2
  have hs'_K : s' ∈ packEdges lt.K :=
    mem_packEdges_iff.mpr ⟨A_R', lt.A_subset_K hAR'_mem, hs'_AR'⟩
  have hspec := untouched_boundary_source_and_free_page lt hTheta hR'_unt
  have hqQ : q ∈ lt.Q := hspec.1
  obtain ⟨g, e, rho, hET, _, hgr, her, hg, _, _, hrho, heO, heNotA, _, _, _, _⟩ :=
    hTheta.edges_props
  have ⟨hg_AR', hg_ne_s'⟩ := boundary_outerGate_mem_outerPage lt hTheta hET hg heNotA hrho
  have he_q : e ∈ triEdges q :=
    (boundary_meets_source_iff_blue lt hET hg hrho hqQ).mp hspec.2.1
  have he_gate : e ∈ sourceGates lt.O q := Finset.mem_inter.mpr ⟨he_q, heO⟩
  obtain ⟨b, a, z, hba, hbz, haz, rfl, hq_eq, _, hbase, _, hverts, _, hred_ba, _, _⟩ :=
    source_destruct_of_gate (lt.Q_pack_G.1 q hqQ).card_eq (mem_Q_iff.mp hqQ).2 he_gate
  have hab : a ≠ b := hba.symm
  have hq_abz : q = {a, b, z} := hq_eq.trans (Finset.insert_comm b a {z})
  have hbase_ab : sourceBaseSet lt.O q = {s(a, b)} := by rw [hbase, Sym2.eq_swap]
  have hverts_ab : sourceBaseVerts lt.O q = {a, b} := hverts.trans (Finset.pair_comm b a)
  have hred_ab : isRed lt.O s(a, b) := by simpa [Sym2.eq_swap] using hred_ba
  -- Extract two distinct free apices x1 ≠ x2 of q
  have hcard2 : 2 ≤ (freeApices lt q).card := (Finset.mem_filter.mp hq_rep).2
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (freeApices lt q).card)
  obtain ⟨hx1a, hx1b, hx1z, hF1_eq, hF1_E, _, hax1_f, hbx1_f⟩ :=
    freePage_destruct hq_abz hbase_ab hverts_ab hab hx1
  obtain ⟨hx2a, hx2b, hx2z, hF2_eq, hF2_E, _, hax2_f, hbx2_f⟩ :=
    freePage_destruct hq_abz hbase_ab hverts_ab hab hx2
  -- Both free pages must meet R' on one of their blue sides
  have hmeet_side : ∀ (xi : V), xi ∈ freeApices lt q →
      triEdges (freePageOf lt.O q xi) = {s(a, b), s(a, xi), s(b, xi)} →
      s(a, xi) ∈ triEdges R' ∨ s(b, xi) ∈ triEdges R' := by
    intro xi hxi hEi
    have hFiA : IsFreePageA G lt.O lt.A lt.P q (freePageOf lt.O q xi) :=
      (isFreePageA_iff_isFreePage hqQ).mpr (mem_freeApices_iff.mp hxi)
    have hnd := hspec.2.2.2.2 _ hFiA
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨ed, hedF, hedR'⟩ := hnd
    rw [hEi, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hedF
    rcases hedF with rfl | rfl | rfl
    · exact (hred_ab (mem_packEdges_iff.mpr ⟨R', hR'O, hedR'⟩)).elim
    · exact Or.inl hedR'
    · exact Or.inr hedR'
  have hm1 := hmeet_side x1 hx1 hF1_E
  have hm2 := hmeet_side x2 hx2 hF2_E
  have hab_not_R' : ¬ (a ∈ R' ∧ b ∈ R') := fun ⟨haR', hbR'⟩ =>
    hred_ab (mem_packEdges_iff.mpr ⟨R', hR'O, mem_triEdges_mk_iff.mpr ⟨haR', hbR', hab⟩⟩)
  -- Force s' = s(x1, x2)
  have hs'_eq : s' = s(x1, x2) := by
    have hstep : ∀ vStar : V, vStar ≠ x1 → vStar ≠ x2 →
        s(vStar, x1) ∈ triEdges R' → s(vStar, x2) ∈ triEdges R' →
        s(vStar, x1) ∉ packEdges lt.K → s(vStar, x2) ∉ packEdges lt.K → s' = s(x1, x2) := by
      intro vStar hv1 hv2 h1R' h2R' h1f h2f
      have hsub : ({vStar, x1, x2} : Finset V) ⊆ R' := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (mem_triEdges_mk_iff.mp h1R').1
        · exact (mem_triEdges_mk_iff.mp h1R').2.1
        · exact (mem_triEdges_mk_iff.mp h2R').2.1
      have hcard3 : ({vStar, x1, x2} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hx12]
        simp [hv1, hv2]
      have hReq : R' = {vStar, x1, x2} :=
        (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hE3 : triEdges R' = {s(vStar, x1), s(vStar, x2), s(x1, x2)} :=
        hReq ▸ triEdges_triple hv1 hv2 hx12
      rw [hE3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs'_R'
      rcases hs'_R' with h | h | h
      · exact (h1f (h ▸ hs'_K)).elim
      · exact (h2f (h ▸ hs'_K)).elim
      · exact h
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact hstep a hx1a.symm hx2a.symm h1 h2 (Finset.mem_sdiff.mp hax1_f).2 (Finset.mem_sdiff.mp hax2_f).2
    · exact (hab_not_R' ⟨(mem_triEdges_mk_iff.mp h1).1, (mem_triEdges_mk_iff.mp h2).1⟩).elim
    · exact (hab_not_R' ⟨(mem_triEdges_mk_iff.mp h2).1, (mem_triEdges_mk_iff.mp h1).1⟩).elim
    · exact hstep b hx1b.symm hx2b.symm h1 h2 (Finset.mem_sdiff.mp hbx1_f).2 (Finset.mem_sdiff.mp hbx2_f).2
  -- Destruct A_R' around spine s(x1, x2)
  have hs'_AR'2 : s(x1, x2) ∈ triEdges A_R' := hs'_eq ▸ hs'_AR'
  obtain ⟨w, _, hx1w, hx2w, hAR'_eq, hAR'_E⟩ := tri_destruct_of_mem_triEdges hAR'_card hs'_AR'2
  have hg_cases : g = s(x1, w) ∨ g = s(x2, w) := by
    rw [hAR'_E, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hg_AR'
    rcases hg_AR' with h | h | h
    · exact (hg_ne_s' (h.trans hs'_eq.symm)).elim
    · exact Or.inl h
    · exact Or.inr h
  -- Eliminate g = s(xi, w) for both xi ∈ {x1, x2}
  have hclose : ∀ xi : V, xi ≠ b → xi ≠ z → xi ≠ w →
      isBlue lt.O s(b, xi) → g = s(xi, w) → False := by
    intro xi hxib hxiz hxiw hblue hg_eq
    have hg_Th : s(xi, w) ∈ triEdges Theta := by rw [← hg_eq, hET]; simp
    have he_Th : s(b, z) ∈ triEdges Theta := by rw [hET]; simp
    have hxi_Th := (mem_triEdges_mk_iff.mp hg_Th).1
    have hw_Th := (mem_triEdges_mk_iff.mp hg_Th).2.1
    have hb_Th := (mem_triEdges_mk_iff.mp he_Th).1
    have hz_Th := (mem_triEdges_mk_iff.mp he_Th).2.1
    rcases fourth_eq_in_triple_local hTheta.1.card_eq hxi_Th hw_Th hb_Th hz_Th
        hxiw hxib hxiz hbz with rfl | rfl
    · have hg_red : isRed lt.O s(xi, w) := hg_eq ▸ (Finset.mem_sdiff.mp hg).2
      rw [Sym2.eq_swap] at hg_red
      exact hg_red hblue
    · have hsub : ({xi, b, w} : Finset V) ⊆ Theta := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      have hcard3 : ({xi, b, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbz]
        simp [hxib, hxiz]
      have hTh_card : Theta.card = 3 := hTheta.1.card_eq
      have hTh_eq : Theta = {xi, b, w} :=
        (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hrho_mem : rho ∈ triEdges ({xi, b, w} : Finset V) := by
        rw [← hTh_eq, hET]; simp
      rw [triEdges_triple hxib hxiz hbz, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_singleton] at hrho_mem
      rcases hrho_mem with rfl | rfl | rfl
      · rw [Sym2.eq_swap] at hrho
        exact hrho (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hblue)))
      · exact hgr hg_eq
      · exact her rfl
  rcases hg_cases with hg1 | hg2
  · exact hclose x1 hx1b hx1z hx1w (Finset.mem_sdiff.mp hbx1_f).1 hg1
  · exact hclose x2 hx2b hx2z hx2w (Finset.mem_sdiff.mp hbx2_f).1 hg2
