-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.delta_ge4_set_aside_center_mem
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:43:37.766234+00:00
-- url     : https://prove2.me/submissions/089c91a6-5ec9-4682-94af-bc50112f2da8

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
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2
import Theorems.hex_60.hex_87.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isFreePage_iff_exists_freeApex
import Theorems.hex_08.hex_2c.Thm_TuzaBelowEightThirds_TuzaEndToEnd_untouched_boundary_source_and_free_page
import Theorems.hex_29.hex_96.Thm_TuzaBelowEightThirds_TuzaEndToEnd_repeated_source_no_untouched_boundary
import Theorems.hex_28.hex_9a.Thm_TuzaBelowEightThirds_TuzaEndToEnd_corresponding_side_lemma_graph
import Theorems.hex_cc.hex_35.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_link_no_set_aside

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

theorem zeroFreePageSources_eq_zeroFreeSources [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) :
    zeroFreePageSources G lt.O lt.A lt.P = zeroFreeSources lt := by
  classical
  ext q
  simp only [zeroFreePageSources, zeroFreeSources, Finset.mem_filter, LexTriple.Q]
  constructor
  · rintro ⟨hq, hno⟩
    refine ⟨hq, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hno ?_⟩
    exact ⟨freePageOf lt.O q x, (isFreePageA_iff_isFreePage hq).mpr (mem_freeApices_iff.mp hx)⟩
  · rintro ⟨hq, hemp⟩
    refine ⟨hq, fun ⟨F, hFA⟩ => ?_⟩
    obtain ⟨x, hx, _⟩ := isFreePage_iff_exists_freeApex.mp ((isFreePageA_iff_isFreePage hq).mp hFA)
    rw [hemp] at hx
    exact Finset.notMem_empty x hx

end BridgeLemmas


section SetAsideExclusions

variable {V : Type*} [DecidableEq V]


end SetAsideExclusions


section CheckRules

variable {V : Type*} [DecidableEq V]


end CheckRules


section SetAsideCap

variable {V : Type*} [DecidableEq V]


/-- Every set-aside boundary triangle `T` has its `boundarySource` in `singleSources lt`. -/
theorem set_aside_source_single [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V} (hT : IsSetAsideBoundary G lt.O lt.A lt.P T) :
    boundarySource lt.O lt.P T ∈ singleSources lt := by
  classical
  have hspec := untouched_boundary_source_and_free_page lt hT.1 hT.2.1
  have hqQ : boundarySource lt.O lt.P T ∈ lt.Q := hspec.1
  have hnot_rep : boundarySource lt.O lt.P T ∉ repeatedSources lt :=
    fun hrep => repeated_source_no_untouched_boundary lt hT.1 hT.2.1 hrep
  have hnot_zero : boundarySource lt.O lt.P T ∉ zeroFreeSources lt := by
    intro h0
    rw [← zeroFreePageSources_eq_zeroFreeSources lt] at h0
    exact (Finset.mem_filter.mp h0).2 hspec.2.2.1
  have hpart := Q_eq_source_partition lt
  rw [hpart, Finset.mem_union, Finset.mem_union] at hqQ
  rcases hqQ with (h0 | hs) | hr
  · exact (hnot_zero h0).elim
  · exact hs
  · exact (hnot_rep hr).elim


end SetAsideCap


end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt) (hge4 : 4 ≤ g.sources.card)
    {T : Finset V} (hT : IsSetAsideBoundary G lt.O lt.A lt.P T)
    (hdisj : Disjoint (triEdges T) (crossCoveredGates lt))
    (hqg : boundarySource lt.O lt.P T ∈ g.sources) :
    g.center ∈ triEdges (posOfBoundary lt.O lt.A T) := by
  classical
  set q := boundarySource lt.O lt.P T
  set R' := posOfBoundary lt.O lt.A T
  have hqs : q ∈ singleSources lt := set_aside_source_single lt hT
  have hqQ : q ∈ lt.Q := singleSources_subset_Q lt hqs
  have hnp : ¬ IsPrivateSource lt q := private_link_no_set_aside lt hT
  have hc : g.center ∈ singleSides lt q := (greedyGroups_spec lt).center_mem_each g hg q hqg
  obtain ⟨a, b, z, x, hab, haz, hbz, hax, hbx, _, hq_eq, hbase, hgates, hverts, hapex,
      hfree, _, hsides, hce, _⟩ := single_source_group_destruct hqs hc
  obtain ⟨_, _, hcg, hncg, _⟩ :=
    central_noncentral_sets_eq hab hax hbx hverts hapex hsides
  rw [← hce] at hcg hncg
  -- Extract the unique shared blue edge `e_u` of `T` and `q` (which lies on an unpaired root)
  obtain ⟨g_e, e_u, rho, hET, hg_A, ⟨R_u, hRu_unp, heu_Ru⟩, _, hrho_not⟩ := hT.1.2
  have hspec := untouched_boundary_source_and_free_page lt hT.1 hT.2.1
  have hmeet := hspec.2.1
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨ed, hedT, hedq⟩ := hmeet
  have hed_eq : ed = e_u := by
    rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hedT
    rcases hedT with rfl | rfl | rfl
    · exfalso
      have hdisj_qA := (isNClique_deleteEdges_iff.mp (lt.Q_pack_H.1 q hqQ)).2
      exact Finset.disjoint_left.mp hdisj_qA hedq (Finset.mem_sdiff.mp hg_A).1
    · rfl
    · exfalso
      exact hrho_not (triEdges_source_subset_E_init hqQ hedq)
  subst ed
  have heu_T : e_u ∈ triEdges T := by rw [hET]; simp
  have heu_gate : e_u ∈ sourceGates lt.O q :=
    Finset.mem_inter.mpr ⟨hedq, mem_packEdges_iff.mpr ⟨R_u, unpairedRoots_subset _ _ hRu_unp, heu_Ru⟩⟩
  -- Helper: membership of `g` in the `delta >= 4` filter of `greedyGroups lt`
  have hg_f : g ∈ ((greedyGroups lt).filter (fun g' => decide (4 ≤ g'.sources.card))).toFinset := by
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hg, decide_eq_true hge4⟩
  -- `q` must be in `selectedSet g`, else `sourceGates lt.O q ⊆ crossCoveredGates lt`
  have hq_sel : q ∈ selectedSet g := by
    by_contra hnot_sel
    have hq_unsel : q ∈ unselectedSet g := Finset.mem_sdiff.mpr ⟨hqg, hnot_sel⟩
    have heu_cc : e_u ∈ crossCoveredGates lt := by
      unfold crossCoveredGates
      refine Finset.mem_biUnion.mpr ⟨g, hg_f, Finset.mem_union_left _ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨q, hq_unsel, heu_gate⟩
    exact Finset.disjoint_left.mp hdisj heu_T heu_cc
  -- `e_u` cannot lie in `noncentralGateSet lt g.center q`, else `e_u ∈ crossCoveredGates lt`
  have heu_not_nc : e_u ∉ noncentralGateSet lt g.center q := by
    intro hmem
    have heu_cc : e_u ∈ crossCoveredGates lt := by
      unfold crossCoveredGates
      refine Finset.mem_biUnion.mpr ⟨g, hg_f, Finset.mem_union_right _ ?_⟩
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_sel, hnp⟩, hmem⟩
    exact Finset.disjoint_left.mp hdisj heu_T heu_cc
  -- Therefore `e_u = s(a, z)` (the central gate of `q`)
  have heu_az : e_u = s(a, z) := by
    rw [hgates, Finset.mem_insert, Finset.mem_singleton] at heu_gate
    rcases heu_gate with h | h
    · exact h
    · exact (heu_not_nc (by rw [hncg, h]; simp)).elim
  have haz_Ru : s(a, z) ∈ triEdges R_u := heu_az ▸ heu_Ru
  -- Since `q ∈ links`, `q` meets a paired root `R`, which must hold the OTHER gate `s(b, z)`
  obtain ⟨R, hRp, hqR⟩ := (mem_links_iff.mp hT.2.2).2
  rw [Finset.not_disjoint_iff] at hqR
  obtain ⟨eg, heg_q, heg_R⟩ := hqR
  have heg_gate : eg ∈ sourceGates lt.O q :=
    Finset.mem_inter.mpr ⟨heg_q, mem_packEdges_iff.mpr ⟨R, pairedRoots_subset _ _ hRp, heg_R⟩⟩
  have hbz_R : s(b, z) ∈ triEdges R := by
    rw [hgates, Finset.mem_insert, Finset.mem_singleton] at heg_gate
    rcases heg_gate with h | h
    · exfalso
      have haz_R : s(a, z) ∈ triEdges R := h ▸ heg_R
      have hReq := owner_eq_of_mem_triEdges lt.valid.O_pack
        (unpairedRoots_subset _ _ hRu_unp) (pairedRoots_subset _ _ hRp) haz_Ru haz_R
      exact (Finset.mem_sdiff.mp hRu_unp).2 (hReq ▸ hRp)
    · exact h ▸ heg_R
  -- Apply `corresponding_side_lemma_graph` with `(a', b') = (b, a)`
  have ⟨hax_R', _⟩ := corresponding_side_lemma_graph lt hT rfl rfl hab.symm hbz haz
    (hq_eq.trans (Finset.insert_comm a b {z}))
    (by rw [hbase, Sym2.eq_swap])
    (hverts.trans (Finset.pair_comm a b))
    hfree hRp hbz_R
  exact hce ▸ hax_R'
