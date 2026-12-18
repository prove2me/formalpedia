-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_unpaired_at_most_one_moving_per_source
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:45.558456+00:00
-- url     : https://prove2.me/submissions/c6dce80b-9341-431f-9829-632779fc7f39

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
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_b1.hex_5b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_edgesVertexDisjoint_mk_iff
import Theorems.hex_c0.hex_82.Thm_TuzaBelowEightThirds_TuzaEndToEnd_exists_common_vertex_of_mem_triEdges
import Theorems.hex_01.hex_94.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_tetOfPriv_spec

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G)
    {R q : Finset V} (hR : R ∈ unpairedRoots lt.O lt.A) (hq : q ∈ sec56_T lt) :
    (triEdges R ∩ sec56_movingEdges lt q).card ≤ 1 := by
  have hRO : R ∈ lt.O := unpairedRoots_subset lt.O lt.A hR
  have hRcard : R.card = 3 := (lt.valid.O_pack.1 R hRO).card_eq
  have hqS : q ∈ singleSources lt := sec56_T_subset_single lt hq
  have hqQ : q ∈ lt.Q := sec56_T_subset_Q lt hq
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hqS).2
  obtain ⟨a, b, z, hab, haz, hbz, hq_eq, _, hbase, hgates, hverts, hapex, _, _, _⟩ :=
    source_destruct (lt.Q_pack_G.1 q hqQ).card_eq (mem_Q_iff.mp hqQ).2
  have hx_mem : x ∈ freeApices lt q := by rw [hx_eq]; simp
  obtain ⟨hxa, hxb, hxz, _, _, _, _, _⟩ := freePage_destruct hq_eq hbase hverts hab hx_mem
  obtain ⟨hsp_eq, hsides_eq, _⟩ := singleSides_destruct hab hq_eq hbase hverts hx_eq
  have hmov_eq : sec56_movingEdges lt q = {s(a, z), s(b, z), s(a, x), s(b, x)} := by
    unfold sec56_movingEdges
    rw [hgates, hsides_eq]
    ext e; simp; tauto
  by_contra hgt
  have hlt : 1 < (triEdges R ∩ sec56_movingEdges lt q).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hene⟩ := Finset.one_lt_card.mp hlt
  rw [Finset.mem_inter] at he₁ he₂
  have hR_wing : R = {a, z, x} ∨ R = {b, z, x} := by
    have hnot_q : R ≠ q := by
      intro hEq; have h0 := redCount_of_mem hRO; rw [hEq] at h0
      have h1 := (mem_Q_iff.mp hqQ).2; omega
    have hnot_sp : R ≠ singlePage lt q := by
      intro hEq; have h0 := redCount_of_mem hRO; rw [hEq] at h0
      have h1 := (singlePage_isFreePage hqS).redCount_eq_one; omega
    have hq_card : q.card = 3 := (lt.Q_pack_G.1 q hqQ).card_eq
    have hsp_card : (singlePage lt q).card = 3 := (singlePage_isFreePage hqS).2.1.card_eq
    have htri_of_two : ∀ (u v w : V), u ≠ v → u ≠ w → v ≠ w →
        s(u, v) ∈ triEdges R → s(u, w) ∈ triEdges R → R = {u, v, w} := by
      intro u v w huv huw hvw h1 h2
      have hcard3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hvw]
        · simp [huv, huw]
      have hsub : ({u, v, w} : Finset V) ⊆ R := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact (mem_triEdges_mk_iff.mp h1).1
        · exact (mem_triEdges_mk_iff.mp h1).2.1
        · exact (mem_triEdges_mk_iff.mp h2).2.1
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hRcard, hcard3])).symm
    have hvdisj_contra : ∀ (p r c d : V), p ≠ c → p ≠ d → r ≠ c → r ≠ d →
        s(p, r) ∈ triEdges R → s(c, d) ∈ triEdges R → False := by
      intro p r c d hpc hpd hrc hrd h1 h2
      obtain ⟨w, hw1, hw2⟩ := exists_common_vertex_of_mem_triEdges hRcard h1 h2
      exact edgesVertexDisjoint_mk_iff.mpr ⟨hpc, hpd, hrc, hrd⟩ w ⟨hw1, hw2⟩
    rw [hmov_eq] at he₁ he₂
    have he1_m := he₁.2
    have he2_m := he₂.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1_m he2_m
    rcases he1_m with rfl | rfl | rfl | rfl <;> rcases he2_m with rfl | rfl | rfl | rfl
    · exact (hene rfl).elim
    · exact (hnot_q (eq_of_two_edges_in_tri hRcard hq_card hene he₁.1 he₂.1
        (sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp))
        (sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp)))).elim
    · exact Or.inl (htri_of_two a z x haz hxa.symm hxz.symm he₁.1 he₂.1)
    · exact (hvdisj_contra a z b x hab hxa.symm hbz.symm hxz.symm he₁.1 he₂.1).elim
    · exact (hnot_q (eq_of_two_edges_in_tri hRcard hq_card hene he₁.1 he₂.1
        (sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp))
        (sourceGates_subset_triEdges lt.O q (by rw [hgates]; simp)))).elim
    · exact (hene rfl).elim
    · exact (hvdisj_contra b z a x hab.symm hxb.symm haz.symm hxz.symm he₁.1 he₂.1).elim
    · exact Or.inr (htri_of_two b z x hbz hxb.symm hxz.symm he₁.1 he₂.1)
    · exact Or.inl (htri_of_two a z x haz hxa.symm hxz.symm he₂.1 he₁.1)
    · exact (hvdisj_contra a x b z hab haz hxb hxz he₁.1 he₂.1).elim
    · exact (hene rfl).elim
    · exact (hnot_sp (eq_of_two_edges_in_tri hRcard hsp_card hene he₁.1 he₂.1
        (by rw [← singleSides_union_base hqS, hsides_eq]; simp)
        (by rw [← singleSides_union_base hqS, hsides_eq]; simp))).elim
    · exact (hvdisj_contra b x a z hab.symm hbz hxa hxz he₁.1 he₂.1).elim
    · exact Or.inr (htri_of_two b z x hbz hxb.symm hxz.symm he₂.1 he₁.1)
    · exact (hnot_sp (eq_of_two_edges_in_tri hRcard hsp_card hene he₁.1 he₂.1
        (by rw [← singleSides_union_base hqS, hsides_eq]; simp)
        (by rw [← singleSides_union_base hqS, hsides_eq]; simp))).elim
    · exact (hene rfl).elim
  rw [sec56_T, Finset.mem_union] at hq
  rcases hq with hqPriv | hqSafe
  · have hspec := sec56_tetOfPriv_spec lt hqPriv
    have hzx_hinge : s(z, x) ∈ hingeEdgeSet lt q := by
      rw [hingeEdgeSet_eq_singleton hapex hx_eq]; simp
    have hzx_eq : s(z, x) = (sec56_tetOfPriv lt hqPriv).desig2 := by
      rw [hspec.2.2.2.2.2.2.2.2.1, Finset.mem_singleton] at hzx_hinge
      exact hzx_hinge
    have hred_zx : isRed lt.O s(z, x) := hzx_eq ▸ hspec.2.2.2.2.2.2.1
    have hzx_R : s(z, x) ∈ triEdges R := by
      rcases hR_wing with rfl | rfl
      · exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hxz.symm⟩
      · exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hxz.symm⟩
    exact hred_zx (mem_packEdges_iff.mpr ⟨R, hRO, hzx_R⟩)
  · have hsafe := (mem_Q_L_safe_iff hverts hapex hx_eq).mp hqSafe
    rw [sec56_unpairedRootsB_eq_unpairedRoots] at hsafe
    rcases hR_wing with rfl | rfl
    · exact hsafe.2.2.1 hR
    · exact hsafe.2.2.2 hR
