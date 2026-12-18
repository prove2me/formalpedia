-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.page_common_tail_choice
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:01.989159+00:00
-- url     : https://prove2.me/submissions/dbefde6d-aa70-41dc-99ca-90e5eac0eb30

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
import Theorems.hex_fe.hex_29.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_avail_nonempty

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q₁ q₂ : Finset V}
    (hTH : lt.H.IsNClique 3 J) (hdisj : Disjoint (triEdges J) (E_page lt))
    (hq1A : q₁ ∈ pageAvailSources lt) (hq2A : q₂ ∈ pageAvailSources lt) (hne : q₁ ≠ q₂)
    (d₁ : GateData lt J q₁) (d₂ : GateData lt J q₂) (htail : d₁.a = d₂.a) :
    (candApices lt q₁ \ J = candApices lt q₁) ∧
    (candApices lt q₂ \ J = candApices lt q₂) ∧
    ∃ y₁ ∈ candApices lt q₁ \ J, ∃ y₂ ∈ candApices lt q₂ \ J,
      Disjoint (triEdges (freePageOf lt.O q₁ y₁)) (triEdges (freePageOf lt.O q₂ y₂)) := by
  have hJG : G.IsNClique 3 J := (isNClique_deleteEdges_iff.mp hTH).1
  have hq1Q : q₁ ∈ lt.Q := pageAvailSources_subset_Q lt hq1A
  have hq2Q : q₂ ∈ lt.Q := pageAvailSources_subset_Q lt hq2A
  have hz12 : d₁.z ≠ d₂.z := by
    intro hEq
    have hm1 : s(d₁.a, d₁.z) ∈ triEdges q₁ :=
      sourceGates_subset_triEdges lt.O q₁ (by rw [d₁.hgates]; simp)
    have hm2 : s(d₁.a, d₁.z) ∈ triEdges q₂ := by
      rw [htail, hEq]
      exact sourceGates_subset_triEdges lt.O q₂ (by rw [d₂.hgates]; simp)
    exact hne (owner_eq_of_mem_triEdges lt.Q_pack_G hq1Q hq2Q hm1 hm2)
  have hJ_eq : J = {d₁.a, d₁.z, d₂.z} := by
    have hsub : ({d₁.a, d₁.z, d₂.z} : Finset V) ⊆ J := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (mem_triEdges_mk_iff.mp d₁.hgate_J).1
      · exact (mem_triEdges_mk_iff.mp d₁.hgate_J).2.1
      · exact (mem_triEdges_mk_iff.mp d₂.hgate_J).2.1
    have hcard3 : ({d₁.a, d₁.z, d₂.z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hz12]
      · simp [d₁.haz, htail ▸ d₂.haz]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hJG.card_eq])).symm
  have hno_loss1 : candApices lt q₁ \ J = candApices lt q₁ := by
    rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
    intro y hy hyJ
    have hyf : y ∈ freeApices lt q₁ := candApices_subset lt q₁ hy
    have hynotq := notMem_of_isFreePage_freePageOf (mem_freeApices_iff.mp hyf)
    rw [hJ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyJ
    rcases hyJ with rfl | rfl | rfl
    · exact hynotq d₁.a_mem
    · exact hynotq d₁.z_mem
    · obtain ⟨_, _, _, _, _, _, hay_free, _⟩ :=
        freePage_destruct d₁.hq_eq d₁.hbase d₁.hverts d₁.hab hyf
      apply (Finset.mem_sdiff.mp hay_free).2
      rw [htail]
      exact mem_packEdges_iff.mpr ⟨q₂, lt.Q_subset_K hq2Q,
        sourceGates_subset_triEdges lt.O q₂ (by rw [d₂.hgates]; simp)⟩
  have hno_loss2 : candApices lt q₂ \ J = candApices lt q₂ := by
    rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
    intro y hy hyJ
    have hyf : y ∈ freeApices lt q₂ := candApices_subset lt q₂ hy
    have hynotq := notMem_of_isFreePage_freePageOf (mem_freeApices_iff.mp hyf)
    rw [hJ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hyJ
    rcases hyJ with rfl | rfl | rfl
    · exact hynotq (htail ▸ d₂.a_mem)
    · obtain ⟨_, _, _, _, _, _, hay_free, _⟩ :=
        freePage_destruct d₂.hq_eq d₂.hbase d₂.hverts d₂.hab hyf
      apply (Finset.mem_sdiff.mp hay_free).2
      rw [← htail]
      exact mem_packEdges_iff.mpr ⟨q₁, lt.Q_subset_K hq1Q,
        sourceGates_subset_triEdges lt.O q₁ (by rw [d₁.hgates]; simp)⟩
    · exact hynotq d₂.z_mem
  refine ⟨hno_loss1, hno_loss2, ?_⟩
  have hdisj_of_ne : ∀ y₁ ∈ candApices lt q₁ \ J, ∀ y₂ ∈ candApices lt q₂ \ J,
      y₁ ≠ y₂ →
      Disjoint (triEdges (freePageOf lt.O q₁ y₁)) (triEdges (freePageOf lt.O q₂ y₂)) := by
    intro y₁ hy1 y₂ hy2 hyne
    by_contra hcoll
    have hcls := freePage_collision_classification hq1Q hq2Q hne hTH
      d₁.hab d₁.haz d₁.hbz d₂.hab d₂.haz d₂.hbz d₁.hq_eq d₂.hq_eq
      d₁.hbase d₂.hbase d₁.hverts d₂.hverts d₁.hgate_J d₂.hgate_J
      d₁.hb_not_J d₂.hb_not_J (candApices_subset lt q₁ (Finset.mem_sdiff.mp hy1).1)
      (candApices_subset lt q₂ (Finset.mem_sdiff.mp hy2).1)
      (Finset.mem_sdiff.mp hy1).2 (Finset.mem_sdiff.mp hy2).2 hcoll
    rcases hcls with ⟨_, hyEq⟩ | ⟨hzEq, _⟩
    · exact hyne hyEq
    · exact hz12 hzEq
  obtain ⟨y10, hy10⟩ := (page_avail_nonempty hJG hdisj hq1A d₁).1
  obtain ⟨y20, hy20⟩ := (page_avail_nonempty hJG hdisj hq2A d₂).1
  rw [pageAvailSources, Finset.mem_union] at hq1A hq2A
  rcases hq1A with h1L | h1R <;> rcases hq2A with h2L | h2R
  · -- Both in Q_L: pages in L_pages are already pairwise disjoint
    have h1f := (candApices_eq_of_mem_Q_L h1L).1
    have h2f := (candApices_eq_of_mem_Q_L h2L).1
    have h1c := (candApices_eq_of_mem_Q_L h1L).2
    have h2c := (candApices_eq_of_mem_Q_L h2L).2
    obtain ⟨x1, hx1⟩ := Finset.card_eq_one.mp h1c
    obtain ⟨x2, hx2⟩ := Finset.card_eq_one.mp h2c
    have hy1_eq : y10 = x1 := Finset.mem_singleton.mp (hx1 ▸ (Finset.mem_sdiff.mp hy10).1)
    have hy2_eq : y20 = x2 := Finset.mem_singleton.mp (hx2 ▸ (Finset.mem_sdiff.mp hy20).1)
    have hp1 : freePageOf lt.O q₁ y10 = singlePage lt q₁ := by
      rw [hy1_eq, singlePage_eq_freePageOf (h1f.symm.trans hx1)]
    have hp2 : freePageOf lt.O q₂ y20 = singlePage lt q₂ := by
      rw [hy2_eq, singlePage_eq_freePageOf (h2f.symm.trans hx2)]
    refine ⟨y10, hy10, y20, hy20, ?_⟩
    rw [hp1, hp2]
    exact Q_L_pages_pairwise_disjoint lt h1L h2L hne
  · -- q₂ ∈ repeatedSources: |candApices lt q₂ \ J| = 2, pick y₂ ≠ y10
    have hc2 : (candApices lt q₂ \ J).card = 2 := by
      rw [hno_loss2]; exact card_candApices_of_mem_repeated (Finset.mem_sdiff.mp h2R).1
    obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hc2
    by_cases h1u : y10 = u
    · exact ⟨y10, hy10, v, by rw [hpair]; simp,
        hdisj_of_ne y10 hy10 v (by rw [hpair]; simp) (h1u ▸ huv)⟩
    · exact ⟨y10, hy10, u, by rw [hpair]; simp,
        hdisj_of_ne y10 hy10 u (by rw [hpair]; simp) h1u⟩
  · -- q₁ ∈ repeatedSources: |candApices lt q₁ \ J| = 2, pick y₁ ≠ y20
    have hc1 : (candApices lt q₁ \ J).card = 2 := by
      rw [hno_loss1]; exact card_candApices_of_mem_repeated (Finset.mem_sdiff.mp h1R).1
    obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hc1
    by_cases h2u : y20 = u
    · exact ⟨v, by rw [hpair]; simp, y20, hy20,
        hdisj_of_ne v (by rw [hpair]; simp) y20 hy20 (h2u ▸ huv.symm)⟩
    · exact ⟨u, by rw [hpair]; simp, y20, hy20,
        hdisj_of_ne u (by rw [hpair]; simp) y20 hy20 (Ne.symm h2u)⟩
  · -- Both in repeatedSources
    have hc2 : (candApices lt q₂ \ J).card = 2 := by
      rw [hno_loss2]; exact card_candApices_of_mem_repeated (Finset.mem_sdiff.mp h2R).1
    obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hc2
    by_cases h1u : y10 = u
    · exact ⟨y10, hy10, v, by rw [hpair]; simp,
        hdisj_of_ne y10 hy10 v (by rw [hpair]; simp) (h1u ▸ huv)⟩
    · exact ⟨y10, hy10, u, by rw [hpair]; simp,
        hdisj_of_ne y10 hy10 u (by rw [hpair]; simp) h1u⟩
