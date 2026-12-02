-- Prove2me | solution 1 for NashWilliams61.TreePacking.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:36:05.681805+00:00
-- url     : https://prove2.me/submissions/fc7175d2-68f1-41d5-8645-ca39c93e47fe

import Mathlib
import Definitions.hex_b6.hex_db.Def_NagamochiIbaraki_EdgeConn_Multigraph
import Definitions.hex_b8.hex_fb.Def_NashWilliams61_TreePacking_Graphs
open NagamochiIbaraki.EdgeConn

set_option autoImplicit false
open scoped BigOperators
open NashWilliams61.TreePacking

private theorem a179_combin_partition_edges
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (P : Finpartition (Finset.univ : Finset V)) :
    (crossing ends P).card + ∑ X ∈ P.parts, (edgesIn ends X).card = Fintype.card E := by
  classical
  have hnc (e : E) : e ∉ crossing ends P ↔ ∃ X ∈ P.parts, e ∈ edgesIn ends X := by
    constructor
    · intro he
      obtain ⟨⟨u, v⟩, huv⟩ := Sym2.mk_surjective (ends e)
      change s(u, v) = ends e at huv
      have hp : P.part u = P.part v := by
        by_contra h
        apply he
        simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, v, huv.symm, h⟩
      refine ⟨P.part u, P.part_mem.mpr (Finset.mem_univ u), ?_⟩
      simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
      intro w hw
      rw [← huv, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact P.mem_part_self.mpr (Finset.mem_univ _)
      · rw [hp]
        exact P.mem_part_self.mpr (Finset.mem_univ _)
    · rintro ⟨X, hX, heX⟩ heC
      simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and] at heC
      obtain ⟨u, v, huv, hp⟩ := heC
      have he : ∀ w ∈ ends e, w ∈ X := by
        simpa only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] using heX
      apply hp
      exact (P.part_eq_of_mem hX (he u (huv ▸ Sym2.mem_mk_left u v))).trans
        (P.part_eq_of_mem hX (he v (huv ▸ Sym2.mem_mk_right u v))).symm
  have hdisj : (P.parts : Set (Finset V)).PairwiseDisjoint (edgesIn ends) := by
    intro X hX Y hY hXY
    apply Finset.disjoint_left.mpr
    intro e heX heY
    obtain ⟨⟨u, v⟩, huv⟩ := Sym2.mk_surjective (ends e)
    change s(u, v) = ends e at huv
    have hu : u ∈ ends e := huv ▸ Sym2.mem_mk_left u v
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at heX heY
    exact hXY (P.eq_of_mem_parts hX hY (heX u hu) (heY u hu))
  have hu : P.parts.biUnion (edgesIn ends) = Finset.univ \ crossing ends P := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, hnc]
  have hh := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (crossing ends P))
  rw [← hu, Finset.card_biUnion hdisj, Finset.card_univ] at hh
  omega

private theorem a179_combin_admissible_delta
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (k : ℕ) (hcrit : IsCritical k ends)
    (P : Finpartition (Finset.univ : Finset V)) :
    IsAdmissiblePartition k ends P ↔ 0 ≤ ∑ X ∈ P.parts, Delta k ends X := by
  classical
  have he : ((crossing ends P).card : ℤ) +
      ∑ X ∈ P.parts, ((edgesIn ends X).card : ℤ) = (Fintype.card E : ℤ) := by
    exact_mod_cast a179_combin_partition_edges ends P
  have hv : (∑ X ∈ P.parts, (X.card : ℤ)) = (Fintype.card V : ℤ) := by
    exact_mod_cast P.sum_card_parts
  have hs : (∑ X ∈ P.parts, Delta k ends X) =
      (k : ℤ) * ((Fintype.card V : ℤ) - P.parts.card) -
        ∑ X ∈ P.parts, ((edgesIn ends X).card : ℤ) := by
    simp only [Delta, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hv]
    simp
  unfold IsCritical at hcrit
  unfold IsAdmissiblePartition
  rw [hs]
  constructor <;> intro h <;> nlinarith [he, hcrit]

private theorem a179_combin_singleton_edges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (v : V) :
    edgesIn ends {v} = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have he' := (Finset.mem_filter.mp he).2
  obtain ⟨⟨u, w⟩, huw⟩ := Sym2.mk_surjective (ends e)
  change s(u, w) = ends e at huw
  have hu : u = v := Finset.mem_singleton.mp (he' u (huw ▸ Sym2.mem_mk_left u w))
  have hw : w = v := Finset.mem_singleton.mp (he' w (huw ▸ Sym2.mem_mk_right u w))
  apply hloop e
  rw [← huw, Sym2.mk_isDiag_iff]
  exact hu.trans hw.symm

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (k : ℕ) (hk : 0 < k)
    (hcrit : IsCritical k ends) :
    IsAdmissible k ends ↔ ∀ X : Finset V, X.Nonempty → 0 ≤ Delta k ends X := by
  classical
  constructor
  · intro h X hX
    let D : Finpartition (Finset.univ \ X) := ⊥
    have hx0 : X ≠ ⊥ := hX.ne_empty
    have hdisj : Disjoint (Finset.univ \ X) X := Finset.sdiff_disjoint
    have hcover : (Finset.univ \ X) ⊔ X = (Finset.univ : Finset V) := by
      ext v
      simp
    let P : Finpartition (Finset.univ : Finset V) := D.extend hx0 hdisj hcover
    have hnot : X ∉ D.parts := by
      intro hx
      obtain ⟨v, hv⟩ := hX
      exact (Finset.mem_sdiff.mp (D.subset hx hv)).2 hv
    have hz : (∑ Y ∈ D.parts, Delta k ends Y) = 0 := by
      apply Finset.sum_eq_zero
      intro Y hY
      obtain ⟨v, hv, rfl⟩ := (Finpartition.mem_bot_iff.mp hY)
      simp [Delta, a179_combin_singleton_edges ends hloop v]
    have hp := (a179_combin_admissible_delta ends k hcrit P).mp (h P)
    change 0 ≤ ∑ Y ∈ insert X D.parts, Delta k ends Y at hp
    rw [Finset.sum_insert hnot, hz, add_zero] at hp
    exact hp
  · intro h P
    apply (a179_combin_admissible_delta ends k hcrit P).mpr
    exact Finset.sum_nonneg (fun X hX => h X (P.nonempty_of_mem_parts hX))
