-- Prove2me | solution 1 for SPGT.S58.threeConn_K4_K33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:43:27.576835+00:00
-- url     : https://prove2.me/submissions/664a1b4f-0ac4-4a96-9d99-70703fd0bce0

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

open SPGT StrongPerfectGraph.Main

theorem solution : IsThreeConn (⊤ : SimpleGraph (Fin 4)) ∧ IsThreeConn K33 := by
  refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩
  · intro S hS
    have hne : ((↑S : Set (Fin 4))ᶜ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      have : S = Finset.univ := by
        ext x; simp [← Finset.mem_coe, h]
      rw [this] at hS; simp at hS
    obtain ⟨x, hx⟩ := hne
    haveI : Nonempty (↥((↑S : Set (Fin 4))ᶜ)) := ⟨⟨x, hx⟩⟩
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab; rfl
    · exact SimpleGraph.Adj.reachable (by
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.top_adj]
        exact fun h => hab (Subtype.ext h))
  · intro S hS
    have hl : ∃ i : Fin 3, Sum.inl i ∉ S := by
      by_contra h; push Not at h
      have : (Finset.univ.map ⟨(Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3), Sum.inl_injective⟩) ⊆ S := by
        intro z hz; simp only [Finset.mem_map] at hz; obtain ⟨i, -, rfl⟩ := hz; exact h i
      have := Finset.card_le_card this; simp at this; omega
    have hr : ∃ i : Fin 3, Sum.inr i ∉ S := by
      by_contra h; push Not at h
      have : (Finset.univ.map ⟨(Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3), Sum.inr_injective⟩) ⊆ S := by
        intro z hz; simp only [Finset.mem_map] at hz; obtain ⟨i, -, rfl⟩ := hz; exact h i
      have := Finset.card_le_card this; simp at this; omega
    obtain ⟨i, hi⟩ := hl
    obtain ⟨j, hj⟩ := hr
    let a0 : ↥((↑S : Set (Fin 3 ⊕ Fin 3))ᶜ) := ⟨Sum.inl i, by simpa using hi⟩
    let b0 : ↥((↑S : Set (Fin 3 ⊕ Fin 3))ᶜ) := ⟨Sum.inr j, by simpa using hj⟩
    haveI : Nonempty (↥((↑S : Set (Fin 3 ⊕ Fin 3))ᶜ)) := ⟨a0⟩
    have hab : (K33.induce ((↑S : Set (Fin 3 ⊕ Fin 3))ᶜ)).Adj a0 b0 := by
      simp [a0, b0]
    -- every vertex reaches a0
    have key : ∀ z, (K33.induce ((↑S : Set (Fin 3 ⊕ Fin 3))ᶜ)).Reachable z a0 := by
      rintro ⟨z, hz⟩
      rcases z with k | k
      · have h1 : (K33.induce ((↑S : Set (Fin 3 ⊕ Fin 3))ᶜ)).Adj ⟨Sum.inl k, hz⟩ b0 := by
          simp [b0]
        exact h1.reachable.trans hab.symm.reachable
      · have h1 : (K33.induce ((↑S : Set (Fin 3 ⊕ Fin 3))ᶜ)).Adj ⟨Sum.inr k, hz⟩ a0 := by
          simp [a0]
        exact h1.reachable
    exact ⟨fun a b => (key a).trans (key b).symm⟩
