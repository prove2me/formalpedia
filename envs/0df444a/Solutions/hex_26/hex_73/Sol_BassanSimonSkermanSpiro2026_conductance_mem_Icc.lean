-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.conductance_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:39:30.595429+00:00
-- url     : https://prove2.me/submissions/eb59dd5b-8776-4b7b-87ea-5365e6a3953d

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib
open BassanSimonSkermanSpiro2026

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ conductance G ∧ conductance G ≤ 1 := by
  have key : ∀ S T : Finset V, edgesBetween G S T ≤ vol G S := by
    intro S T
    unfold edgesBetween vol
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_le_sum
    intro u _
    rw [← Finset.card_filter]
    calc (T.filter (fun v => G.Adj u v)).card ≤ (G.neighborFinset u).card := by
          apply Finset.card_le_card
          intro v hv
          simp at hv ⊢
          exact hv.2
      _ = G.degree u := (SimpleGraph.card_neighborFinset_eq_degree G u)
  have key2 : ∀ S : Finset V, edgesBetween G S Sᶜ ≤ vol G Sᶜ := by
    intro S
    have h := key Sᶜ S
    have : edgesBetween G S Sᶜ = edgesBetween G Sᶜ S := by
      unfold edgesBetween
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp; simp at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
      · intro p _ q _ h; simp [Prod.ext_iff] at h ⊢; exact ⟨h.2, h.1⟩
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩; simp at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
    rw [this]; exact h
  have hS : ∀ S : Finset V, 0 ≤ condSet G S ∧ condSet G S ≤ 1 := by
    intro S
    unfold condSet
    constructor
    · positivity
    · rw [← Nat.cast_min]
      rcases Nat.eq_zero_or_pos (min (vol G S) (vol G Sᶜ)) with h0 | h0
      · rw [h0]; simp
      · rw [div_le_one (by exact_mod_cast h0)]
        have : edgesBetween G S Sᶜ ≤ min (vol G S) (vol G Sᶜ) := le_min (key S Sᶜ) (key2 S)
        exact_mod_cast this
  unfold conductance
  split_ifs with h
  · constructor
    · apply Finset.le_inf'; intro S _; exact (hS S).1
    · obtain ⟨S, hS'⟩ := h
      exact (Finset.inf'_le _ hS').trans (hS S).2
  · simp
