-- Prove2me | solution 1 for LefebvreLemmas.graph_reiman_c4_free
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:39:40.374488+00:00
-- url     : https://prove2.me/submissions/facd6d86-4977-488b-bd9a-a9c91c8c2c67

import Mathlib

set_option autoImplicit false

open Finset in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : ∀ u w, u ≠ w → (G.neighborFinset u ∩ G.neighborFinset w).card ≤ 1) :
    ∑ v, G.degree v * (G.degree v - 1) ≤ Fintype.card V * (Fintype.card V - 1) ∧
      4 * G.edgeFinset.card ^ 2
        ≤ Fintype.card V * (2 * G.edgeFinset.card + Fintype.card V * (Fintype.card V - 1)) := by
  set n := Fintype.card V
  set e := G.edgeFinset.card
  -- ordered pairs of distinct neighbours of `v`
  have hd : ∀ v, G.degree v * (G.degree v - 1) = (G.neighborFinset v).offDiag.card := by
    intro v
    rw [offDiag_card, G.card_neighborFinset_eq_degree, Nat.mul_sub_one]
  -- double counting the cherries `(v; u, w)` by their ends `(u, w)`
  have hswap : ∑ v, (G.neighborFinset v).offDiag.card
      = ∑ p ∈ (univ : Finset V).offDiag, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
    calc ∑ v, (G.neighborFinset v).offDiag.card
        = ∑ v, ∑ p ∈ (univ : Finset V).offDiag,
            if p.1 ∈ G.neighborFinset v ∧ p.2 ∈ G.neighborFinset v then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← card_filter]
          congr 1
          ext p
          simp only [mem_offDiag, mem_filter, mem_univ, true_and]
          tauto
      _ = ∑ p ∈ (univ : Finset V).offDiag, ∑ v,
            if p.1 ∈ G.neighborFinset v ∧ p.2 ∈ G.neighborFinset v then 1 else 0 := sum_comm
      _ = _ := by
          refine sum_congr rfl fun p _ => ?_
          rw [← card_filter]
          congr 1
          ext v
          simp [G.adj_comm]
  have h1 : ∑ v, G.degree v * (G.degree v - 1) ≤ n * (n - 1) := by
    rw [sum_congr rfl fun v _ => hd v, hswap]
    calc ∑ p ∈ (univ : Finset V).offDiag, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
        ≤ ∑ _p ∈ (univ : Finset V).offDiag, 1 :=
          sum_le_sum fun p hp => h4 p.1 p.2 (mem_offDiag.1 hp).2.2
      _ = n * (n - 1) := by
          rw [sum_const, smul_eq_mul, mul_one, offDiag_card, card_univ, Nat.mul_sub_one]
  refine ⟨h1, ?_⟩
  have hsum : ∑ v, G.degree v = 2 * e := G.sum_degrees_eq_twice_card_edges
  have hsq : ∑ v, G.degree v ^ 2 = ∑ v, G.degree v * (G.degree v - 1) + ∑ v, G.degree v := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rcases Nat.eq_zero_or_pos (G.degree v) with h | h
    · rw [h]; rfl
    · obtain ⟨k, hk⟩ : ∃ k, G.degree v = k + 1 := ⟨G.degree v - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      ring
  have hcs : (∑ v, G.degree v) ^ 2 ≤ n * ∑ v, G.degree v ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => G.degree v)
    simpa [card_univ] using this
  rw [hsq, hsum] at hcs
  calc 4 * e ^ 2 = (2 * e) ^ 2 := by ring
    _ ≤ n * (∑ v, G.degree v * (G.degree v - 1) + 2 * e) := hcs
    _ ≤ n * (n * (n - 1) + 2 * e) := by gcongr
    _ = n * (2 * e + n * (n - 1)) := by ring
