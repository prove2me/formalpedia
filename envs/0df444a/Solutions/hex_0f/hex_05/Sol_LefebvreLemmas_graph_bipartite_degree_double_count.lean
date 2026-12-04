-- Prove2me | solution 1 for LefebvreLemmas.graph_bipartite_degree_double_count
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:53:13.001617+00:00
-- url     : https://prove2.me/submissions/a967f925-01a3-4149-8caa-0a38d1c08444

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {s t : Finset V} (h : G.IsBipartiteWith ↑s ↑t) {a b : ℕ}
    (hs : ∀ v ∈ s, a ≤ G.degree v) (ht : ∀ w ∈ t, G.degree w ≤ b) :
    a * s.card ≤ b * t.card ∧ (∀ k, 0 < k → G.IsRegularOfDegree k → s.card = t.card) := by
  classical
  have he := SimpleGraph.isBipartiteWith_sum_degrees_eq h
  constructor
  · calc
      a * s.card = ∑ _v ∈ s, a := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ s, G.degree v := Finset.sum_le_sum hs
      _ = ∑ v ∈ t, G.degree v := he
      _ ≤ ∑ _v ∈ t, b := Finset.sum_le_sum ht
      _ = b * t.card := by simp [Nat.mul_comm]
  · intro k hk hr
    simp only [hr.degree_eq, Finset.sum_const, smul_eq_mul] at he
    exact Nat.eq_of_mul_eq_mul_right hk he
