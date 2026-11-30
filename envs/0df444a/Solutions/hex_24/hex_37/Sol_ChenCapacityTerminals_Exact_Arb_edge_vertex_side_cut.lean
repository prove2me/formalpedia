-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.edge_vertex_side_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:49:57.559088+00:00
-- url     : https://prove2.me/submissions/47e4d3d7-94b9-4062-9f81-9ac01f4ce9dc

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] [DecidableEq E] (edges : Finset E) (ends : E → V × V)
    (c : E → ℕ) (U : Finset V) (q K : ℕ) (hK : edges.sum c < K) (S : Finset E) (hS : S ⊆ edges) :
    ((edges \ edges.filter (fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U)).sum c +
        (edges.filter (fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U)).sum
          (fun e => (if (ends e).1 ∈ U then 0 else K) + (if (ends e).2 ∈ U then 0 else K)) +
        q * U.card =
      edges.sum c - (edges.filter (fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U)).sum c + q * U.card) ∧
    edges.sum c - (edges.filter (fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U)).sum c + q * U.card ≤
      (edges \ S).sum c +
        S.sum (fun e => (if (ends e).1 ∈ U then 0 else K) + (if (ends e).2 ∈ U then 0 else K)) +
        q * U.card := by
  set I := edges.filter (fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U) with hI
  have hIsub : I ⊆ edges := filter_subset _ _
  have hsd : (edges \ I).sum c + I.sum c = edges.sum c := sum_sdiff hIsub
  have hdiff : (edges \ I).sum c = edges.sum c - I.sum c := by omega
  have hzero : I.sum (fun e => (if (ends e).1 ∈ U then 0 else K) + (if (ends e).2 ∈ U then 0 else K)) = 0 := by
    apply sum_eq_zero; intro e he
    rw [hI, mem_filter] at he; simp [he.2.1, he.2.2]
  refine ⟨by rw [hzero, hdiff, add_zero], ?_⟩
  by_cases hsub : S ⊆ I
  · have h1 : edges \ I ⊆ edges \ S := sdiff_subset_sdiff (le_refl _) hsub
    have h2 : (edges \ I).sum c ≤ (edges \ S).sum c := sum_le_sum_of_subset h1
    omega
  · obtain ⟨e, heS, heI⟩ := not_subset.mp hsub
    have heE := hS heS
    have hbad : ¬ ((ends e).1 ∈ U ∧ (ends e).2 ∈ U) := fun h => heI (by rw [hI, mem_filter]; exact ⟨heE, h⟩)
    have hKe : K ≤ (if (ends e).1 ∈ U then 0 else K) + (if (ends e).2 ∈ U then 0 else K) := by
      by_cases h1 : (ends e).1 ∈ U
      · have h2 : (ends e).2 ∉ U := fun h2 => hbad ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    have hle : (if (ends e).1 ∈ U then 0 else K) + (if (ends e).2 ∈ U then 0 else K) ≤
        S.sum (fun e => (if (ends e).1 ∈ U then 0 else K) + (if (ends e).2 ∈ U then 0 else K)) :=
      single_le_sum (f := fun e => (if (ends e).1 ∈ U then 0 else K) + (if (ends e).2 ∈ U then 0 else K))
        (fun _ _ => Nat.zero_le _) heS
    omega
