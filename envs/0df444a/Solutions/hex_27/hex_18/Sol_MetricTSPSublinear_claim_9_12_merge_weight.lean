-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_12_merge_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:15:46.792465+00:00
-- url     : https://prove2.me/submissions/b76ff933-720a-4fb3-a721-0d16d8472673

import Mathlib

open Finset

theorem solution {V : Type} [DecidableEq V] (T : Finset V) (k : ℕ) (last : Fin k)
    (c₁ c₂ : Fin k → V ⊕ Fin k) (hT : V → ℝ) (g : Fin k → ℝ)
    (hch : (Finset.univ : Finset (Fin k)).val.bind (fun j => ({c₁ j, c₂ j} : Multiset (V ⊕ Fin k)))
      = T.val.map Sum.inl + (Finset.univ.erase last).val.map Sum.inr) :
    let h : V ⊕ Fin k → ℝ := Sum.elim hT g
    ∑ j, ((h (c₁ j) - g j) + (h (c₂ j) - g j)) + g last = ∑ u ∈ T, hT u - ∑ j, g j := by
  intro h
  have hsum : ∑ j, (h (c₁ j) + h (c₂ j)) = ∑ u ∈ T, hT u + ∑ j ∈ univ.erase last, g j := by
    have key := congrArg (fun m : Multiset (V ⊕ Fin k) => (m.map h).sum) hch
    simp only [Multiset.map_bind, Multiset.sum_bind, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map] at key
    have l1 : ((univ : Finset (Fin k)).val.map
        (fun j => ((({c₁ j, c₂ j} : Multiset (V ⊕ Fin k))).map h).sum)).sum
        = ∑ j, (h (c₁ j) + h (c₂ j)) := by
      rw [Finset.sum_eq_multiset_sum]; congr 1
      apply Multiset.map_congr rfl; intro j _
      simp [Multiset.insert_eq_cons]
    rw [← l1, key]
    simp only [Function.comp_def, h, Sum.elim_inl, Sum.elim_inr]
    rfl
  have hsplit : ∑ j, g j = ∑ j ∈ univ.erase last, g j + g last := by
    rw [← Finset.sum_erase_add _ _ (mem_univ last)]
  have e : ∑ j, ((h (c₁ j) - g j) + (h (c₂ j) - g j)) = ∑ j, (h (c₁ j) + h (c₂ j)) - 2 * ∑ j, g j := by
    rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
  rw [e, hsum, hsplit]; ring
