-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.unionInterDistribV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:42:26.936163+00:00
-- url     : https://prove2.me/submissions/4798207b-207b-4b5c-8812-1ff07ada1cc5

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (s t u : Set α) :
    s ∪ (t ∩ u) = (s ∪ t) ∩ (s ∪ u) := by
  ext x
  simp only [Set.mem_union, Set.mem_inter]
  constructor
  · intro h
    cases h with
    | inl hs => exact ⟨Or.inl hs, Or.inl hs⟩
    | inr ht => exact ⟨Or.inr ht.1, Or.inr ht.2⟩
  · intro h
    cases h.1 with
    | inl hs => exact Or.inl hs
    | inr ht =>
      cases h.2 with
      | inl hs => exact Or.inl hs
      | inr hu => exact Or.inr ⟨ht, hu⟩
