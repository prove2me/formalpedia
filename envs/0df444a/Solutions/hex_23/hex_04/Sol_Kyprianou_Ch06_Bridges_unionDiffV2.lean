-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.unionDiffV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:34:51.299453+00:00
-- url     : https://prove2.me/submissions/41bfcbcd-ca5e-4c86-8ca5-f5aabb75aebc

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (s t : Set α) :
    s ∪ (t \ s) = s ∪ t := by
  ext x
  simp only [Set.mem_union, Set.mem_diff]
  constructor
  · intro h
    cases h with
    | inl hs => exact Or.inl hs
    | inr ht => exact Or.inr ht.1
  · intro h
    cases h with
    | inl hs => exact Or.inl hs
    | inr ht =>
      by_cases hs : x ∈ s
      · exact Or.inl hs
      · exact Or.inr ⟨ht, hs⟩
