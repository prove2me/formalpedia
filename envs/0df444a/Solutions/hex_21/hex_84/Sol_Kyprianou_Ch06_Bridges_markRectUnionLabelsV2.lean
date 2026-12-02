-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectUnionLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:00:10.688657+00:00
-- url     : https://prove2.me/submissions/471f8d0b-c6d9-49cb-b207-7aee13e72df6

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L1 L2 : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m} ∪
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hL, hm⟩
    cases hL with
    | inl h1 => exact Or.inl ⟨h1, hm⟩
    | inr h2 => exact Or.inr ⟨h2, hm⟩
  · rintro (⟨h1, hm⟩ | ⟨h2, hm⟩)
    · exact ⟨Or.inl h1, hm⟩
    · exact ⟨Or.inr h2, hm⟩
