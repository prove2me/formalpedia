-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectUnionMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:00:27.837741+00:00
-- url     : https://prove2.me/submissions/4c16a9c8-b834-47cc-908d-b6837543cd67

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1 ∪ m2} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1} ∪
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hL, hm⟩
    cases hm with
    | inl h1 => exact Or.inl ⟨hL, h1⟩
    | inr h2 => exact Or.inr ⟨hL, h2⟩
  · rintro (⟨hL, h1⟩ | ⟨hL, h2⟩)
    · exact ⟨hL, Or.inl h1⟩
    · exact ⟨hL, Or.inr h2⟩
