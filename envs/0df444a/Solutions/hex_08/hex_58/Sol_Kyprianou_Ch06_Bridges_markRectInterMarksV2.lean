-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectInterMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:01:54.580851+00:00
-- url     : https://prove2.me/submissions/201332dc-57e8-4f69-a57a-57d4acf47bff

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1 ∩ m2} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1} ∩
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter, Set.mem_union]
  constructor
  · rintro ⟨hL, h1, h2⟩
    exact ⟨⟨hL, h1⟩, ⟨hL, h2⟩⟩
  · rintro ⟨⟨hL, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hL, h1, h2⟩
