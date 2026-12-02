-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectInterLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:01:43.107457+00:00
-- url     : https://prove2.me/submissions/e354ce64-4484-4167-9672-6fa6d53c3286

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L1 L2 : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∩ L2 ∧ a.2 ∈ m} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m} ∩
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter, Set.mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, hm⟩
    exact ⟨⟨h1, hm⟩, ⟨h2, hm⟩⟩
  · rintro ⟨⟨h1, hm1⟩, ⟨h2, hm2⟩⟩
    exact ⟨⟨h1, h2⟩, hm1⟩
