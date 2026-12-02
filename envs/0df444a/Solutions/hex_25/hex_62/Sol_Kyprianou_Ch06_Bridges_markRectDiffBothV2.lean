-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectDiffBothV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:44:34.738746+00:00
-- url     : https://prove2.me/submissions/3c85525f-6cb2-4d1a-9ca1-534fd22472bf

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} = {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 \ L2 ∧ a.2 ∈ m1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∩ L2 ∧ a.2 ∈ m1 \ m2}) := by
  ext a
  simp only [mem_diff, mem_setOf_eq, mem_union, mem_inter_iff]
  constructor
  · rintro ⟨⟨hL1, hM1⟩, hNot⟩
    by_cases hL2 : a.1 ∈ L2
    · right
      exact ⟨⟨hL1, hL2⟩, ⟨hM1, fun hm2 => hNot ⟨hL2, hm2⟩⟩⟩
    · left
      exact ⟨⟨hL1, hL2⟩, hM1⟩
  · rintro (⟨⟨hL1, hNL2⟩, hM1⟩ | ⟨⟨hL1, hL2⟩, hM1, hNm2⟩)
    · exact ⟨⟨hL1, hM1⟩, fun hcon => absurd hcon.1 hNL2⟩
    · exact ⟨⟨hL1, hM1⟩, fun hcon => absurd hcon.2 hNm2⟩
