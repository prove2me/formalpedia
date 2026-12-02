-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectSymmDiffBothV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:53:06.767569+00:00
-- url     : https://prove2.me/submissions/ccdba9a7-de1a-4766-adb4-742ac464b645

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ((({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2}) ∪ ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1})) = ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 \ L2 ∧ a.2 ∈ m1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∩ L2 ∧ a.2 ∈ m1 \ m2}) ∪ ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 \ L1 ∧ a.2 ∈ m2} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∩ L2 ∧ a.2 ∈ m2 \ m1})) := by
  ext a
  simp only [mem_union, mem_ofPred_eq, mem_inter_iff, mem_sdiff]
  constructor
  · rintro (⟨⟨hL1, hm1⟩, hNotQ⟩ | ⟨⟨hL2, hm2⟩, hNotP⟩)
    · by_cases hL2 : a.1 ∈ L2
      · left
        right
        exact ⟨⟨hL1, hL2⟩, ⟨hm1, fun hm2 => hNotQ ⟨hL2, hm2⟩⟩⟩
      · left
        left
        exact ⟨⟨hL1, hL2⟩, hm1⟩
    · by_cases hL1 : a.1 ∈ L1
      · right
        right
        exact ⟨⟨hL1, hL2⟩, ⟨hm2, fun hm1 => hNotP ⟨hL1, hm1⟩⟩⟩
      · right
        left
        exact ⟨⟨hL2, hL1⟩, hm2⟩
  · rintro ((⟨⟨hL1, hNL2⟩, hm1⟩ | ⟨⟨hL1, hL2⟩, hm1, hNm2⟩) | (⟨⟨hL2, hNL1⟩, hm2⟩ | ⟨⟨hL1, hL2⟩, hm2, hNm1⟩))
    · left
      exact ⟨⟨hL1, hm1⟩, fun hcon => absurd hcon.1 hNL2⟩
    · left
      exact ⟨⟨hL1, hm1⟩, fun hcon => absurd hcon.2 hNm2⟩
    · right
      exact ⟨⟨hL2, hm2⟩, fun hcon => absurd hcon.1 hNL1⟩
    · right
      exact ⟨⟨hL2, hm2⟩, fun hcon => absurd hcon.2 hNm1⟩
