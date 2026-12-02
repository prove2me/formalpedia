-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftCollapsePriorV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:55:18.178396+00:00
-- url     : https://prove2.me/submissions/ced5c418-443f-4d7f-b278-5d6935f7d9e4

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
import Theorems.hex_f8.hex_7a.Thm_Kyprianou_Ch06_Bridges_shiftTailImageSubsetV2
import Theorems.hex_22.hex_d2.Thm_Kyprianou_Ch06_Bridges_shiftTailStrictBoundV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    ((∀ a : NNReal × ExcursionMarkV2, a.1 ≤ s → a.1 - s = 0) ∧
      (∀ a : NNReal × ExcursionMarkV2, a.1 ≤ s → a.1 ≤ t) ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by
  have hCov := Kyprianou.Ch06.Bridges.priorTailSliceCoverV2 s t hle
  have hTailImg := Kyprianou.Ch06.Bridges.shiftTailImageSubsetV2 s t hle
  have hTailBnd := Kyprianou.Ch06.Bridges.shiftTailStrictBoundV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hMeasS, hMeasMid, hMeasTail, _, _⟩ := hCov
  obtain ⟨hSubImg, _, _⟩ := hTailImg
  obtain ⟨hB, _, _⟩ := hTailBnd
  have hCollapse : ∀ a : NNReal × ExcursionMarkV2, a.1 ≤ s → a.1 - s = 0 := by
    intro a ha
    exact tsub_eq_zero_of_le ha
  have hSubPrior : ∀ a : NNReal × ExcursionMarkV2, a.1 ≤ s → a.1 ≤ t := by
    intro a ha
    exact le_trans ha hle
  have hMeasSUse := hMeasS
  have hMeasMidUse := hMeasMid
  have hMeasTailUse := hMeasTail
  have hSubImgUse := hSubImg
  have hBUse := hB
  have hProjUse := hProj
  have hMonoUse : ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ t}) := by
    obtain ⟨_, hsub, _, _⟩ := hMono
    exact hsub
  have hProj1 := hProj.1
  have hProj2 := hProj.2.1
  have hMeasS2 := hMeasS
  have hMonoSub2 := hMonoUse
  exact ⟨hCollapse, hSubPrior, hMeasS⟩
