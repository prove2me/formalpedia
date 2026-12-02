-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailSdiffPriorUnionPriorEqUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T19:52:51.59273+00:00
-- url     : https://prove2.me/submissions/b2196c9b-6184-4c93-8742-f89f15116aed

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cc.hex_3b.Thm_Kyprianou_Ch06_Bridges_tailSdiffPriorEqTailV2
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_2e.hex_70.Thm_Kyprianou_Ch06_Bridges_priorSdiffTailEqPriorV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    (({a : NNReal × ExcursionMarkV2 | s < a.1} \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = Set.univ) := by
  have hSdiffTail := Kyprianou.Ch06.Bridges.tailSdiffPriorEqTailV2 s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hSdiffPrior := Kyprianou.Ch06.Bridges.priorSdiffTailEqPriorV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hInterEmpty, hDisj, hUniv⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable excursionTerminalHeightV2 := hProj.2.2
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorLe
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailLt
  have hTailStable : {a : NNReal × ExcursionMarkV2 | s < a.1} \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = {a : NNReal × ExcursionMarkV2 | s < a.1} := hSdiffTail
  have hTailUnion : {a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = Set.univ := hUnionTail
  have hPriorStable : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} \ {a : NNReal × ExcursionMarkV2 | s < a.1} = {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hSdiffPrior
  have hPriorUnion : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := hUniv
  have hPriorCoverUnion : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := hUnionEq
  have hInterUse : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ := hInterEmpty
  have hDisjUse : Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × ExcursionMarkV2 | s < a.1} := hDisj
  have hSubPriorRefl : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hSubPriorMono
  have hSubTailRefl : {a : NNReal × ExcursionMarkV2 | s < a.1} ⊆ {a : NNReal × ExcursionMarkV2 | s < a.1} := hSubTailMono
  have hCoverPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorCover
  have hCoverTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailCover
  have hLifeUse : Measurable excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable excursionDepthV2 := hDepthMeas
  have hTermUse : Measurable excursionTerminalHeightV2 := hTermMeas
  have hRewrite : (({a : NNReal × ExcursionMarkV2 | s < a.1} \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = ({a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by
    rw [hTailStable]
  exact hRewrite.trans hTailUnion
