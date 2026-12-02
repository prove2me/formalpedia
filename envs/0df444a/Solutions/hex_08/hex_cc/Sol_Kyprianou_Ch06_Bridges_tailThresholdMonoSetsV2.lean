-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:10:26.170265+00:00
-- url     : https://prove2.me/submissions/32d9d009-2620-42a2-985e-3ed2597f8b49

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
import Theorems.hex_08.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointExcursionV2
import Theorems.hex_26.hex_4b.Thm_Kyprianou_Ch06_Bridges_priorTailCutsMeasurableCoverV2
import Theorems.hex_31.hex_6a.Thm_Kyprianou_Ch06_Bridges_residualLifetimeTwoLevelSurvivalIterateV2
import Theorems.hex_fe.hex_01.Thm_Kyprianou_Ch06_Bridges_residualLifetimeThreeLevelSurvivalIterateV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) ∧
      ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ t}) ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by
  have hSubTail : ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    exact lt_of_le_of_lt hle ha
  have hSubPrior : ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ t}) := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    exact le_trans ha hle
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} := by
    exact measurable_fst measurableSet_Ioi
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by
    exact measurable_fst measurableSet_Iic
  have hShiftPair := Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 s
  have hShiftMeas : Measurable (fun a : NNReal × ExcursionMarkV2 =>
      (a.1 - s, a.2)) := by
    obtain ⟨hm, _⟩ := hShiftPair
    exact hm
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hLifeMeas : Measurable excursionLifetimeV2 := by
    obtain ⟨hl, _, _⟩ := hProj
    exact hl
  have hCover := Kyprianou.Ch06.Bridges.priorTailCutsMeasurableCoverV2 s
  have hDisj := Kyprianou.Ch06.Bridges.priorTailDisjointExcursionV2
  have hTwo := Kyprianou.Ch06.Bridges.residualLifetimeTwoLevelSurvivalIterateV2
  have hThree := Kyprianou.Ch06.Bridges.residualLifetimeThreeLevelSurvivalIterateV2
  have hSubTail2 : ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    exact hSubTail
  have hSubPrior2 : ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ t}) := by
    exact hSubPrior
  exact ⟨hSubTail, hSubPrior, hMeasTail, hMeasPrior⟩
