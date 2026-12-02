-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailCutsMeasurableCoverV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:41:54.99627+00:00
-- url     : https://prove2.me/submissions/e00003f3-d8b9-42a4-b4f5-d05712d9f644

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
import Theorems.hex_08.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointExcursionV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_21.hex_b4.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionConfigurationCountableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := by
  have hShiftPair := Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 s
  have hShiftMeas : Measurable (fun a : NNReal × ExcursionMarkV2 =>
      (a.1 - s, a.2)) := by
    obtain ⟨hm, _⟩ := hShiftPair
    exact hm
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hLifeMeas : Measurable excursionLifetimeV2 := by
    obtain ⟨hl, _, _⟩ := hProj
    exact hl
  have hLifeComp : Measurable (fun a : NNReal × ExcursionMarkV2 =>
      excursionLifetimeV2 a.2) := by
    exact hLifeMeas.comp measurable_snd
  have hA : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by
    exact measurable_fst measurableSet_Iic
  have hB : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := by
    exact measurable_fst measurableSet_Ioi
  have hCover : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := by
    ext a
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : a.1 ≤ s
    exact Or.inl h
    exact Or.inr (lt_of_not_ge h)
  have hDisjCheck : ∀ (mu : Measure (NNReal × ExcursionMarkV2)),
      (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict
        {a : NNReal × ExcursionMarkV2 | s < a.1} = 0 := by
    exact fun mu =>
      Kyprianou.Ch06.Bridges.priorTailDisjointExcursionV2 mu s
  have hCombine : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := by
    exact ⟨hA, hB⟩
  exact ⟨hA, hB, hCover⟩
