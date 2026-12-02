-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailDisjointExcursionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:30:21.976027+00:00
-- url     : https://prove2.me/submissions/02dfc81b-9951-42fe-800b-def1f9918211

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_8f.hex_a2.Thm_Kyprianou_Ch06_Bridges_priorTailStrictDisjointV2
import Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict
      {a : NNReal × ExcursionMarkV2 | s < a.1} = 0 := by
  have hGen : ∀ (nu : Measure (NNReal × WithTop NNReal)) (t : NNReal),
      (nu.restrict {a : NNReal × WithTop NNReal | a.1 ≤ t}).restrict
        {a : NNReal × WithTop NNReal | t < a.1} = 0 := by
    exact fun nu t =>
      Kyprianou.Ch06.Bridges.priorTailStrictDisjointV2 nu t
  have hShiftPair := Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 s
  have hShiftMeas : Measurable (fun a : NNReal × ExcursionMarkV2 =>
      (a.1 - s, a.2)) := by
    obtain ⟨hm, _⟩ := hShiftPair
    exact hm
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hA : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by
    exact measurable_fst measurableSet_Iic
  have hB : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := by
    exact measurable_fst measurableSet_Ioi
  have hInter : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
      {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hle hlt
    exact lt_irrefl s (lt_of_lt_of_le hlt hle)
  have hRestrict : (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict
      {a : NNReal × ExcursionMarkV2 | s < a.1} =
      mu.restrict ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by
    exact Measure.restrict_restrict hB
  have hComm : ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) =
      ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
        {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    exact Set.inter_comm _ _
  have hIPA : ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = ∅ := by
    rw [hComm]
    exact hInter
  have hEmpty : mu.restrict ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) = 0 := by
    rw [hIPA]
    exact Measure.restrict_empty
  have hCombine : (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict
      {a : NNReal × ExcursionMarkV2 | s < a.1} = 0 := by
    rw [hRestrict]
    exact hEmpty
  exact hCombine
