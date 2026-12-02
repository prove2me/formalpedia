-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.middleSliceDisjointV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:23:29.309161+00:00
-- url     : https://prove2.me/submissions/54ebd0d6-b066-4dfc-a944-cc4aedd1f10f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
import Theorems.hex_08.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointExcursionV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_fe.hex_43.Thm_Kyprianou_Ch06_Bridges_tailShiftStrictMonoV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} = ∅) ∧
      (({a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∩
        {a : NNReal × ExcursionMarkV2 | t < a.1} = ∅) ∧
      ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
        {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∩
        {a : NNReal × ExcursionMarkV2 | t < a.1} = ∅)) := by
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hDisjOuter := Kyprianou.Ch06.Bridges.priorTailDisjointExcursionV2
  have hShiftPair := Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 s
  have hShiftMeas : Measurable (fun c : NNReal × ExcursionMarkV2 =>
      (c.1 - s, c.2)) := by
    obtain ⟨hm, _⟩ := hShiftPair
    exact hm
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hStrict := Kyprianou.Ch06.Bridges.tailShiftStrictMonoV2
  have hLeft : ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} = ∅) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hle1 h1 h2
    exact absurd h1 (not_lt_of_ge hle1)
  have hRight : ({a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∩
      {a : NNReal × ExcursionMarkV2 | t < a.1} = ∅) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hmid hlt
    exact absurd (lt_of_le_of_lt hmid.2 hlt) (lt_irrefl _)
  have hTriple : ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∩
      {a : NNReal × ExcursionMarkV2 | t < a.1} = ∅) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hle1 hlt
    exact absurd hle1.2.1 (not_lt_of_ge hle1.1)
  exact ⟨hLeft, hRight, hTriple⟩
