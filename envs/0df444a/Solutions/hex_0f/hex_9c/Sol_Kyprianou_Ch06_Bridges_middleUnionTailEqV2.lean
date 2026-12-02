-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.middleUnionTailEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:45:39.03435+00:00
-- url     : https://prove2.me/submissions/0b7a82e8-7c24-4436-8b3f-8f2b409cdf8f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
import Theorems.hex_13.hex_46.Thm_Kyprianou_Ch06_Bridges_middleSliceDisjointV2
import Theorems.hex_92.hex_83.Thm_Kyprianou_Ch06_Bridges_priorUnionMiddleEqV2
import Theorems.hex_f4.hex_63.Thm_Kyprianou_Ch06_Bridges_shiftInjOnMiddleV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    (({a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
      {a : NNReal × ExcursionMarkV2 | t < a.1} =
      {a : NNReal × ExcursionMarkV2 | s < a.1}) ∧
      (MeasurableSet ({a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
        {a : NNReal × ExcursionMarkV2 | t < a.1}) ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1})) := by
  have hCover := Kyprianou.Ch06.Bridges.priorTailSliceCoverV2 s t hle
  have hDisj := Kyprianou.Ch06.Bridges.middleSliceDisjointV2 s t hle
  have hPriorU := Kyprianou.Ch06.Bridges.priorUnionMiddleEqV2 s t hle
  have hInj := Kyprianou.Ch06.Bridges.shiftInjOnMiddleV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hMeasS, hMeasMid, hMeasTail, _, _⟩ := hCover
  obtain ⟨_, hD2, _⟩ := hDisj
  obtain ⟨hEqP, _, _⟩ := hPriorU
  have hMeasSlt : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := by
    exact measurable_fst measurableSet_Ioi
  have hEq : (({a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
      {a : NNReal × ExcursionMarkV2 | t < a.1}) =
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    ext a
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    intro h
    rcases h with ⟨hs, _⟩ | hlt
    exact hs
    exact lt_of_le_of_lt hle hlt
    intro hs
    by_cases hat : a.1 ≤ t
    exact Or.inl ⟨hs, hat⟩
    exact Or.inr (lt_of_not_ge hat)
  have hMeasU : MeasurableSet ({a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
      {a : NNReal × ExcursionMarkV2 | t < a.1}) := by
    exact hMeasMid.union hMeasTail
  exact ⟨hEq, hMeasU, hMeasSlt⟩
