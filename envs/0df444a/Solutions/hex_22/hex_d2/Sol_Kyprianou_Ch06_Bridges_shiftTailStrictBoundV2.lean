-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftTailStrictBoundV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:49:06.949512+00:00
-- url     : https://prove2.me/submissions/655add08-d547-4659-9226-6f2480eb1359

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
import Theorems.hex_0f.hex_9c.Thm_Kyprianou_Ch06_Bridges_middleUnionTailEqV2
import Theorems.hex_5a.hex_d0.Thm_Kyprianou_Ch06_Bridges_shiftMonoOnMiddleV2
import Theorems.hex_fe.hex_43.Thm_Kyprianou_Ch06_Bridges_tailShiftStrictMonoV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    (∀ a : NNReal × ExcursionMarkV2, t < a.1 →
      s < a.1 ∧ t - s < a.1 - s ∧ a.1 - s ≤ a.1) ∧
      (MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2))) := by
  have hCov := Kyprianou.Ch06.Bridges.priorTailSliceCoverV2 s t hle
  have hMidTail := Kyprianou.Ch06.Bridges.middleUnionTailEqV2 s t hle
  have hMonoMid := Kyprianou.Ch06.Bridges.shiftMonoOnMiddleV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hStrictAll := Kyprianou.Ch06.Bridges.tailShiftStrictMonoV2
  obtain ⟨_, _, hMeasTail, _, _⟩ := hCov
  obtain ⟨hEqMT, hMeasU, hMeasSlt⟩ := hMidTail
  obtain ⟨hMord, hMeasMid, hShiftMeas⟩ := hMonoMid
  have hMordUse := hMord
  have hMeasMidUse := hMeasMid
  have hProjUse := hProj
  have hStrictUse := hStrictAll
  have hEqUse := hEqMT
  have hMeasUUse := hMeasU
  have hMeasSltUse := hMeasSlt
  have hSub : ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    obtain ⟨hsub, _, _, _⟩ := hMono
    exact hsub
  have hB : ∀ a : NNReal × ExcursionMarkV2, t < a.1 →
      s < a.1 ∧ t - s < a.1 - s ∧ a.1 - s ≤ a.1 := by
    intro a hta
    have hsa : s < a.1 := hSub hta
    have hlt : t - s < a.1 - s := by
      exact tsub_lt_tsub_right_of_le hle hta
    have hle3 : a.1 - s ≤ a.1 := tsub_le_self
    exact ⟨hsa, hlt, hle3⟩
  exact ⟨hB, hMeasTail, hShiftMeas⟩
