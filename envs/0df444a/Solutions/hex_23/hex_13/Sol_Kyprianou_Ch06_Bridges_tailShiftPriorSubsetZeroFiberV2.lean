-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftPriorSubsetZeroFiberV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T22:49:02.947165+00:00
-- url     : https://prove2.me/submissions/5fbd50e0-e769-46eb-aa94-8f9b1a93843a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_73.hex_15.Thm_Kyprianou_Ch06_Bridges_TailShiftMapMeasurableV2__731543
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_2c.hex_4d.Thm_Kyprianou_Ch06_Bridges_TailShiftNonnegV2
import Theorems.hex_ed.hex_7c.Thm_Kyprianou_Ch06_Bridges_TailShiftZeroV2
import Theorems.hex_5b.hex_2a.Thm_Kyprianou_Ch06_Bridges_tailShiftZeroMarksV2
import Theorems.hex_45.hex_27.Thm_Kyprianou_Ch06_Bridges_tailShiftPosV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' {b : NNReal × ExcursionMarkV2 | b.1 = 0}) := by
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hGen := Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2 (ExcursionMarkV2) s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hNonneg := Kyprianou.Ch06.Bridges.TailShiftNonnegV2
  have hZero := Kyprianou.Ch06.Bridges.TailShiftZeroV2
  have hZeroPt := Kyprianou.Ch06.Bridges.tailShiftZeroMarksV2
  have hPos := Kyprianou.Ch06.Bridges.tailShiftPosV2
  obtain ⟨hMeasShift, hAddInv, hPosTail, hBounds⟩ := hGen
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hProj.2.2
  have hLifeUse : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable Kyprianou.Ch06.excursionDepthV2 := hDepthMeas
  have hTermUse : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hTermMeas
  have hShiftUse := hShift
  have hUnionUse := hUnionTail
  have hNonnegUse := hNonneg
  have hZeroUse := hZero
  intro a ha
  show a.1 - s = 0
  exact tsub_eq_zero_of_le ha
