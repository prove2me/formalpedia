-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailRemainingQuattuorvigintetSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T01:26:16.805167+00:00
-- url     : https://prove2.me/submissions/29b29150-dc48-4764-8a7a-464aa7481102

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_73.hex_15.Thm_Kyprianou_Ch06_Bridges_TailShiftMapMeasurableV2__731543
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_45.hex_27.Thm_Kyprianou_Ch06_Bridges_tailShiftPosV2
import Theorems.hex_e3.hex_4c.Thm_Kyprianou_Ch06_Bridges_tailShiftSubRestoreV2
import Theorems.hex_87.hex_f3.Thm_Kyprianou_Ch06_Bridges_tailRemainingSubLeSelfV2
import Theorems.hex_e8.hex_27.Thm_Kyprianou_Ch06_Bridges_tailRemainingSelfLeAddV2
import Theorems.hex_4c.hex_8f.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeTrevigintetSubV2
import Theorems.hex_3d.hex_34.Thm_Kyprianou_Ch06_Bridges_tailRemainingTrevigintetSubAddZeroV2
import Theorems.hex_d4.hex_24.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeDuovigintetSubV2
import Theorems.hex_18.hex_e1.Thm_Kyprianou_Ch06_Bridges_tailRemainingDuovigintetSubAddZeroV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q := by
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hGen := Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2 (ExcursionMarkV2) s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hPosPt := Kyprianou.Ch06.Bridges.tailShiftPosV2
  have hSubRestore := Kyprianou.Ch06.Bridges.tailShiftSubRestoreV2
  have hSubLe := Kyprianou.Ch06.Bridges.tailRemainingSubLeSelfV2
  have hSelfLe := Kyprianou.Ch06.Bridges.tailRemainingSelfLeAddV2
  have hZeroLeTrev := Kyprianou.Ch06.Bridges.tailRemainingZeroLeTrevigintetSubV2
  have hTrevAddZero := Kyprianou.Ch06.Bridges.tailRemainingTrevigintetSubAddZeroV2
  have hZeroLeDuov := Kyprianou.Ch06.Bridges.tailRemainingZeroLeDuovigintetSubV2
  have hDuovAddZero := Kyprianou.Ch06.Bridges.tailRemainingDuovigintetSubAddZeroV2
  obtain ⟨hMeasShift, hAddInv, hPosTail, hBounds⟩ := hGen
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hProj.2.2
  have hNewUse := hZeroLeTrev
  exact add_zero _
