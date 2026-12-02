-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorMapComplEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T20:50:49.734734+00:00
-- url     : https://prove2.me/submissions/be7b42eb-ec4e-432e-b334-7184138abd47

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_b8.hex_6b.Thm_Kyprianou_Ch06_Bridges_tailMapUnionEqV2
import Theorems.hex_2c.hex_74.Thm_Kyprianou_Ch06_Bridges_tailMapDiffEqV2
import Theorems.hex_9b.hex_5a.Thm_Kyprianou_Ch06_Bridges_priorMapUnionEqV2
import Theorems.hex_9b.hex_b8.Thm_Kyprianou_Ch06_Bridges_priorMapDiffEqV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (Sᶜ) = mu (Sᶜ ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := by
  intro hS
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hUnionPrev := Kyprianou.Ch06.Bridges.tailMapUnionEqV2 mu s S Sᶜ hS hS.compl
  have hDiffPrev := Kyprianou.Ch06.Bridges.tailMapDiffEqV2 mu s S S hS hS
  have hPriorUnion := Kyprianou.Ch06.Bridges.priorMapUnionEqV2 mu s S Sᶜ hS hS.compl
  have hPriorDiff := Kyprianou.Ch06.Bridges.priorMapDiffEqV2 mu s S S hS hS
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hProj.2.2
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailLt
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorLe
  have hUnionUse : {a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = Set.univ := hUnionTail
  have hPriorInter : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ := hInterEmpty
  have hLifeUse : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable Kyprianou.Ch06.excursionDepthV2 := hDepthMeas
  have hTermUse : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hTermMeas
  have hRestrictUse : ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (Sᶜ) = mu (Sᶜ ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := Measure.restrict_apply hS.compl
  have hPriorUse : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPrior
  exact hRestrictUse
