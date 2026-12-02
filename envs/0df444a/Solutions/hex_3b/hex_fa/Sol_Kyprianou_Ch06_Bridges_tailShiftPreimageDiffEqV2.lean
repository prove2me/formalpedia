-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftPreimageDiffEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T21:10:14.008553+00:00
-- url     : https://prove2.me/submissions/eb3d03ea-e97d-4601-8fb4-e96499093f1d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_9b.hex_5a.Thm_Kyprianou_Ch06_Bridges_priorMapUnionEqV2
import Theorems.hex_04.hex_ab.Thm_Kyprianou_Ch06_Bridges_priorMapInterEqV2
import Theorems.hex_b8.hex_e7.Thm_Kyprianou_Ch06_Bridges_priorTailMeasureSplitEqV2
import Theorems.hex_aa.hex_0c.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointInterEqEmptyV2
import Theorems.hex_05.hex_c4.Thm_Kyprianou_Ch06_Bridges_tailShiftPreimageInterEqV2
import Theorems.hex_3b.hex_5d.Thm_Kyprianou_Ch06_Bridges_tailShiftPreimageUnionEqV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (S \ T)) = (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S) \ ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T))) := by
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hPriorUnion := Kyprianou.Ch06.Bridges.priorMapUnionEqV2
  have hPriorInter := Kyprianou.Ch06.Bridges.priorMapInterEqV2
  have hSplit := Kyprianou.Ch06.Bridges.priorTailMeasureSplitEqV2
  have hDisjEmpty := Kyprianou.Ch06.Bridges.priorTailDisjointInterEqEmptyV2
  have hPreInter := Kyprianou.Ch06.Bridges.tailShiftPreimageInterEqV2 s S T
  have hPreUnion := Kyprianou.Ch06.Bridges.tailShiftPreimageUnionEqV2 s S T
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hProj.2.2
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailLt
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorLe
  have hUnionUse : {a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = Set.univ := hUnionTail
  have hEmptyUse : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ := hInterEmpty
  have hLifeUse : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable Kyprianou.Ch06.excursionDepthV2 := hDepthMeas
  have hTermUse : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hTermMeas
  have hPreEq : (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (S \ T) = (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S \ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T := by ext a; simp only [Set.mem_preimage, Set.mem_diff]
  exact hPreEq
