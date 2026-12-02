-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftedSliceBoundV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:25:33.199295+00:00
-- url     : https://prove2.me/submissions/34a40945-ef55-4d96-a9d7-a47d2cbb1841

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
import Theorems.hex_08.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointExcursionV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_fe.hex_43.Thm_Kyprianou_Ch06_Bridges_tailShiftStrictMonoV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    (∀ a : NNReal × ExcursionMarkV2,
      s < a.1 → a.1 ≤ t → a.1 - s ≤ t - s) ∧
      (∀ a : NNReal × ExcursionMarkV2,
        s < a.1 → a.1 ≤ t → a.1 - s ≤ t) ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)) := by
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hCover := Kyprianou.Ch06.Bridges.priorTailSliceCoverV2 s t hle
  have hShiftPair := Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 s
  have hShiftMeas : Measurable (fun c : NNReal × ExcursionMarkV2 =>
      (c.1 - s, c.2)) := by
    obtain ⟨hm, _⟩ := hShiftPair
    exact hm
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hStrict := Kyprianou.Ch06.Bridges.tailShiftStrictMonoV2 s
  have hDisj := Kyprianou.Ch06.Bridges.priorTailDisjointExcursionV2
  have hBound : ∀ a : NNReal × ExcursionMarkV2,
      s < a.1 → a.1 ≤ t → a.1 - s ≤ t - s := by
    intro a hs hat
    exact tsub_le_tsub_right hat s
  have hBoundT : ∀ a : NNReal × ExcursionMarkV2,
      s < a.1 → a.1 ≤ t → a.1 - s ≤ t := by
    intro a hs hat
    exact le_trans tsub_le_self hat
  have hMeasMid : MeasurableSet
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} := by
    obtain ⟨_, hmid, _, _, _⟩ := hCover
    exact hmid
  have hMonoUse : ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    obtain ⟨hsub, _, _, _⟩ := hMono
    exact hsub
  exact ⟨hBound, hBoundT, hMeasMid, hShiftMeas⟩
