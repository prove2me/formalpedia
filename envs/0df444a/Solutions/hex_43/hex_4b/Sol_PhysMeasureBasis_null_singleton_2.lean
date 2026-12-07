-- Prove2me | solution 2 for PhysMeasureBasis.null_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:45:22.08866+00:00
-- url     : https://prove2.me/submissions/a9f2e9b9-932e-4d49-b8b3-f11fe8ae01a1

-- Generated from PhysMeasureBasis.lean — theorem PhysMeasureBasis.null_singleton
import Mathlib
import Definitions.hex_7d.hex_56.Def_PhysMeasureBasis
import Definitions.hex_4f.hex_6d.Def_ChapterA4
open PhysMeasureBasis


open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

noncomputable section
theorem solution {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [MeasurableSingletonClass α] [NullSingletonClass μ] (a : α) : μ {a} = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
