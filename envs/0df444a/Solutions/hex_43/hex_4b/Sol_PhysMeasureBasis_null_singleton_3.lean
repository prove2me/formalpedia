-- Prove2me | solution 3 for PhysMeasureBasis.null_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:50.387728+00:00
-- url     : https://prove2.me/submissions/22c6e829-1eb7-41b7-9618-73603b8893db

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
