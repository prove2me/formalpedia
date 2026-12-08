-- Prove2me | solution 2 for BookProof.DampedOscillatorEnergy.total_probability_conserved
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:55:32.467998+00:00
-- url     : https://prove2.me/submissions/e6552443-932d-46e3-818f-43e2050649c3

-- Generated from ChapterDampedOscillatorEnergy.lean — theorem BookProof.DampedOscillatorEnergy.total_probability_conserved
import Mathlib
import Definitions.hex_c4.hex_c0.Def_ChapterDampedOscillatorEnergy
open BookProof.DampedOscillatorEnergy



open MeasureTheory
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Measurable T) :
    (μ.map T) Set.univ = 1 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold map; try unfold Set.univ; first | fun_prop | continuity | measurability | simp_all | aesop)
