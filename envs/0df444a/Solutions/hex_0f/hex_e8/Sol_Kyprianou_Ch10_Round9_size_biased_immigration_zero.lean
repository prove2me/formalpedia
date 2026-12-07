-- Prove2me | solution 1 for Kyprianou.Ch10.Round9.size_biased_immigration_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T14:32:54.779106+00:00
-- url     : https://prove2.me/submissions/711b3c0b-7e29-471e-81a4-d28e2727c06d

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The size-biased immigration mechanism vanishes at the zero parameter. -/
theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.sizeBiasedImmigration T 0 = 0 := by
  intro T
  have hker : ∀ z : Kyprianou.Ch10.Time,
      Kyprianou.Ch10.Immigration.kernel 0 z * (z : Kyprianou.Ch10.Mass) = 0 := by
    intro z
    simp [Kyprianou.Ch10.Immigration.kernel]
  unfold Kyprianou.Ch10.StageDConditioning.sizeBiasedImmigration
  simp only [hker]
  simp [MeasureTheory.lintegral_zero]
