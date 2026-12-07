-- Prove2me | solution 2 for AvramDividend.Classical.measurable_finite_mass_bin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:04.281134+00:00
-- url     : https://prove2.me/submissions/70011fa2-bb4f-4644-a91e-1604e9790af9

import Definitions.hex_9d.hex_9c.Def_AvramDividend_Classical_ReflectionBarrier
import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (m : Ω → ℝ≥0∞) (hm : Measurable m) (n : ℕ) :
    MeasurableSet
      {ω : Ω | m ω ≤ (n + 1 : ℝ≥0∞) ∧
        (n = 0 ∨ (n : ℝ≥0∞) < m ω)} := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
