-- Prove2me | solution 3 for AvramDividend.Classical.measurable_finite_mass_bin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:36:47.626585+00:00
-- url     : https://prove2.me/submissions/ef94fee9-cce6-4304-9515-a6cfce6b384c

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
