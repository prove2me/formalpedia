-- Prove2me | solution 1 for Kyprianou.Ch05.jointMonotonePassageClockNonnegativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:51:05.481947+00:00
-- url     : https://prove2.me/submissions/bd82122e-f79e-4cde-a241-de7e97bcfc5b

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_ea.hex_38.Thm_Kyprianou_Ch05_monotonePassageClockNonnegativeV1
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution :
    ∃ T : ℝ × (NNReal → ℝ) → ENNReal, Measurable T ∧
      ∀ (x : ℝ) (f : NNReal → ℝ), 0 ≤ x → Monotone f → f 0 = 0 →
        T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
          {t : NNReal | 0 < t ∧ x < f t})  := by
  obtain ⟨A,hAm,hA⟩ := Kyprianou.Ch05.jointMonotonePassageClockBorelV1
  obtain ⟨B,hBm,hB⟩ := Kyprianou.Ch05.monotonePassageClockNonnegativeV1 0 le_rfl
  let T : ℝ × (NNReal → ℝ) → ENNReal := fun p => if 0 < p.1 then A p else B p.2
  refine ⟨T,Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    hAm (hBm.comp measurable_snd),?_⟩
  intro x f hx hm hz
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [T] using hB f hm hz
  · simpa only [T,if_pos h] using hA x f h hm hz
