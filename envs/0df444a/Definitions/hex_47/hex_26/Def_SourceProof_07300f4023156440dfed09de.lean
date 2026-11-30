-- Prove2me | Definitions.hex_47.hex_26.Def_SourceProof_07300f4023156440dfed09de
-- name    : SourceProof_07300f4023156440dfed09de
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-19T08:02:13.404095+00:00
-- url     : https://prove2.me/theorems/47265c90-ad98-4a1c-a66e-e7e7e14118ac
-- title:
--   LevyStochCalc source proof: coveringNumber_closedBall_le_three_mul
-- statement:
--   Auxiliary theorem proved in the original LevyStochCalc source. Its proof and dependencies are retained verbatim from the certified extraction.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_e4.hex_cb.Def_BrownianMotion_Continuity_CoveringNumber_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covering and packing numbers

### References
- Vershynin, High-Dimensional Probability (section 4.2)
-/

@[expose] public section

open EMetric Set Metric
open scoped ENNReal NNReal

section PseudoEMetricSpace

variable {E : Type*} [PseudoEMetricSpace E] {r ε ε' : ℝ≥0} {A B C : Set E}

end PseudoEMetricSpace

section Volume

open MeasureTheory

section PseudoEMetricSpace
variable {X : Type*} [PseudoEMetricSpace X] {ε : ℝ≥0} {s N : Set X}

end PseudoEMetricSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {ε : ℝ≥0} {A : Set E} {C : Set E}

theorem _root_.Prove2MeSourceProof.h_07300f4023156440dfed09de [Nontrivial E]
    {x : E} {r : ℝ≥0} (hr_zero : r ≠ 0) (hε : ε ≤ r) :
    (coveringNumber ε (Metric.closedEBall x r) : ℝ≥0∞)
      ≤ (3 * r / (ε : ℝ≥0∞)) ^ (Module.finrank ℝ E) := by
  by_cases hε_zero : ε = 0
  · simp only [hε_zero, coveringNumber_zero, Metric.closedEBall_coe, ENNReal.coe_zero]
    rw [ENNReal.div_zero, ENNReal.top_pow]
    · exact le_top
    · exact Module.finrank_ne_zero
    · simp [hr_zero]
  refine (coveringNumber_closedBall_le _ _ _).trans ?_
  let d := Module.finrank ℝ E
  calc (2 * r / (ε : ℝ≥0∞) + 1) ^ d
  _ ≤ (2 * r / (ε : ℝ≥0∞) + r / (ε : ℝ≥0∞)) ^ d := by
    gcongr
    rw [ENNReal.le_div_iff_mul_le (.inl <| mod_cast hε_zero) (.inr (by simp)), one_mul]
    exact mod_cast hε
  _ = (3 * r / (ε : ℝ≥0∞)) ^ d := by
    congr
    rw [← two_add_one_eq_three, add_mul, one_mul, ENNReal.add_div]
end Volume


