-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rpow_natFraction_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T08:56:38.109117+00:00
-- url     : https://prove2.me/submissions/849fbc4a-ff3b-4b58-a269-95ab4549686a

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Theorems.hex_87.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rpow_natFraction_pow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
/-- Upper rational-power comparison, including zero base and zero numerator. -/
theorem solution {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {m n : ℕ} (hn : 0 < n) :
    x ^ ((m : ℝ) / (n : ℝ)) ≤ y ↔ x ^ m ≤ y ^ n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_iff (Real.rpow_nonneg hx ((m : ℝ) / (n : ℝ))) hy hn'
  rw [Real.rpow_natCast, Real.rpow_natCast, rpow_natFraction_pow hx m hn] at h
  exact h.symm
