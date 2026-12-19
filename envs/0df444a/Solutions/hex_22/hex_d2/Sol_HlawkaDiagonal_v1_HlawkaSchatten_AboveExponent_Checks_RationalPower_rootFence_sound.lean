-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rootFence_sound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T08:57:26.065872+00:00
-- url     : https://prove2.me/submissions/f3489509-10a9-4c78-a148-300b6985ac78

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Theorems.hex_2e.hex_97.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rpow_natFraction_le_iff
import Theorems.hex_54.hex_40.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_le_rpow_natFraction_iff
import Theorems.hex_ae.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rootFence_eq_true
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
/-- A true rational fence contains the rational power of every actual real input. -/
theorem solution {I : RatBounds} {m n : ℕ} {L U : ℚ}
    (h : rootFence I m n L U = true) {x : ℝ} (hx : Contains I x) :
    Contains (⟨L, U⟩ : RatBounds) (x ^ ((m : ℝ) / (n : ℝ))) := by
  rcases (rootFence_eq_true I m n L U).mp h with
    ⟨_hI, hlo, hn, hL, hLU, hLower, hUpper⟩
  have hlo' : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
  have hx₀ : 0 ≤ x := hlo'.trans hx.1
  have hL' : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hU' : (0 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hL.trans hLU
  have hLower' : (L : ℝ) ^ n ≤ (I.lo : ℝ) ^ m := by exact_mod_cast hLower
  have hUpper' : (I.hi : ℝ) ^ m ≤ (U : ℝ) ^ n := by exact_mod_cast hUpper
  refine ⟨(le_rpow_natFraction_iff hx₀ hL' hn).mpr ?_,
    (rpow_natFraction_le_iff hx₀ hU' hn).mpr ?_⟩
  · exact hLower'.trans (pow_le_pow_left₀ hlo' hx.1 m)
  · exact (pow_le_pow_left₀ hx₀ hx.2 m).trans hUpper'
