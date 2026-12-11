-- Prove2me | solution 1 for FiniteFreeAnticommutator.d4_indefinite_biquadratic_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:40:39.565722+00:00
-- url     : https://prove2.me/submissions/f601e97b-98a2-412c-b72d-e63c86b75864

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution :
    (-12 : Int) * (-12) - 4 * 15 * 4 = -96 ∧ (-96 : Int) < 0 := by norm_num
