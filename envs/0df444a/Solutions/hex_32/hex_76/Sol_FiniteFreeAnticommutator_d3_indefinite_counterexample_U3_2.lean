-- Prove2me | solution 2 for FiniteFreeAnticommutator.d3_indefinite_counterexample_U3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:42:45.54505+00:00
-- url     : https://prove2.me/submissions/690f7f46-01f4-48d1-8e88-7781d990fd7d

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution :
    let a : Int := 3; let b : Int := -2; let c : Int := -4; let d : Int := -8
    let disc := b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d -
                27 * a * a * d * d + 18 * a * b * c * d
    disc = -18432 ∧ disc < 0 := by
  intro a b c d disc
  simp only [disc, a, b, c, d]
  norm_num
