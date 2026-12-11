-- Prove2me | solution 1 for FiniteFreeAnticommutator.d3_indefinite_counterexample_U3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:42:30.475587+00:00
-- url     : https://prove2.me/submissions/29f51767-43c9-452a-8cbf-b8d66b7b7cd0

theorem solution :
    let a : Int := 3; let b : Int := -2; let c : Int := -4; let d : Int := -8
    let disc := b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d -
                27 * a * a * d * d + 18 * a * b * c * d
    disc = -18432 ∧ disc < 0 := by
  decide
