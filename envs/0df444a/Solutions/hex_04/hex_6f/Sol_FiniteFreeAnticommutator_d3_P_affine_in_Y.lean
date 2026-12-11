-- Prove2me | solution 1 for FiniteFreeAnticommutator.d3_P_affine_in_Y
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:41:17.11496+00:00
-- url     : https://prove2.me/submissions/b9a3f8fe-9f37-437a-9b8e-7354e0dd0bff

theorem solution (ta u V w : Int) :
    let tb := w - V
    let x0 := 2 * (ta - u) * w
    let s3 := ta * ta * ta - 3 * ta + 2 * u
    let t3 := tb * tb * tb - 3 * tb - 2 * V
    let P  := x0 * x0 * x0 - 6 * ta * tb * x0 * x0 + 12 * (ta * ta - 1) * (tb * tb - 1) * x0 - 8 * s3 * t3
    let Y  := 1 - V * V
    let A0 := 8 * (1 - u * u) * (w * w) * (u * w - 3 * ta * V)
    P = A0 + (8 * s3 * (3 * w - V) - 24 * (ta * ta - 1) * (ta - u) * w) * Y := by
  grind
