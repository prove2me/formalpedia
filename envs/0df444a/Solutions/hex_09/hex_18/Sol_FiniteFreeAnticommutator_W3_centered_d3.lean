-- Prove2me | solution 1 for FiniteFreeAnticommutator.W3_centered_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:38:52.520867+00:00
-- url     : https://prove2.me/submissions/14a5ef6f-5057-44fc-a5ea-9a220e20d00d

theorem solution (mu x1 x2 x3 : Int) (hsum : x1 + x2 + x3 = 0) :
    let a1 := mu + x1
    let a2 := mu + x2
    let a3 := mu + x3
    let s1 := a1 + a2 + a3
    let s2 := a1 * a2 + a1 * a3 + a2 * a3
    let s3 := a1 * a2 * a3
    let p2 := x1 * x1 + x2 * x2 + x3 * x3
    let p3 := x1 * x1 * x1 + x2 * x2 * x2 + x3 * x3 * x3
    s1 * s2 - 9 * s3 = 3 * (mu * p2 - p3) := by
  grind
