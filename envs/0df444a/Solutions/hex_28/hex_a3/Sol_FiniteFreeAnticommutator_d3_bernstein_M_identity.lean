-- Prove2me | solution 1 for FiniteFreeAnticommutator.d3_bernstein_M_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:42:01.960522+00:00
-- url     : https://prove2.me/submissions/46d38746-654c-4ba6-b683-9c3d419733d5

theorem solution (x y : Int) :
    let ta := 1 + x
    let u  := 1 - y
    let negM := ta * ta * ta * (u * u + 2) - 9 * ta * ta * u +
                ta * (6 * u * u + 3) - u * u * u - 2 * u
    negM = (2 + (1 - y) * (1 - y)) * (x * x * x) +
           3 * y * (1 + y) * (x * x) +
           9 * (y * y) * x +
           (y * y) * (4 + y) := by
  grind
