-- Prove2me | solution 1 for FiniteFreeAnticommutator.variance_sos_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:38:07.409313+00:00
-- url     : https://prove2.me/submissions/2fc4ac0e-2dc6-460c-adfc-be6fc9a34892

theorem solution (a1 a2 a3 : Int) :
    let s1 := a1 + a2 + a3
    let s2 := a1 * a2 + a1 * a3 + a2 * a3
    2 * (s1 * s1) - 6 * s2 =
      (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a2 - a3) * (a2 - a3) := by
  grind
