-- Prove2me | solution 1 for FiniteFreeAnticommutator.d4_quartic_invariant_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:43:26.53525+00:00
-- url     : https://prove2.me/submissions/84e5538c-7f5b-4c96-a18d-7a0a5f062d3b

theorem solution (a1 a2 a3 a4 : Int) :
    let s1 := a1 + a2 + a3 + a4
    let s2 := a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4
    let s3 := a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4
    let s4 := a1 * a2 * a3 * a4
    let p1 := (a1 - a2) * (a3 - a4)
    let p2 := (a1 - a3) * (a2 - a4)
    let p3 := (a1 - a4) * (a2 - a3)
    2 * (s2 * s2 - 3 * s1 * s3 + 12 * s4) = p1 * p1 + p2 * p2 + p3 * p3 := by
  grind
