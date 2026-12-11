-- Prove2me | solution 1 for FiniteFreeAnticommutator.d3_pivot_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:40:32.322286+00:00
-- url     : https://prove2.me/submissions/aa362792-308b-4ea0-9d2a-571516913a2a

theorem solution (ta u v w : Int) :
    let tb := v + w
    let x0 := 2 * (ta - u) * w
    let dP  := 3 * x0 * x0 - 4 * (3 * ta * tb) * x0 + 12 * (ta * ta - 1) * (tb * tb - 1)
    let ddP := 6 * x0 - 4 * (3 * ta * tb)
    dP = -12 * (1 - u * u) * (w * w) + 24 * v * (ta * u - 1) * w - 12 * (ta * ta - 1) * (1 - v * v) ∧
    ddP = -12 * (ta * v + u * w) := by
  grind
