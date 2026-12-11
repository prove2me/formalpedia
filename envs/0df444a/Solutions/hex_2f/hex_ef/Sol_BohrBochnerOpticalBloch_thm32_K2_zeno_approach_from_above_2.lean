-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm32_K2_zeno_approach_from_above
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:44:26.075192+00:00
-- url     : https://prove2.me/submissions/9965646b-5373-4bae-a70e-0d8c2d5b33a3

theorem solution (g h : Int) :
    let k := 1 - h * h
    let pk2 := 16 * g * k * k * k
             - 4 * (6 * g * g + 8 * g + 1) * k * k
             + 4 * (2 * g * g * g + 9 * g * g + 6 * g + 1) * k
             - (2 * g + 1) * (2 * g + 1) * (2 * g + 1)
             + 4 * h * h * (g - 1) * (g - 1) * (2 * g + 3 - 4 * k)
    pk2 = -8 * h * h * (1 + h * h) * g * g
        + (2 + 8 * h * h - 16 * h * h * h * h - 16 * h * h * h * h * h * h) * g
        + (12 * h * h * h * h - 1) := by
  grind
