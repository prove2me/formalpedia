-- Prove2me | solution 2 for BkmEntropicCurvature.thm12_general_OB_rotated_generator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:20:08.652072+00:00
-- url     : https://prove2.me/submissions/6e8d7d6e-ec9d-4c44-9288-74a2a207e8f6

theorem solution (g1 g2 Om : Int) :
    let ny := -2 * Om
    let nz := g2
    let ty := g2
    let tz := 2 * Om
    let lnn := ny * (g2 * ny + 2 * Om * nz) + nz * (-2 * Om * ny + g1 * nz)
    let ltt := ty * (g2 * ty + 2 * Om * tz) + tz * (-2 * Om * ty + g1 * tz)
    let lnt := ny * (g2 * ty + 2 * Om * tz) + nz * (-2 * Om * ty + g1 * tz)
    let ltn := ty * (g2 * ny + 2 * Om * nz) + tz * (-2 * Om * ny + g1 * nz)
    (lnn = g2 * (4 * Om * Om + g1 * g2)) /\
    (ltt = 4 * Om * Om * g1 + g2 * g2 * g2) /\
    (lnt = 2 * Om * (-4 * Om * Om + g1 * g2 - 2 * g2 * g2)) /\
    (ltn = 2 * Om * (4 * Om * Om + g1 * g2)) := by
  refine ⟨by grind, by grind, by grind, by grind⟩
