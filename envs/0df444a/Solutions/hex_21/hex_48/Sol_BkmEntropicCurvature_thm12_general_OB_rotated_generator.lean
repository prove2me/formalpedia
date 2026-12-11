-- Prove2me | solution 1 for BkmEntropicCurvature.thm12_general_OB_rotated_generator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:16:35.328469+00:00
-- url     : https://prove2.me/submissions/5e42b605-4211-4ce2-b8f5-95b7c1ca3c28

import Mathlib.Tactic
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
  intro ny nz ty tz lnn ltt lnt ltn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [lnn, ltt, lnt, ltn, ny, nz, ty, tz] <;> ring
