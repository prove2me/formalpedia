-- Prove2me | solution 2 for GlobalRatioMonotonicity.five_family_scale_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:39:30.003701+00:00
-- url     : https://prove2.me/submissions/0790a068-b588-4add-ab0a-5f17bd2531bf

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution
    (beta d lam j jy s sy U0 U1 U2 B0 B1 : Rat)
    (hdb : d * beta = 1) :
    let y := lam * lam * d * d / 4
    let A0hat := j * d * d * U0 + 2 * s * U1
    let A1hat := jy * d * d * d * d * U0 + (j + 2 * sy) * d * d * U1 + 2 * s * U2
    let Phat := A0hat * B0 + (lam * lam / 4) * (A1hat * B0 - A0hat * B1)
    A0hat * B0 + y * beta * beta * (A1hat * B0 - A0hat * B1) = Phat := by
  dsimp only
  have hdb2 : (d * beta) * (d * beta) = 1 := by rw [hdb]; grind
  have h1 : (lam * lam * d * d / 4) * beta * beta = lam * lam / 4 := by grind
  grind
