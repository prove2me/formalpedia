-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm17_optical_bloch_infinite_T_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:40:53.024415+00:00
-- url     : https://prove2.me/submissions/721b9172-10b0-42b7-88c6-1ea2fc1ea7fe

import Mathlib
theorem solution (Om_num Om_den : Int) :
    let gd : Int := 1
    let gu : Int := 1
    gd * gu * (gd + gu) * (gd + gu) * Om_den * Om_den -
    2 * Om_num * Om_num * (3 * gd * gd + 2 * gd * gu + gu * gu) =
    4 * (Om_den * Om_den - 3 * Om_num * Om_num) := by
  intro gd gu
  simp only [gd, gu]; ring
