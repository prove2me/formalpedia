-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm17_optical_bloch_infinite_T_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:41:05.016216+00:00
-- url     : https://prove2.me/submissions/c2b80941-fcea-4b37-ad24-932f714e01bb

theorem solution (Om_num Om_den : Int) :
    let gd : Int := 1
    let gu : Int := 1
    gd * gu * (gd + gu) * (gd + gu) * Om_den * Om_den -
    2 * Om_num * Om_num * (3 * gd * gd + 2 * gd * gu + gu * gu) =
    4 * (Om_den * Om_den - 3 * Om_num * Om_num) := by
  grind
