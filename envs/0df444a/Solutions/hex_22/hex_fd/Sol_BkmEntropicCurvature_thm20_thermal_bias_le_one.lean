-- Prove2me | solution 1 for BkmEntropicCurvature.thm20_thermal_bias_le_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:22:01.451376+00:00
-- url     : https://prove2.me/submissions/a92a32a0-d216-45b6-9334-4ea6a35a28b3

theorem solution (gd gu : Int) (hgd : gd >= 0) (hgu : gu >= 0) :
    (gd + gu) * (gd + gu) - (gd - gu) * (gd - gu) >= 0 := by
  have h : (gd + gu) * (gd + gu) - (gd - gu) * (gd - gu) = 4 * (gd * gu) := by grind
  have hp : gd * gu >= 0 := Int.mul_nonneg hgd hgu
  omega
