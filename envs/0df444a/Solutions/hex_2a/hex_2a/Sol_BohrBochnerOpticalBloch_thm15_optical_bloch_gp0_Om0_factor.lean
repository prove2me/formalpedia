-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm15_optical_bloch_gp0_Om0_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:40:31.827728+00:00
-- url     : https://prove2.me/submissions/453a8104-3ca1-4b7d-b5f3-ff14cdd5f61a

theorem solution (gd gu k : Int) :
    4 * gd * gu * k * k - 4 * (gd + gu) * (gd * gu) * k + gd * gu * (gd + gu) * (gd + gu) =
    gd * gu * (2 * k - (gd + gu)) * (2 * k - (gd + gu)) := by
  grind
