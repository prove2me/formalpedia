-- Prove2me | solution 1 for CartanSymmetricSpaceSync.chss_ci_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:37:35.056272+00:00
-- url     : https://prove2.me/submissions/e4089593-fb8e-473a-9461-463676e6a175

theorem solution (S Q P : Int) (hP : 2 * P = S * S - Q) :
    4 * (S * S) + 4 * S - 4 * (S - Q) = 8 * Q + 8 * P := by
  omega
