-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm12_bochner_qudit_ceiling_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:36:03.172957+00:00
-- url     : https://prove2.me/submissions/6044717c-1eed-4306-aab5-7b690bdf8893

import Mathlib

theorem solution :
    (3 * (3 - 1) = (6 : Int)) /\ (6 < 3 * 3 - 2) /\
    (4 * (4 - 1) = (12 : Int)) /\ (12 < 4 * 4 - 2) /\
    (5 * (5 - 1) = (20 : Int)) /\ (20 < 5 * 5 - 2) := by
  norm_num
