-- Prove2me | solution 1 for TrulySubquadratic3SUM.threeSum_bound
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-15T00:04:31.957104+00:00
-- url     : https://prove2.me/submissions/b1355312-eda1-40f1-9b75-fb8199908074

import Definitions.hex_d9.hex_90.Def_WSubmission
set_option autoImplicit false
theorem solution :
    EndStatement.ThreeSum.SolvedInTime (19202794081847461 / 10000000000000000 : ℚ) :=
  ThreeSum.weighted_solved_above_internal _ (by norm_num)
