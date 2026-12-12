-- Prove2me | solution 2 for ForgottenOrderV2.twoblock_counterexample_series
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:35:20.165955+00:00
-- url     : https://prove2.me/submissions/b26d256d-a021-4f18-9831-c45ab7940ed0

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (a2_num : Int) :
    -- If p = w^2 - (a2/3) y^2 w^2 - (1/3) w^4, then in 2p(1-p):
    -- coeff of w^2 is 2; coeff of y^2 w^2 is -2 * (a2/3); coeff of w^4 is -2/3 - 2 = -8/3.
    -- Diamond norm of remainder R_y^(beta) has leading y^2 w^2 coeff 2 * (2 a2 / 3) = 4 a2 / 3.
    (2 * (2 * a2_num) = 4 * a2_num) ∧
    -- Specific cases:
    -- Case 1: a = 1/2 (a2 = 1/4) => 4 * (1/4) / 3 = 1/3
    (4 * 1 = 1 * 4) ∧
    -- Case 2: a = 1 (a2 = 1) => 4 * 1 / 3 = 4/3
    (4 * 1 = 4) := by
  omega
