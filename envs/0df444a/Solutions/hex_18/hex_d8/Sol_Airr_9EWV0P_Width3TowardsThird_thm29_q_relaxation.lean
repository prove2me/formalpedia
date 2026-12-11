-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm29_q_relaxation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:29:30.531433+00:00
-- url     : https://prove2.me/submissions/5339a967-5546-47c0-a337-ef7a5c67306e

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (S q d0 A : Int) (hq : q ≤ d0) (hA : 0 ≤ A) :
    (S - d0) * A ≤ (S - q) * A :=
  Int.mul_le_mul_of_nonneg_right (by omega) hA
