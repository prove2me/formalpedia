-- Prove2me | solution 1 for BesselWronskianParity.wronskian_pair_antisym
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:58:10.997846+00:00
-- url     : https://prove2.me/submissions/65766f5a-7cf9-4511-a63e-990c1c865b01

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution
    (m n a_m a_n b_m b_n s_m c_m s_n c_n : Int) :
    2 * ((m * a_m * c_m) * (b_n * s_n) - (a_m * s_m) * (n * b_n * c_n)
       + (n * a_n * c_n) * (b_m * s_m) - (a_n * s_n) * (m * b_m * c_m))
    = (a_m * b_n - a_n * b_m)
      * ((m - n) * (s_m * c_n + c_m * s_n) + (m + n) * (c_m * s_n - s_m * c_n)) := by
  grind
