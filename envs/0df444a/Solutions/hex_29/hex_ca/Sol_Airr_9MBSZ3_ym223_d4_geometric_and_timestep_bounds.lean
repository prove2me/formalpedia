-- Prove2me | solution 1 for Airr_9MBSZ3.ym223_d4_geometric_and_timestep_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:01:52.422429+00:00
-- url     : https://prove2.me/submissions/95bbcdaf-86b5-45d2-b148-75a27379f063

import Theorems.hex_b2.hex_60.Thm_Airr_9MBSZ3_lt_add_succ_z

open Airr_9MBSZ3

theorem solution :
    (23094 * 23094 * 3 < 16 * 10000 * 10000) ∧
    (14142 * 14142 < 2 * 10000 * 10000) ∧
    (2 * 10000 * 10000 < 14143 * 14143) :=
  ⟨lt_add_succ_z (23094 * 23094 * 3) 1491,
   lt_add_succ_z (14142 * 14142) 3835,
   lt_add_succ_z (2 * 10000 * 10000) 24448⟩
