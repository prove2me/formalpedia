-- Prove2me | solution 1 for Airr_9CNBJ8.RateInheritanceDavies.RatQ.add_right_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:33:31.47911+00:00
-- url     : https://prove2.me/submissions/c0a2d0fd-8b75-4dc5-b836-7aab5ae04594

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8
import Theorems.hex_42.hex_d7.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_add_comm
import Theorems.hex_cc.hex_ec.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_add_left_neg

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution (x : RatQ) : x + -x = 0 := by rw [add_comm, add_left_neg]
