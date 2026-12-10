-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.zero_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:19:42.264902+00:00
-- url     : https://prove2.me/submissions/72c07790-6ae4-415d-83c6-17271473d15c

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_fd.hex_1f.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_comm
import Theorems.hex_52.hex_d4.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_zero
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a : RatQ) : 0 + a ≈ a := equiv_trans (add_comm 0 a) (add_zero a)
