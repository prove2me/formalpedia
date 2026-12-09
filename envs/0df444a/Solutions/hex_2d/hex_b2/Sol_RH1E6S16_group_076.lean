-- Prove2me | solution 1 for RH1E6S16.group_076
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:50:09.761792+00:00
-- url     : https://prove2.me/submissions/eb181cac-f4d7-4b59-9433-a80856ac290f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_50.hex_0a.Thm_RH1E6S16_part_076_0
import Theorems.hex_15.hex_ce.Thm_RH1E6S16_part_076_1
import Theorems.hex_fb.hex_11.Thm_RH1E6S16_part_076_2
import Theorems.hex_7e.hex_b8.Thm_RH1E6S16_part_076_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_076 : RS5.BandZeros ((61655499296 : ℝ) / 65536) ((61690618227 : ℝ) / 65536) 1016 := by
  have g0 := part_076_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_076_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_076_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_076_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61655499296 : ℝ) / 65536) ((61690618227 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_076 <;> assumption
