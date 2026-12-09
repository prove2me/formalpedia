-- Prove2me | solution 1 for RH1E6S09.group_059
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T13:24:35.341778+00:00
-- url     : https://prove2.me/submissions/5aa29d98-04a3-4c28-8e57-2e0a09b8f91c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_40.hex_fc.Thm_RH1E6S09_part_059_0
import Theorems.hex_cb.hex_fc.Thm_RH1E6S09_part_059_1
import Theorems.hex_fe.hex_a3.Thm_RH1E6S09_part_059_2
import Theorems.hex_dd.hex_00.Thm_RH1E6S09_part_059_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_059 : RS5.BandZeros ((38208243096 : ℝ) / 65536) ((38244823030 : ℝ) / 65536) 1016 := by
  have g0 := part_059_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_059_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_059_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_059_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38208243096 : ℝ) / 65536) ((38244823030 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_059 <;> assumption
