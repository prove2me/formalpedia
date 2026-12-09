-- Prove2me | solution 1 for RH1E6S17.group_046
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:22:41.301421+00:00
-- url     : https://prove2.me/submissions/6e6052fd-aa3e-47e7-a8f0-f6c66305f5ab

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_db.hex_71.Thm_RH1E6S17_part_046_0
import Theorems.hex_a6.hex_72.Thm_RH1E6S17_part_046_1
import Theorems.hex_34.hex_7c.Thm_RH1E6S17_part_046_2
import Theorems.hex_30.hex_3e.Thm_RH1E6S17_part_046_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_046 : RS5.BandZeros ((63871091723 : ℝ) / 65536) ((63906112054 : ℝ) / 65536) 1016 := by
  have g0 := part_046_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_046_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_046_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_046_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63871091723 : ℝ) / 65536) ((63906112054 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_046 <;> assumption
