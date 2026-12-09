-- Prove2me | solution 1 for RH1E6S04.group_065
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T11:00:27.613677+00:00
-- url     : https://prove2.me/submissions/6c704c38-834c-44c0-a619-155ccf4aef2a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3b.hex_c9.Thm_RH1E6S04_part_065_0
import Theorems.hex_91.hex_1c.Thm_RH1E6S04_part_065_1
import Theorems.hex_d2.hex_22.Thm_RH1E6S04_part_065_2
import Theorems.hex_60.hex_a6.Thm_RH1E6S04_part_065_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_065 : RS5.BandZeros ((22170625728 : ℝ) / 65536) ((22209007565 : ℝ) / 65536) 1016 := by
  have g0 := part_065_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_065_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_065_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_065_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22170625728 : ℝ) / 65536) ((22209007565 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_065 <;> assumption
