-- Prove2me | solution 1 for RH1E6S13.group_020
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T21:24:21.567155+00:00
-- url     : https://prove2.me/submissions/40dc02f1-a6fd-47a8-9d2e-c8e541ffdca3

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_05.hex_68.Thm_RH1E6S13_part_020_0
import Theorems.hex_40.hex_08.Thm_RH1E6S13_part_020_1
import Theorems.hex_65.hex_bb.Thm_RH1E6S13_part_020_2
import Theorems.hex_ce.hex_19.Thm_RH1E6S13_part_020_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_020 : RS5.BandZeros ((49867328335 : ℝ) / 65536) ((49903071339 : ℝ) / 65536) 1016 := by
  have g0 := part_020_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_020_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_020_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_020_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49867328335 : ℝ) / 65536) ((49903071339 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_020 <;> assumption
