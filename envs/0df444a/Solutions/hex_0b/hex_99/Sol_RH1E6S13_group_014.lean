-- Prove2me | solution 1 for RH1E6S13.group_014
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:45:07.708225+00:00
-- url     : https://prove2.me/submissions/33292491-392a-404c-90a8-006a999fa38c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_60.hex_8f.Thm_RH1E6S13_part_014_0
import Theorems.hex_50.hex_c1.Thm_RH1E6S13_part_014_1
import Theorems.hex_2a.hex_fb.Thm_RH1E6S13_part_014_2
import Theorems.hex_6c.hex_47.Thm_RH1E6S13_part_014_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_014 : RS5.BandZeros ((49652824268 : ℝ) / 65536) ((49688571638 : ℝ) / 65536) 1016 := by
  have g0 := part_014_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_014_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_014_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_014_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49652824268 : ℝ) / 65536) ((49688571638 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_014 <;> assumption
