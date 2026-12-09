-- Prove2me | solution 1 for RH1E6S13.group_009
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:30:29.725782+00:00
-- url     : https://prove2.me/submissions/365c0c74-dde6-493f-b639-db56b488a379

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e0.hex_54.Thm_RH1E6S13_part_009_0
import Theorems.hex_e9.hex_14.Thm_RH1E6S13_part_009_1
import Theorems.hex_15.hex_be.Thm_RH1E6S13_part_009_2
import Theorems.hex_08.hex_24.Thm_RH1E6S13_part_009_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_009 : RS5.BandZeros ((49474019174 : ℝ) / 65536) ((49509759964 : ℝ) / 65536) 1016 := by
  have g0 := part_009_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_009_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_009_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_009_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49474019174 : ℝ) / 65536) ((49509759964 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_009 <;> assumption
