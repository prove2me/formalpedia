-- Prove2me | solution 1 for RH1E6S13.group_005
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:13:02.566959+00:00
-- url     : https://prove2.me/submissions/ffaf8daa-67b1-4e05-ba2f-a0b16b1cb6a5

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ff.hex_0e.Thm_RH1E6S13_part_005_0
import Theorems.hex_ad.hex_ce.Thm_RH1E6S13_part_005_1
import Theorems.hex_21.hex_ea.Thm_RH1E6S13_part_005_2
import Theorems.hex_66.hex_d0.Thm_RH1E6S13_part_005_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_005 : RS5.BandZeros ((49330910669 : ℝ) / 65536) ((49366686718 : ℝ) / 65536) 1016 := by
  have g0 := part_005_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_005_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_005_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_005_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49330910669 : ℝ) / 65536) ((49366686718 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_005 <;> assumption
