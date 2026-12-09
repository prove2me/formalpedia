-- Prove2me | solution 1 for RH1E6S12.group_090
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:51:29.546092+00:00
-- url     : https://prove2.me/submissions/e81f01d3-ad77-4f95-8665-5a8051e675f8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_53.hex_00.Thm_RH1E6S12_part_090_0
import Theorems.hex_d1.hex_0d.Thm_RH1E6S12_part_090_1
import Theorems.hex_5a.hex_93.Thm_RH1E6S12_part_090_2
import Theorems.hex_7a.hex_f8.Thm_RH1E6S12_part_090_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_090 : RS5.BandZeros ((49105711036 : ℝ) / 65536) ((49141508855 : ℝ) / 65536) 1016 := by
  have g0 := part_090_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_090_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_090_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_090_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((49105711036 : ℝ) / 65536) ((49141508855 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_090 <;> assumption
