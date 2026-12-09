-- Prove2me | solution 1 for RH1E6S12.group_089
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:51:27.549968+00:00
-- url     : https://prove2.me/submissions/97f620ae-f151-4657-a435-1d66f5b059d5

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f8.hex_ac.Thm_RH1E6S12_part_089_0
import Theorems.hex_78.hex_ad.Thm_RH1E6S12_part_089_1
import Theorems.hex_a6.hex_69.Thm_RH1E6S12_part_089_2
import Theorems.hex_12.hex_96.Thm_RH1E6S12_part_089_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_089 : RS5.BandZeros ((49069938753 : ℝ) / 65536) ((49105711036 : ℝ) / 65536) 1016 := by
  have g0 := part_089_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_089_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_089_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_089_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((49069938753 : ℝ) / 65536) ((49105711036 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_089 <;> assumption
