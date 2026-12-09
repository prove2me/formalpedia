-- Prove2me | solution 1 for RH1E6S16.group_048
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T17:07:30.448347+00:00
-- url     : https://prove2.me/submissions/61f352f4-2303-46e1-83c3-67b9eca65d2e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3a.hex_a0.Thm_RH1E6S16_part_048_0
import Theorems.hex_ff.hex_37.Thm_RH1E6S16_part_048_1
import Theorems.hex_74.hex_51.Thm_RH1E6S16_part_048_2
import Theorems.hex_99.hex_c0.Thm_RH1E6S16_part_048_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_048 : RS5.BandZeros ((60671823157 : ℝ) / 65536) ((60706974893 : ℝ) / 65536) 1016 := by
  have g0 := part_048_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_048_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_048_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_048_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60671823157 : ℝ) / 65536) ((60706974893 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_048 <;> assumption
