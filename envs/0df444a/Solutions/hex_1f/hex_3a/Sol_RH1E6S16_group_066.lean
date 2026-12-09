-- Prove2me | solution 1 for RH1E6S16.group_066
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:18:29.432641+00:00
-- url     : https://prove2.me/submissions/b677ba4d-2d8d-4e9c-a234-af836bccb3bc

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_53.hex_eb.Thm_RH1E6S16_part_066_0
import Theorems.hex_88.hex_80.Thm_RH1E6S16_part_066_1
import Theorems.hex_db.hex_a4.Thm_RH1E6S16_part_066_2
import Theorems.hex_42.hex_e8.Thm_RH1E6S16_part_066_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_066 : RS5.BandZeros ((61304349658 : ℝ) / 65536) ((61339465276 : ℝ) / 65536) 1016 := by
  have g0 := part_066_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_066_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_066_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_066_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61304349658 : ℝ) / 65536) ((61339465276 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_066 <;> assumption
