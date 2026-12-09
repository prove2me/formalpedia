-- Prove2me | solution 1 for RH1E6S09.group_066
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T14:07:49.496645+00:00
-- url     : https://prove2.me/submissions/73a6423f-7a45-4e6b-a920-807e84062b31

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e0.hex_ce.Thm_RH1E6S09_part_066_0
import Theorems.hex_78.hex_b9.Thm_RH1E6S09_part_066_1
import Theorems.hex_8c.hex_85.Thm_RH1E6S09_part_066_2
import Theorems.hex_cc.hex_75.Thm_RH1E6S09_part_066_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_066 : RS5.BandZeros ((38464202374 : ℝ) / 65536) ((38500737699 : ℝ) / 65536) 1016 := by
  have g0 := part_066_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_066_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_066_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_066_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38464202374 : ℝ) / 65536) ((38500737699 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_066 <;> assumption
