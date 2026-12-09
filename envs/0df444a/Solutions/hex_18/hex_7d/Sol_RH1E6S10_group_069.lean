-- Prove2me | solution 1 for RH1E6S10.group_069
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:15:41.82628+00:00
-- url     : https://prove2.me/submissions/d450df8f-a30c-4edb-9ffc-0b5a659a9c7e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6d.hex_4d.Thm_RH1E6S10_part_069_0
import Theorems.hex_12.hex_c1.Thm_RH1E6S10_part_069_1
import Theorems.hex_3b.hex_6e.Thm_RH1E6S10_part_069_2
import Theorems.hex_42.hex_55.Thm_RH1E6S10_part_069_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_069 : RS5.BandZeros ((41832221392 : ℝ) / 65536) ((41868499943 : ℝ) / 65536) 1016 := by
  have g0 := part_069_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_069_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_069_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_069_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41832221392 : ℝ) / 65536) ((41868499943 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_069 <;> assumption
