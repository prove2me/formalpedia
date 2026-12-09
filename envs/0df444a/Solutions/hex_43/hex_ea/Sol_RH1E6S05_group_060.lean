-- Prove2me | solution 1 for RH1E6S05.group_060
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T15:41:14.823089+00:00
-- url     : https://prove2.me/submissions/3c7ec11f-b3d1-4faa-a6ad-23ea7b04ec77

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_12.hex_ce.Thm_RH1E6S05_part_060_0
import Theorems.hex_f9.hex_4d.Thm_RH1E6S05_part_060_1
import Theorems.hex_19.hex_b0.Thm_RH1E6S05_part_060_2
import Theorems.hex_86.hex_58.Thm_RH1E6S05_part_060_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_060 : RS5.BandZeros ((25224545491 : ℝ) / 65536) ((25262506415 : ℝ) / 65536) 1016 := by
  have g0 := part_060_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_060_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_060_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_060_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25224545491 : ℝ) / 65536) ((25262506415 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_060 <;> assumption
