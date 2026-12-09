-- Prove2me | solution 1 for RH1E6S15.group_076
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T12:54:27.882817+00:00
-- url     : https://prove2.me/submissions/c0c9c23a-c6b9-4c01-9c04-b891edf05aa4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_13.hex_f8.Thm_RH1E6S15_part_076_0
import Theorems.hex_7c.hex_f4.Thm_RH1E6S15_part_076_1
import Theorems.hex_75.hex_b6.Thm_RH1E6S15_part_076_2
import Theorems.hex_32.hex_23.Thm_RH1E6S15_part_076_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_076 : RS5.BandZeros ((58391250975 : ℝ) / 65536) ((58426544715 : ℝ) / 65536) 1016 := by
  have g0 := part_076_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_076_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_076_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_076_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58391250975 : ℝ) / 65536) ((58426544715 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_076 <;> assumption
