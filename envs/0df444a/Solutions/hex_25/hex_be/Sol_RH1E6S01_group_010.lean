-- Prove2me | solution 1 for RH1E6S01.group_010
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:49:03.277184+00:00
-- url     : https://prove2.me/submissions/0a661f34-2554-4988-9b64-756282dc9503

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_bd.hex_b7.Thm_RH1E6S01_part_010_0
import Theorems.hex_c7.hex_0f.Thm_RH1E6S01_part_010_1
import Theorems.hex_53.hex_37.Thm_RH1E6S01_part_010_2
import Theorems.hex_1b.hex_62.Thm_RH1E6S01_part_010_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_010 : RS5.BandZeros ((10244561368 : ℝ) / 65536) ((10285875945 : ℝ) / 65536) 1016 := by
  have g0 := part_010_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_010_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_010_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_010_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10244561368 : ℝ) / 65536) ((10285875945 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_010 <;> assumption
