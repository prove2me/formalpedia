-- Prove2me | solution 1 for RH1E6S01.group_013
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:56:09.709189+00:00
-- url     : https://prove2.me/submissions/1d97f346-ed6c-4673-a7f2-8d1b0294b712

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ed.hex_6e.Thm_RH1E6S01_part_013_0
import Theorems.hex_0e.hex_1a.Thm_RH1E6S01_part_013_1
import Theorems.hex_10.hex_1e.Thm_RH1E6S01_part_013_2
import Theorems.hex_23.hex_15.Thm_RH1E6S01_part_013_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_013 : RS5.BandZeros ((10368486513 : ℝ) / 65536) ((10409762340 : ℝ) / 65536) 1016 := by
  have g0 := part_013_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_013_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_013_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_013_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10368486513 : ℝ) / 65536) ((10409762340 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_013 <;> assumption
