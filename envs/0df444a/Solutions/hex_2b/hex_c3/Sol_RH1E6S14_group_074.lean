-- Prove2me | solution 1 for RH1E6S14.group_074
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:55:56.83918+00:00
-- url     : https://prove2.me/submissions/220644e6-d772-4db1-bb08-de5ea38a1f58

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ee.hex_49.Thm_RH1E6S14_part_074_0
import Theorems.hex_07.hex_9f.Thm_RH1E6S14_part_074_1
import Theorems.hex_37.hex_e4.Thm_RH1E6S14_part_074_2
import Theorems.hex_e3.hex_1e.Thm_RH1E6S14_part_074_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_074 : RS5.BandZeros ((55057066835 : ℝ) / 65536) ((55092527095 : ℝ) / 65536) 1016 := by
  have g0 := part_074_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_074_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_074_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_074_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55057066835 : ℝ) / 65536) ((55092527095 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_074 <;> assumption
