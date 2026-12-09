-- Prove2me | solution 1 for RH1E6S03.group_021
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:10:32.325894+00:00
-- url     : https://prove2.me/submissions/abc7aca3-d306-471c-a1ed-e3b2f80e21c4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7e.hex_65.Thm_RH1E6S03_part_021_0
import Theorems.hex_54.hex_d2.Thm_RH1E6S03_part_021_1
import Theorems.hex_7c.hex_29.Thm_RH1E6S03_part_021_2
import Theorems.hex_12.hex_ef.Thm_RH1E6S03_part_021_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_021 : RS5.BandZeros ((17211574131 : ℝ) / 65536) ((17250877819 : ℝ) / 65536) 1016 := by
  have g0 := part_021_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_021_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_021_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_021_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17211574131 : ℝ) / 65536) ((17250877819 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_021 <;> assumption
