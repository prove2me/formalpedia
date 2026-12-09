-- Prove2me | solution 1 for RH1E6S08.group_082
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:00:58.72341+00:00
-- url     : https://prove2.me/submissions/6f38bca9-7338-4192-a607-c5990ebfe031

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_22.hex_3e.Thm_RH1E6S08_part_082_0
import Theorems.hex_c8.hex_81.Thm_RH1E6S08_part_082_1
import Theorems.hex_ec.hex_ce.Thm_RH1E6S08_part_082_2
import Theorems.hex_b4.hex_6e.Thm_RH1E6S08_part_082_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_082 : RS5.BandZeros ((35796085378 : ℝ) / 65536) ((35832865037 : ℝ) / 65536) 1016 := by
  have g0 := part_082_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_082_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_082_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_082_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35796085378 : ℝ) / 65536) ((35832865037 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_082 <;> assumption
