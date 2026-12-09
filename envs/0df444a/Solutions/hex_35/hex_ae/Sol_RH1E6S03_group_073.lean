-- Prove2me | solution 1 for RH1E6S03.group_073
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:06:03.689594+00:00
-- url     : https://prove2.me/submissions/f8cae2dc-e29d-4c02-ba81-54cb60553b7b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_29.hex_7c.Thm_RH1E6S03_part_073_0
import Theorems.hex_02.hex_df.Thm_RH1E6S03_part_073_1
import Theorems.hex_0d.hex_4c.Thm_RH1E6S03_part_073_2
import Theorems.hex_b0.hex_40.Thm_RH1E6S03_part_073_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_073 : RS5.BandZeros ((19245198111 : ℝ) / 65536) ((19284113230 : ℝ) / 65536) 1016 := by
  have g0 := part_073_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_073_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_073_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_073_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19245198111 : ℝ) / 65536) ((19284113230 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_073 <;> assumption
