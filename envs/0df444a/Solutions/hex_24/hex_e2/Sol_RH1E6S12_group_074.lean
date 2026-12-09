-- Prove2me | solution 1 for RH1E6S12.group_074
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:04:31.12781+00:00
-- url     : https://prove2.me/submissions/4a955c98-f9c9-4404-9fdb-3e539ceabbd9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4c.hex_83.Thm_RH1E6S12_part_074_0
import Theorems.hex_f3.hex_9a.Thm_RH1E6S12_part_074_1
import Theorems.hex_df.hex_eb.Thm_RH1E6S12_part_074_2
import Theorems.hex_2e.hex_d6.Thm_RH1E6S12_part_074_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_074 : RS5.BandZeros ((48532778373 : ℝ) / 65536) ((48568599150 : ℝ) / 65536) 1016 := by
  have g0 := part_074_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_074_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_074_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_074_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48532778373 : ℝ) / 65536) ((48568599150 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_074 <;> assumption
