-- Prove2me | solution 1 for RH1E6S14.group_039
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T05:04:51.275816+00:00
-- url     : https://prove2.me/submissions/e5262bae-1059-44be-b823-dba8658c72b1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1e.hex_0b.Thm_RH1E6S14_part_039_0
import Theorems.hex_2c.hex_09.Thm_RH1E6S14_part_039_1
import Theorems.hex_ed.hex_f6.Thm_RH1E6S14_part_039_2
import Theorems.hex_27.hex_72.Thm_RH1E6S14_part_039_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_039 : RS5.BandZeros ((53815344153 : ℝ) / 65536) ((53850843006 : ℝ) / 65536) 1016 := by
  have g0 := part_039_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_039_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_039_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_039_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53815344153 : ℝ) / 65536) ((53850843006 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_039 <;> assumption
