-- Prove2me | solution 1 for RH1E6S16.group_009
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:41:22.024689+00:00
-- url     : https://prove2.me/submissions/4e559374-cb69-4ecb-8356-f8dd751dbfaf

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_30.hex_5c.Thm_RH1E6S16_part_009_0
import Theorems.hex_b1.hex_f8.Thm_RH1E6S16_part_009_1
import Theorems.hex_14.hex_22.Thm_RH1E6S16_part_009_2
import Theorems.hex_c3.hex_27.Thm_RH1E6S16_part_009_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_009 : RS5.BandZeros ((59299460897 : ℝ) / 65536) ((59334689236 : ℝ) / 65536) 1016 := by
  have g0 := part_009_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_009_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_009_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_009_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59299460897 : ℝ) / 65536) ((59334689236 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_009 <;> assumption
