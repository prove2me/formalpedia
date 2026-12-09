-- Prove2me | solution 1 for RH1E6S16.group_008
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:35:33.424821+00:00
-- url     : https://prove2.me/submissions/64774218-a663-41da-a9f2-355f7ba70975

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e8.hex_97.Thm_RH1E6S16_part_008_0
import Theorems.hex_61.hex_0b.Thm_RH1E6S16_part_008_1
import Theorems.hex_1b.hex_86.Thm_RH1E6S16_part_008_2
import Theorems.hex_82.hex_f0.Thm_RH1E6S16_part_008_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_008 : RS5.BandZeros ((59264242340 : ℝ) / 65536) ((59299460897 : ℝ) / 65536) 1016 := by
  have g0 := part_008_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_008_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_008_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_008_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59264242340 : ℝ) / 65536) ((59299460897 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_008 <;> assumption
