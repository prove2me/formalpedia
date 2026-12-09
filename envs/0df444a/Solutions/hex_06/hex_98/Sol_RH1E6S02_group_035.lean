-- Prove2me | solution 1 for RH1E6S02.group_035
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:29:51.717897+00:00
-- url     : https://prove2.me/submissions/f5f9ae99-a8a9-4588-8f28-fc7c8163faf8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ed.hex_9e.Thm_RH1E6S02_part_035_0
import Theorems.hex_0d.hex_10.Thm_RH1E6S02_part_035_1
import Theorems.hex_63.hex_9b.Thm_RH1E6S02_part_035_2
import Theorems.hex_19.hex_48.Thm_RH1E6S02_part_035_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_035 : RS5.BandZeros ((14512470755 : ℝ) / 65536) ((14552407958 : ℝ) / 65536) 1016 := by
  have g0 := part_035_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_035_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_035_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_035_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((14512470755 : ℝ) / 65536) ((14552407958 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_035 <;> assumption
