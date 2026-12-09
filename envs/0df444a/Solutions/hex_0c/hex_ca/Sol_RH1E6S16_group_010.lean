-- Prove2me | solution 1 for RH1E6S16.group_010
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:44:27.209573+00:00
-- url     : https://prove2.me/submissions/261c76e4-e20b-435b-b30c-b5e7e7992034

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_80.hex_0e.Thm_RH1E6S16_part_010_0
import Theorems.hex_9a.hex_83.Thm_RH1E6S16_part_010_1
import Theorems.hex_d2.hex_18.Thm_RH1E6S16_part_010_2
import Theorems.hex_46.hex_3c.Thm_RH1E6S16_part_010_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_010 : RS5.BandZeros ((59334689236 : ℝ) / 65536) ((59369909830 : ℝ) / 65536) 1016 := by
  have g0 := part_010_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_010_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_010_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_010_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59334689236 : ℝ) / 65536) ((59369909830 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_010 <;> assumption
