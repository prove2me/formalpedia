-- Prove2me | solution 1 for RH1E6S17.group_036
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:48:05.970978+00:00
-- url     : https://prove2.me/submissions/e03e1a81-e984-4a3c-b5fb-ace0841e3e0f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_9b.hex_ee.Thm_RH1E6S17_part_036_0
import Theorems.hex_c2.hex_6b.Thm_RH1E6S17_part_036_1
import Theorems.hex_4f.hex_aa.Thm_RH1E6S17_part_036_2
import Theorems.hex_51.hex_59.Thm_RH1E6S17_part_036_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_036 : RS5.BandZeros ((63520972210 : ℝ) / 65536) ((63555982799 : ℝ) / 65536) 1016 := by
  have g0 := part_036_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_036_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_036_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_036_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63520972210 : ℝ) / 65536) ((63555982799 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_036 <;> assumption
