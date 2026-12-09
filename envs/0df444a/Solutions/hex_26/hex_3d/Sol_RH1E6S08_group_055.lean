-- Prove2me | solution 1 for RH1E6S08.group_055
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T06:49:00.450081+00:00
-- url     : https://prove2.me/submissions/b7ec33b2-a67f-455c-9450-7322298ad1b6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_38.hex_dd.Thm_RH1E6S08_part_055_0
import Theorems.hex_4f.hex_f3.Thm_RH1E6S08_part_055_1
import Theorems.hex_9b.hex_c6.Thm_RH1E6S08_part_055_2
import Theorems.hex_1b.hex_1e.Thm_RH1E6S08_part_055_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_055 : RS5.BandZeros ((34801628189 : ℝ) / 65536) ((34838506069 : ℝ) / 65536) 1016 := by
  have g0 := part_055_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_055_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_055_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_055_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34801628189 : ℝ) / 65536) ((34838506069 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_055 <;> assumption
