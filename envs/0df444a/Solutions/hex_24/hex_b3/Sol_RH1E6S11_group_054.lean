-- Prove2me | solution 1 for RH1E6S11.group_054
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T05:44:35.363451+00:00
-- url     : https://prove2.me/submissions/ae2b8c6f-5ed0-4d0b-aa0c-f1c76757a9c6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c8.hex_8c.Thm_RH1E6S11_part_054_0
import Theorems.hex_d0.hex_c6.Thm_RH1E6S11_part_054_1
import Theorems.hex_bc.hex_fc.Thm_RH1E6S11_part_054_2
import Theorems.hex_86.hex_6b.Thm_RH1E6S11_part_054_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_054 : RS5.BandZeros ((44551096239 : ℝ) / 65536) ((44587195570 : ℝ) / 65536) 1016 := by
  have g0 := part_054_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_054_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_054_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_054_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44551096239 : ℝ) / 65536) ((44587195570 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_054 <;> assumption
