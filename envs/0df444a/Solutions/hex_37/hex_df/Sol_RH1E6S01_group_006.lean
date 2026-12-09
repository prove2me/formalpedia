-- Prove2me | solution 1 for RH1E6S01.group_006
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:41:55.38023+00:00
-- url     : https://prove2.me/submissions/b815de5b-821b-4a0d-8e05-7b565c3b9399

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e1.hex_22.Thm_RH1E6S01_part_006_0
import Theorems.hex_78.hex_b1.Thm_RH1E6S01_part_006_1
import Theorems.hex_2e.hex_72.Thm_RH1E6S01_part_006_2
import Theorems.hex_42.hex_80.Thm_RH1E6S01_part_006_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_006 : RS5.BandZeros ((10079096768 : ℝ) / 65536) ((10120487937 : ℝ) / 65536) 1016 := by
  have g0 := part_006_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_006_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_006_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_006_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10079096768 : ℝ) / 65536) ((10120487937 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_006 <;> assumption
