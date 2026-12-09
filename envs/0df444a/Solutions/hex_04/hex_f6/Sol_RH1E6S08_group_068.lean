-- Prove2me | solution 1 for RH1E6S08.group_068
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:25:10.323106+00:00
-- url     : https://prove2.me/submissions/b1173e7f-dfa4-4560-9799-7d784d6e06a1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_03.hex_99.Thm_RH1E6S08_part_068_0
import Theorems.hex_1e.hex_a4.Thm_RH1E6S08_part_068_1
import Theorems.hex_e8.hex_fb.Thm_RH1E6S08_part_068_2
import Theorems.hex_09.hex_4d.Thm_RH1E6S08_part_068_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_068 : RS5.BandZeros ((35280734601 : ℝ) / 65536) ((35317574993 : ℝ) / 65536) 1016 := by
  have g0 := part_068_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_068_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_068_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_068_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35280734601 : ℝ) / 65536) ((35317574993 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_068 <;> assumption
