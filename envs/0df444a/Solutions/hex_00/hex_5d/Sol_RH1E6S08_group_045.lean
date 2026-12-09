-- Prove2me | solution 1 for RH1E6S08.group_045
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T06:19:17.583428+00:00
-- url     : https://prove2.me/submissions/7fe67713-668f-4329-8dfe-e1a383597efe

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_05.hex_51.Thm_RH1E6S08_part_045_0
import Theorems.hex_60.hex_0b.Thm_RH1E6S08_part_045_1
import Theorems.hex_56.hex_ff.Thm_RH1E6S08_part_045_2
import Theorems.hex_b7.hex_b9.Thm_RH1E6S08_part_045_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_045 : RS5.BandZeros ((34432693451 : ℝ) / 65536) ((34469590138 : ℝ) / 65536) 1016 := by
  have g0 := part_045_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_045_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_045_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_045_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34432693451 : ℝ) / 65536) ((34469590138 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_045 <;> assumption
