-- Prove2me | solution 1 for RH1E6S03.group_039
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:49:58.638063+00:00
-- url     : https://prove2.me/submissions/3769726c-7075-4b85-9810-75609e10a8fe

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ec.hex_c8.Thm_RH1E6S03_part_039_0
import Theorems.hex_2e.hex_e5.Thm_RH1E6S03_part_039_1
import Theorems.hex_bc.hex_ad.Thm_RH1E6S03_part_039_2
import Theorems.hex_2b.hex_72.Thm_RH1E6S03_part_039_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_039 : RS5.BandZeros ((17917936900 : ℝ) / 65536) ((17957102416 : ℝ) / 65536) 1016 := by
  have g0 := part_039_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_039_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_039_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_039_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17917936900 : ℝ) / 65536) ((17957102416 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_039 <;> assumption
