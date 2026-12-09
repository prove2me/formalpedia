-- Prove2me | solution 1 for RH1E6S10.group_027
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T22:42:54.695599+00:00
-- url     : https://prove2.me/submissions/5dac1e4e-f536-411f-894b-748061da41db

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_66.hex_18.Thm_RH1E6S10_part_027_0
import Theorems.hex_48.hex_0e.Thm_RH1E6S10_part_027_1
import Theorems.hex_01.hex_2b.Thm_RH1E6S10_part_027_2
import Theorems.hex_ab.hex_49.Thm_RH1E6S10_part_027_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_027 : RS5.BandZeros ((40305661792 : ℝ) / 65536) ((40342057643 : ℝ) / 65536) 1016 := by
  have g0 := part_027_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_027_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_027_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_027_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40305661792 : ℝ) / 65536) ((40342057643 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_027 <;> assumption
