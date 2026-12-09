-- Prove2me | solution 1 for RH1E6S10.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T17:30:04.599433+00:00
-- url     : https://prove2.me/submissions/a06a15f8-cbd4-4b18-9d7a-9a26670648d8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c9.hex_32.Thm_RH1E6S10_part_004_0
import Theorems.hex_d6.hex_6d.Thm_RH1E6S10_part_004_1
import Theorems.hex_04.hex_f0.Thm_RH1E6S10_part_004_2
import Theorems.hex_af.hex_50.Thm_RH1E6S10_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_004 : RS5.BandZeros ((39467545749 : ℝ) / 65536) ((39503999265 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39467545749 : ℝ) / 65536) ((39503999265 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_004 <;> assumption
