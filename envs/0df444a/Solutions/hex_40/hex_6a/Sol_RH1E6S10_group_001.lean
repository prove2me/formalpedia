-- Prove2me | solution 1 for RH1E6S10.group_001
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T17:07:39.173754+00:00
-- url     : https://prove2.me/submissions/7c4b68cf-7f2c-4527-8f03-72f3483344b8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c7.hex_04.Thm_RH1E6S10_part_001_0
import Theorems.hex_1a.hex_f0.Thm_RH1E6S10_part_001_1
import Theorems.hex_26.hex_26.Thm_RH1E6S10_part_001_2
import Theorems.hex_0a.hex_6e.Thm_RH1E6S10_part_001_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_001 : RS5.BandZeros ((39358122691 : ℝ) / 65536) ((39394594003 : ℝ) / 65536) 1016 := by
  have g0 := part_001_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_001_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_001_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_001_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39358122691 : ℝ) / 65536) ((39394594003 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_001 <;> assumption
