-- Prove2me | solution 1 for RH1E6S14.group_084
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:28:41.423799+00:00
-- url     : https://prove2.me/submissions/6f2866b5-97c6-4d2b-89dc-68f2d69eb8c6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_dd.hex_92.Thm_RH1E6S14_part_084_0
import Theorems.hex_71.hex_59.Thm_RH1E6S14_part_084_1
import Theorems.hex_ae.hex_c6.Thm_RH1E6S14_part_084_2
import Theorems.hex_60.hex_5d.Thm_RH1E6S14_part_084_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_084 : RS5.BandZeros ((55411420933 : ℝ) / 65536) ((55446838254 : ℝ) / 65536) 1016 := by
  have g0 := part_084_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_084_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_084_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_084_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55411420933 : ℝ) / 65536) ((55446838254 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_084 <;> assumption
