-- Prove2me | solution 1 for RH1E6S10.group_002
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T17:15:10.760985+00:00
-- url     : https://prove2.me/submissions/cdd9ee66-3212-4f52-9fa2-7afd3e730b57

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_eb.hex_2c.Thm_RH1E6S10_part_002_0
import Theorems.hex_4c.hex_bd.Thm_RH1E6S10_part_002_1
import Theorems.hex_64.hex_5a.Thm_RH1E6S10_part_002_2
import Theorems.hex_10.hex_f0.Thm_RH1E6S10_part_002_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_002 : RS5.BandZeros ((39394594003 : ℝ) / 65536) ((39431053397 : ℝ) / 65536) 1016 := by
  have g0 := part_002_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_002_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_002_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_002_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39394594003 : ℝ) / 65536) ((39431053397 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_002 <;> assumption
