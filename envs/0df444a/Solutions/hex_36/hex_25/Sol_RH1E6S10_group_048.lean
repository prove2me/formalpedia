-- Prove2me | solution 1 for RH1E6S10.group_048
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T01:16:59.865338+00:00
-- url     : https://prove2.me/submissions/4a1e1761-6396-414e-bc10-4ee47ca6f2ad

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_fa.hex_20.Thm_RH1E6S10_part_048_0
import Theorems.hex_ad.hex_db.Thm_RH1E6S10_part_048_1
import Theorems.hex_fb.hex_15.Thm_RH1E6S10_part_048_2
import Theorems.hex_d6.hex_8e.Thm_RH1E6S10_part_048_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_048 : RS5.BandZeros ((41069548906 : ℝ) / 65536) ((41105903307 : ℝ) / 65536) 1016 := by
  have g0 := part_048_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_048_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_048_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_048_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41069548906 : ℝ) / 65536) ((41105903307 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_048 <;> assumption
