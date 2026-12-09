-- Prove2me | solution 1 for RH1E6S02.group_070
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:44:59.407326+00:00
-- url     : https://prove2.me/submissions/db52291f-e889-436f-89bf-7d19d44c0cc9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_95.hex_e6.Thm_RH1E6S02_part_070_0
import Theorems.hex_e8.hex_ec.Thm_RH1E6S02_part_070_1
import Theorems.hex_46.hex_2b.Thm_RH1E6S02_part_070_2
import Theorems.hex_7c.hex_b2.Thm_RH1E6S02_part_070_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_070 : RS5.BandZeros ((15904787466 : ℝ) / 65536) ((15944417552 : ℝ) / 65536) 1016 := by
  have g0 := part_070_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_070_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_070_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_070_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15904787466 : ℝ) / 65536) ((15944417552 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_070 <;> assumption
