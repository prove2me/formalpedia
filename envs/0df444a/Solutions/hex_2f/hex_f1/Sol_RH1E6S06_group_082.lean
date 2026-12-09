-- Prove2me | solution 1 for RH1E6S06.group_082
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T22:46:29.033336+00:00
-- url     : https://prove2.me/submissions/543b6b27-849d-4320-9a62-809abb7c6a17

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_03.hex_7d.Thm_RH1E6S06_part_082_0
import Theorems.hex_ce.hex_ba.Thm_RH1E6S06_part_082_1
import Theorems.hex_e9.hex_03.Thm_RH1E6S06_part_082_2
import Theorems.hex_bf.hex_41.Thm_RH1E6S06_part_082_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_082 : RS5.BandZeros ((29300027719 : ℝ) / 65536) ((29337467061 : ℝ) / 65536) 1016 := by
  have g0 := part_082_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_082_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_082_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_082_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((29300027719 : ℝ) / 65536) ((29337467061 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_082 <;> assumption
