-- Prove2me | solution 1 for RH1E6S08.group_000
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:08:54.386478+00:00
-- url     : https://prove2.me/submissions/8c81a93c-45d4-4c19-a7b0-41c85be4c172

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7d.hex_a8.Thm_RH1E6S08_part_000_0
import Theorems.hex_fd.hex_d6.Thm_RH1E6S08_part_000_1
import Theorems.hex_fc.hex_50.Thm_RH1E6S08_part_000_2
import Theorems.hex_cc.hex_40.Thm_RH1E6S08_part_000_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_000 : RS5.BandZeros ((32768000000 : ℝ) / 65536) ((32805104978 : ℝ) / 65536) 1016 := by
  have g0 := part_000_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_000_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_000_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_000_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((32768000000 : ℝ) / 65536) ((32805104978 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_000 <;> assumption
