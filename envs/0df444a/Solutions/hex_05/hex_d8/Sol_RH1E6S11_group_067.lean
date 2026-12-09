-- Prove2me | solution 1 for RH1E6S11.group_067
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T06:24:14.354648+00:00
-- url     : https://prove2.me/submissions/b366cfd5-1d1c-4f47-96c7-dbee4aa72d36

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_13.hex_8d.Thm_RH1E6S11_part_067_0
import Theorems.hex_2b.hex_8c.Thm_RH1E6S11_part_067_1
import Theorems.hex_c3.hex_2e.Thm_RH1E6S11_part_067_2
import Theorems.hex_fd.hex_b1.Thm_RH1E6S11_part_067_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_067 : RS5.BandZeros ((45020085153 : ℝ) / 65536) ((45056134172 : ℝ) / 65536) 1016 := by
  have g0 := part_067_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_067_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_067_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_067_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45020085153 : ℝ) / 65536) ((45056134172 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_067 <;> assumption
