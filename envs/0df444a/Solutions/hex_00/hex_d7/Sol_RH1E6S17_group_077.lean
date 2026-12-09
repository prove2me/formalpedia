-- Prove2me | solution 1 for RH1E6S17.group_077
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:08:32.020736+00:00
-- url     : https://prove2.me/submissions/2762d3c5-c34c-4f8e-8283-cccd73343ca7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3c.hex_aa.Thm_RH1E6S17_part_077_0
import Theorems.hex_01.hex_66.Thm_RH1E6S17_part_077_1
import Theorems.hex_ae.hex_e1.Thm_RH1E6S17_part_077_2
import Theorems.hex_09.hex_0f.Thm_RH1E6S17_part_077_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_077 : RS5.BandZeros ((64955447038 : ℝ) / 65536) ((64990400925 : ℝ) / 65536) 1016 := by
  have g0 := part_077_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_077_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_077_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_077_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64955447038 : ℝ) / 65536) ((64990400925 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_077 <;> assumption
