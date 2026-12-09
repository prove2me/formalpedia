-- Prove2me | solution 1 for RH1E6S10.group_077
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:35:30.318359+00:00
-- url     : https://prove2.me/submissions/b657ac49-3dd9-4922-9cb9-304c7c75a2af

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_14.hex_92.Thm_RH1E6S10_part_077_0
import Theorems.hex_0f.hex_c4.Thm_RH1E6S10_part_077_1
import Theorems.hex_79.hex_66.Thm_RH1E6S10_part_077_2
import Theorems.hex_12.hex_a7.Thm_RH1E6S10_part_077_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_077 : RS5.BandZeros ((42122462871 : ℝ) / 65536) ((42158719688 : ℝ) / 65536) 1016 := by
  have g0 := part_077_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_077_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_077_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_077_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42122462871 : ℝ) / 65536) ((42158719688 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_077 <;> assumption
