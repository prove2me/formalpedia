-- Prove2me | solution 1 for RH1E6S04.group_077
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T11:55:38.745931+00:00
-- url     : https://prove2.me/submissions/e2689e0a-f2dd-4c77-bf43-bdca949454f2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a1.hex_37.Thm_RH1E6S04_part_077_0
import Theorems.hex_e5.hex_96.Thm_RH1E6S04_part_077_1
import Theorems.hex_9b.hex_3a.Thm_RH1E6S04_part_077_2
import Theorems.hex_da.hex_81.Thm_RH1E6S04_part_077_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_077 : RS5.BandZeros ((22631035314 : ℝ) / 65536) ((22669344943 : ℝ) / 65536) 1016 := by
  have g0 := part_077_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_077_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_077_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_077_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22631035314 : ℝ) / 65536) ((22669344943 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_077 <;> assumption
