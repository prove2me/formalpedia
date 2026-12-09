-- Prove2me | solution 1 for RH1E6S04.group_071
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T11:13:06.262548+00:00
-- url     : https://prove2.me/submissions/b98b099c-204b-41e0-acf9-aa77d58be62f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_9d.hex_b8.Thm_RH1E6S04_part_071_0
import Theorems.hex_b9.hex_d6.Thm_RH1E6S04_part_071_1
import Theorems.hex_ca.hex_ef.Thm_RH1E6S04_part_071_2
import Theorems.hex_4a.hex_eb.Thm_RH1E6S04_part_071_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_071 : RS5.BandZeros ((22400920120 : ℝ) / 65536) ((22439284498 : ℝ) / 65536) 1016 := by
  have g0 := part_071_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_071_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_071_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_071_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22400920120 : ℝ) / 65536) ((22439284498 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_071 <;> assumption
