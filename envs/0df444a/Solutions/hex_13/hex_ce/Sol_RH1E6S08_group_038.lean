-- Prove2me | solution 1 for RH1E6S08.group_038
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T06:02:40.839885+00:00
-- url     : https://prove2.me/submissions/5550b9c8-3ab9-4877-8434-8a7241955cb1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a6.hex_87.Thm_RH1E6S08_part_038_0
import Theorems.hex_62.hex_4d.Thm_RH1E6S08_part_038_1
import Theorems.hex_16.hex_d6.Thm_RH1E6S08_part_038_2
import Theorems.hex_c4.hex_b0.Thm_RH1E6S08_part_038_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_038 : RS5.BandZeros ((34174217880 : ℝ) / 65536) ((34211151349 : ℝ) / 65536) 1016 := by
  have g0 := part_038_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_038_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_038_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_038_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34174217880 : ℝ) / 65536) ((34211151349 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_038 <;> assumption
