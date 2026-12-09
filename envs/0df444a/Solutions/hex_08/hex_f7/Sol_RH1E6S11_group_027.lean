-- Prove2me | solution 1 for RH1E6S11.group_027
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:31:00.845165+00:00
-- url     : https://prove2.me/submissions/12b726a2-f08d-48a7-ada9-2fcc45d15031

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a4.hex_d3.Thm_RH1E6S11_part_027_0
import Theorems.hex_c5.hex_a5.Thm_RH1E6S11_part_027_1
import Theorems.hex_88.hex_d0.Thm_RH1E6S11_part_027_2
import Theorems.hex_33.hex_b7.Thm_RH1E6S11_part_027_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_027 : RS5.BandZeros ((43575692079 : ℝ) / 65536) ((43611851552 : ℝ) / 65536) 1016 := by
  have g0 := part_027_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_027_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_027_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_027_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43575692079 : ℝ) / 65536) ((43611851552 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_027 <;> assumption
