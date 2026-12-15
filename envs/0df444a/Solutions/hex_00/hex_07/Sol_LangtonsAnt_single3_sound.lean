-- Prove2me | solution 1 for LangtonsAnt.single3_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:48.194142+00:00
-- url     : https://prove2.me/submissions/64159130-c9d9-45a9-b889-bfbc89efea63

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_20.hex_39.Thm_LangtonsAnt_good_of_cert
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_8e.hex_13.Thm_LangtonsAnt_singleF_sound
import Theorems.hex_02.hex_ff.Thm_LangtonsAnt_wsingle_sound

open LangtonsAnt in
theorem solution {fuel : Nat} {cells : List Cell} (h : single3 fuel cells = true) : Good cells := by
  unfold single3 at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact good_of_cert (t := 0) (initC_abs cells) (wsingle_sound h)
  · exact singleF_sound h
