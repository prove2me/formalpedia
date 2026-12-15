-- Prove2me | solution 1 for LangtonsAnt.stretchN_pos
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:54.331863+00:00
-- url     : https://prove2.me/submissions/958d2c61-46c5-4978-a43e-c8d3b061e948

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_87.hex_00.Thm_LangtonsAnt_stretchN_pos_high
import Theorems.hex_10.hex_75.Thm_LangtonsAnt_stretchN_pos_low

open LangtonsAnt in
theorem solution (L : Leveling) (s : Int) (n : Nat) (σ : State) :
    (stretchN L s n σ).pos = if L.lev σ.pos < s then σ.pos else σ.pos + Cell.nsmul n L.u := by
  by_cases h : L.lev σ.pos < s
  · rw [if_pos h, stretchN_pos_low L s n σ h]
  · rw [if_neg h, stretchN_pos_high L s n σ (by omega)]
