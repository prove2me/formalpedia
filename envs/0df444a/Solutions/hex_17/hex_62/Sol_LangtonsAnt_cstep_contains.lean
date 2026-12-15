-- Prove2me | solution 1 for LangtonsAnt.cstep_contains
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:56.152987+00:00
-- url     : https://prove2.me/submissions/9a6642df-c8b6-4e07-a776-ea23d6ffd613

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_f1.hex_dd.Thm_LangtonsAnt_abs_cstep

open LangtonsAnt in
theorem solution (c : CSt) (z : Cell) :
    (cstep c).black.contains z = if z = c.pos then !c.black.contains z else c.black.contains z := by
  have e : (cstep c).abs.col z = (step c.abs).col z := by rw [abs_cstep]
  exact e
