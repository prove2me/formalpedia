-- Prove2me | solution 1 for LangtonsAnt.upd_upd
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:08.097008+00:00
-- url     : https://prove2.me/submissions/8a565320-61c0-4590-a518-a25173da2dbf

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox

open LangtonsAnt in
theorem solution (ν : Nat → Nat) (j x y : Nat) : upd (upd ν j x) j y = upd ν j y := by
  funext i
  show (if i = j then y else (if i = j then x else ν i)) = (if i = j then y else ν i)
  by_cases e : i = j
  · rw [if_pos e, if_pos e]
  · rw [if_neg e, if_neg e, if_neg e]
