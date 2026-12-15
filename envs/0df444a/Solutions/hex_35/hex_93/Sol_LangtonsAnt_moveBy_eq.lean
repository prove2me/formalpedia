-- Prove2me | solution 1 for LangtonsAnt.moveBy_eq
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:06.156134+00:00
-- url     : https://prove2.me/submissions/b1b59ea7-4898-44a6-8c2f-3861f55e9c32

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany

open LangtonsAnt in
theorem solution (ν : Nat → Nat) : ∀ (cs : List Spec) (z : Cell), moveBy ν cs z = shiftBy ν (movedOf cs z) z
| [], _ => rfl
  | a :: cs, z => by
    show (if a.d.lev z < a.s then moveBy ν cs z else moveBy ν cs z + Cell.nsmul (ν a.id) a.d.vec)
      = shiftBy ν (if a.d.lev z < a.s then movedOf cs z else (a.id, a.d) :: movedOf cs z) z
    by_cases h : a.d.lev z < a.s
    · rw [if_pos h, if_pos h]
      exact solution ν cs z
    · rw [if_neg h, if_neg h]
      show moveBy ν cs z + Cell.nsmul (ν a.id) a.d.vec = shiftBy ν (movedOf cs z) z + Cell.nsmul (ν a.id) a.d.vec
      rw [solution ν cs z]
