-- Prove2me | solution 1 for LangtonsAnt.shiftBy_tot
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:29.089691+00:00
-- url     : https://prove2.me/submissions/59de300f-0ac8-416c-ae2d-d59a739ac1b8

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam

open LangtonsAnt in
theorem solution (ν : Nat → Nat) : ∀ (l : List (Nat × SDrift)) (z : Cell), shiftBy ν l z = z + tot ν l
| [], z => (kd_add_zero z).symm
  | x :: l, z => by
    show shiftBy ν l z + Cell.nsmul (ν x.1) x.2.vec = z + (tot ν l + Cell.nsmul (ν x.1) x.2.vec)
    rw [solution ν l z]
    apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
