-- Prove2me | solution 1 for LangtonsAnt.mv_add
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:00.624992+00:00
-- url     : https://prove2.me/submissions/c7a0369c-f3f2-4b77-968d-014be0602a79

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies

open LangtonsAnt in
theorem solution (f : Bool) (a n : Nat) (d : Drift) (z : Cell) :
    mv f (a + n) d z = mv f n d (mv f a d z) := by
  cases f
  · rfl
  · show z + Cell.nsmul (a + n) d.vec = z + Cell.nsmul a d.vec + Cell.nsmul n d.vec
    apply Cell.ext <;> simp [Cell.nsmul] <;> rw [Int.add_mul] <;> omega
