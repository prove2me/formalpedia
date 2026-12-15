-- Prove2me | solution 1 for LangtonsAnt.Big.wcol_set
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:56.642382+00:00
-- url     : https://prove2.me/submissions/c6aa28a1-e86f-4aad-a5fe-0cffeaba22e2

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
import Theorems.hex_ac.hex_e7.Thm_LangtonsAnt_Big_widx_inj

open LangtonsAnt in
theorem solution (o : Cell) (g : ByteArray) (p : Cell) (i : Nat) (hi : Big.widx o p = some i) (h : i < g.size)
    (v : UInt8) (z : Cell) : Big.wcol o (g.set i v h) z = if z = p then (v != 0) else Big.wcol o g z := by
  unfold Big.wcol
  cases hz : Big.widx o z with
  | none =>
    have hne : z ≠ p := fun e => by rw [e, hi] at hz; cases hz
    rw [if_neg hne]
  | some j =>
    dsimp only
    by_cases hj : j < g.size
    · have hj' : j < (g.set i v h).size := by rw [ba_size_set]; exact hj
      rw [dif_pos hj', dif_pos hj, ba_get_set]
      by_cases e : i = j
      · rw [if_pos e, if_pos ((Big.widx_inj hz hi).mp e)]
      · rw [if_neg e, if_neg (fun e' => e ((Big.widx_inj hz hi).mpr e'))]
    · have hj' : ¬ j < (g.set i v h).size := by rw [ba_size_set]; exact hj
      have hne : z ≠ p := fun e => by
        rw [e, hi] at hz
        have := Option.some.inj hz
        omega
      rw [dif_neg hj', dif_neg hj, if_neg hne]
