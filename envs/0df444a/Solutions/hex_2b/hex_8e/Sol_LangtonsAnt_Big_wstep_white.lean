-- Prove2me | solution 1 for LangtonsAnt.Big.wstep_white
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:57.333824+00:00
-- url     : https://prove2.me/submissions/52dc5c82-1539-4f25-a8cc-d5d91e05c79c

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
import Theorems.hex_21.hex_f6.Thm_LangtonsAnt_Big_wcol_set

/-
The window of `Fast.lean`, with 1024 by 1024 cells.

Behind the far first cells the trees have single states whose cells lie as far as 770 cells from
the origin, and such a state does not fit into the window of 512 by 512 cells. The search then
takes the way of the hash set. In one box of states with two cells that was looked at (the box
number 272 of the residue 25), 2.7 million single states of the trees have late highways, after
220,000 steps on the average, and a fifth of a sample of them does not fit into the window; each
of these takes 0.05 seconds with the hash set, and the check of the box more than ten hours.

This file is the part of `Fast.lean` that depends on the size of the window, written once more
with 1024 in the place of 512, in the namespace `Big`: the definitions and the proofs are the
same, word for word. What does not depend on the size (the levels above which no cell is black,
the scan of a half-strip, the drift of a block) is taken from `Fast.lean`. A copy of a window of
this size takes four times as long, so that it is tried after the small one (`single3B`).
-/

namespace LangtonsAnt

namespace Big

/-! ### Arrays of bytes -/

/-! ### The window -/

/-- The color of the cell of a place. -/
theorem wcol_at (o : Cell) (g : ByteArray) (p : Cell) (i : Nat) (hi : widx o p = some i) (h : i < g.size) :
    wcol o g p = (g[i] != 0) := by
  unfold wcol
  rw [hi]
  dsimp only
  rw [dif_pos h]

/-! ### Running in the window -/

/-! ### A level above which no cell is black -/

/-! ### The certificate, in the window -/

/-! ### The search -/

/-! ### The window of a walk -/

/-! ### The window of a state of the checker -/

end Big

end LangtonsAnt

open LangtonsAnt in
theorem solution (o : Cell) (g : ByteArray) (p : Cell) (d : Dir) (i : Nat) (hi : Big.widx o p = some i)
    (h : i < g.size) (hb : ¬ (g[i] != 0) = true) :
    Big.wabs o (g.set i 1 h) (p + d.right.vec) d.right = step (Big.wabs o g p d) := by
  have hc : (Big.wabs o g p d).col (Big.wabs o g p d).pos = false := by
    show Big.wcol o g p = false
    rw [Big.wcol_at o g p i hi h]
    exact Bool.eq_false_iff.mpr hb
  have ht : turn (Big.wabs o g p d) = d.right := by
    unfold turn
    rw [hc]
    rfl
  apply State.ext
  · funext z
    show Big.wcol o (g.set i 1 h) z = if z = p then !Big.wcol o g z else Big.wcol o g z
    rw [Big.wcol_set o g p i hi h]
    by_cases e : z = p
    · rw [if_pos e, if_pos e, e, Big.wcol_at o g p i hi h, Bool.eq_false_iff.mpr hb]
      rfl
    · rw [if_neg e, if_neg e]
  · show p + d.right.vec = p + (turn (Big.wabs o g p d)).vec
    rw [ht]
  · show d.right = turn (Big.wabs o g p d)
    rw [ht]
