-- Prove2me | solution 1 for LangtonsAnt.wstep_white
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:54.67494+00:00
-- url     : https://prove2.me/submissions/e9e1c165-fc34-4c11-b0fa-ecb8b4b576b9

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_d5.hex_13.Thm_LangtonsAnt_wcol_set

/-
A window of the grid as an array of bytes: a faster search for the highway of a single state.

The checker computes with a hash set of black cells (`CSt`), and a step of the ant costs a look-up
and an insertion or a deletion in that set. For the states with three near cells, of which there
are several thousand million, this file has a second representation: the cells `(x, y)` with
`o.x ≤ x < o.x + 512` and `o.y ≤ y < o.y + 512` are the bytes of an array, and all other cells
are white. A step reads and writes one byte.

* `wrun2` runs the ant in the window, and gives up when it would leave the window; `wrun2_sound`:
  what it returns is the state of the run.
* `wcert` tests the hypotheses of the Highway Lemma for a block on the smallest half-strip that
  contains the cells of the block, as `certChk` does. It cannot go through a list of the black
  cells; it goes through the cells of the half-strip up to a level above which no cell is black.
  Such a level is known for each of the four drifts (`Bound`, `Bnd`): a block raises it by at
  most 104.
* `wfind` is the search of `findSparse` in the window; `wfind_sound`: if it returns `true`, the
  state has a certificate of the Highway Lemma after some number of blocks.
* `fastNear` is the walk of `walkNear` for the last level: it keeps the window of the walk next
  to its hash set, and for a cell on which the ant stands for the first time it first tries
  `wfind` in a copy of the window with that cell made black, and `singleFrom` if that gives up.
  `fastNear_sound`: it closes what `walkNear singleFrom` closes.
* `single3` is the search for a state from its start: in a window first.

Nothing here is trusted beyond the kernel: the functions are proved correct for whatever they
return, and where the window is too small they return `false` and the caller takes the old way.
-/

namespace LangtonsAnt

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

end LangtonsAnt

open LangtonsAnt in
theorem solution (o : Cell) (g : ByteArray) (p : Cell) (d : Dir) (i : Nat) (hi : widx o p = some i)
    (h : i < g.size) (hb : ¬ (g[i] != 0) = true) :
    wabs o (g.set i 1 h) (p + d.right.vec) d.right = step (wabs o g p d) := by
  have hc : (wabs o g p d).col (wabs o g p d).pos = false := by
    show wcol o g p = false
    rw [wcol_at o g p i hi h]
    exact Bool.eq_false_iff.mpr hb
  have ht : turn (wabs o g p d) = d.right := by
    unfold turn
    rw [hc]
    rfl
  apply State.ext
  · funext z
    show wcol o (g.set i 1 h) z = if z = p then !wcol o g z else wcol o g z
    rw [wcol_set o g p i hi h]
    by_cases e : z = p
    · rw [if_pos e, if_pos e, e, wcol_at o g p i hi h, Bool.eq_false_iff.mpr hb]
      rfl
    · rw [if_neg e, if_neg e]
  · show p + d.right.vec = p + (turn (wabs o g p d)).vec
    rw [ht]
  · show d.right = turn (wabs o g p d)
    rw [ht]
