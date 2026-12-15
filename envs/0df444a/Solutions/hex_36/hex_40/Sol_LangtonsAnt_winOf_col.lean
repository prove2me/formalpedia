-- Prove2me | solution 1 for LangtonsAnt.winOf_col
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:27.031287+00:00
-- url     : https://prove2.me/submissions/fd92322b-27cd-4a1b-b5ac-aeef3c33176a

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_b8.hex_d3.Thm_LangtonsAnt_wfill_spec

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

theorem blankWin_get (i : Nat) (h : i < blankWin.size) : blankWin[i] = 0 := by
  rw [ByteArray.getElem_eq_getElem_data]
  exact Array.getElem_replicate (n := 512 * 512) (v := (0 : UInt8)) (i := i) _

/-! ### The window -/

/-! ### Running in the window -/

/-! ### A level above which no cell is black -/

/-! ### The certificate, in the window -/

/-! ### The search -/

/-! ### The window of a walk -/

/-! ### The window of a state of the checker -/

theorem wcol_blank (o z : Cell) : wcol o blankWin z = false := by
  unfold wcol
  cases widx o z with
  | none => rfl
  | some i =>
    dsimp only
    by_cases h : i < blankWin.size
    · rw [dif_pos h, blankWin_get]
      rfl
    · rw [dif_neg h]

end LangtonsAnt

open LangtonsAnt in
theorem solution {o : Cell} {c : CSt} (hs : (winOf o c).size ≠ 0) (z : Cell) :
    wcol o (winOf o c) z = c.black.contains z := by
  unfold winOf at hs ⊢
  rw [Std.HashSet.fold_eq_foldl_toList] at hs ⊢
  rw [wfill_spec o _ _ hs z, wcol_blank, Bool.false_or]
  cases hc : c.black.contains z with
  | true => exact decide_eq_true (mem_toList_of_contains c.black z hc)
  | false =>
    apply decide_eq_false
    intro hm
    have := Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp hm)
    rw [hc] at this
    cases this
