-- Prove2me | solution 1 for LangtonsAnt.single3B_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:49.550831+00:00
-- url     : https://prove2.me/submissions/a6c2693e-a56e-4fc8-be1e-43a2b5c7fa6c

import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
import Theorems.hex_61.hex_d6.Thm_LangtonsAnt_Big_wfind_sound
import Theorems.hex_5c.hex_bd.Thm_LangtonsAnt_Big_winOf_col
import Theorems.hex_f1.hex_39.Thm_LangtonsAnt_bndOf_ok
import Theorems.hex_20.hex_39.Thm_LangtonsAnt_good_of_cert
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_8e.hex_13.Thm_LangtonsAnt_singleF_sound
import Theorems.hex_02.hex_ff.Thm_LangtonsAnt_wsingle_sound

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

/-! ### Running in the window -/

/-! ### A level above which no cell is black -/

/-! ### The certificate, in the window -/

/-! ### The search -/

/-! ### The window of a walk -/

/-! ### The window of a state of the checker -/

theorem wsingle_sound {c : CSt} (h : wsingle c = true) :
    ∃ (w : Drift) (D : Nat) (R : Cell → Prop), HighwayCert P w.vec R (run (P * D) c.abs) := by
  unfold wsingle at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  have hs : (winOf (cornerOf c) c).size ≠ 0 := by
    intro h0
    rw [h0] at h
    exact absurd h.1 (by decide)
  have e : wabs (cornerOf c) (winOf (cornerOf c) c) c.pos c.dir = c.abs := by
    apply State.ext
    · funext z
      exact winOf_col hs z
    · rfl
    · rfl
  rw [← e]
  exact wfind_sound _ FUELS _ _ _ _ none 0 h.2 (by rw [e]; exact bndOf_ok c)

end Big

end LangtonsAnt

open LangtonsAnt in
theorem solution {fuel : Nat} {cells : List Cell} (h : single3B fuel cells = true) : Good cells := by
  unfold single3B at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact good_of_cert (t := 0) (initC_abs cells) (wsingle_sound h)
  · exact good_of_cert (t := 0) (initC_abs cells) (Big.wsingle_sound h)
  · exact singleF_sound h
