-- Prove2me | solution 1 for LangtonsAnt.wsingle_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:23.296303+00:00
-- url     : https://prove2.me/submissions/c336e2d0-0314-48fa-952f-cf3e76cb0919

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Theorems.hex_f1.hex_39.Thm_LangtonsAnt_bndOf_ok
import Theorems.hex_7f.hex_89.Thm_LangtonsAnt_wfind_sound
import Theorems.hex_36.hex_40.Thm_LangtonsAnt_winOf_col

open LangtonsAnt in
theorem solution {c : CSt} (h : wsingle c = true) :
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
