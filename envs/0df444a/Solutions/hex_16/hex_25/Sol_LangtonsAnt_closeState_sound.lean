-- Prove2me | solution 1 for LangtonsAnt.closeState_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:54.758293+00:00
-- url     : https://prove2.me/submissions/7925f236-23b7-4da6-902f-fdfd4c22f05e

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
import Theorems.hex_f1.hex_dd.Thm_LangtonsAnt_abs_cstep
import Theorems.hex_a5.hex_50.Thm_LangtonsAnt_closeStateW_sound
import Theorems.hex_3d.hex_84.Thm_LangtonsAnt_pos_cons
import Theorems.hex_50.hex_cf.Thm_LangtonsAnt_snap_run

/-
Closing single states, and trees for boxes.

* `closeState f g` (and `closeStateW near g`, in which the walk over the near cells is an argument)
  walks along the run of a state from a time `t` on. It finds the highway of
  the state. Every cell on which the ant stands for the first time before `EXTRA` periods after
  the certificate gives a state with one more cell, which `f` has to close; the state of its run
  at the contact is that of the walk with the cell made black (`snap_run`), so the run is not
  begun again. The cells of the next period give boxes with one parameter, the number of periods
  of the final highway, which `g` has to close; a cell on which the ant has stood since the
  certificate gives none, since its family is that of the earlier visit.
  `closeState_sound`: if `f` closes states to the depth `r` and `g` closes boxes to the depth `r`,
  `closeState f g` closes states to the depth `r + 1`.
* `singleFrom` is the function for the depth 0: it finds the highway.
* `scratch f` runs a state from the start to the first time at which the ant stands on the first
  cell of its list, and gives it to `f`.
* `closeT` reads a tree for a box, as `coverT` of `CoverBox.lean` does; what it asks of a box
  without parameters and of a box that is the family of a line are arguments. `closeT_sound`: if
  these two establish a property of the members, the tree establishes it for the box.
-/

namespace LangtonsAnt

/-! ### The depth 0 -/

/-! ### The walk: the cells of the run, one by one -/

theorem walkNear_sound {r : Nat} {f : List Cell → CSt → Std.HashSet Cell → Bool} (hf : StateSound r f)
    {ζ : List Cell} :
    ∀ (n : Nat) (c : CSt) (seen : Std.HashSet Cell) (t : Nat), walkNear f ζ n c seen = true →
      c.abs = run t (ofCells ζ) →
      (∀ x, seen.contains x = true → ∃ s, s < t ∧ (run s (ofCells ζ)).pos = x) →
      ∀ t', t ≤ t' → t' < t + n →
        (∀ s, s < t' → (run s (ofCells ζ)).pos ≠ (run t' (ofCells ζ)).pos) →
        Closed r ((run t' (ofCells ζ)).pos :: ζ) (t' + 1)
  | 0, _, _, _, _, _, _, _, h1, h2, _ => by omega
  | n + 1, c, seen, t, h, hc, hseen, t', h1, h2, hfirst => by
    unfold walkNear at h
    rw [Bool.and_eq_true] at h
    have hpos : c.pos = (run t (ofCells ζ)).pos := by rw [← hc]; rfl
    by_cases e : t' = t
    · -- the present cell
      rw [e] at hfirst ⊢
      rw [Bool.or_eq_true] at h
      rcases h.1 with hs | hs
      · exfalso
        obtain ⟨s, hs', es⟩ := hseen _ hs
        exact hfirst s hs' (by rw [es, hpos])
      · rw [hpos] at hs
        refine hf _ _ seen t hs (snap_run hfirst hc) (fun x hx => ?_)
        obtain ⟨s, hs', es⟩ := hseen x hx
        exact ⟨s, hs', by rw [pos_cons hfirst s (by omega)]; exact es⟩
    · refine walkNear_sound hf n (cstep c) (seen.insert c.pos) (t + 1) h.2 ?_ ?_ t' (by omega) (by omega) hfirst
      · rw [abs_cstep, hc, run_succ']
      · intro x hx
        rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hx
        rcases hx with hx | hx
        · exact ⟨t, by omega, by rw [← eq_of_beq hx, hpos]⟩
        · obtain ⟨s, hs', es⟩ := hseen x hx
          exact ⟨s, by omega, es⟩

/-! ### Closing a state -/

theorem walkNear_near {r : Nat} {f : List Cell → CSt → Std.HashSet Cell → Bool} (hf : StateSound r f)
    (ζ : List Cell) : NearSound r ζ (walkNear f ζ) :=
  fun n c seen t h hc hseen t' h1 h2 hfirst => walkNear_sound hf n c seen t h hc hseen t' h1 h2 hfirst

/-! ### A state, from its start -/

/-! ### Trees -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {r : Nat} {f : List Cell → CSt → Std.HashSet Cell → Bool} {g : Box → Bool}
    (hf : StateSound r f) (hg : BoxSound r g) : StateSound (r + 1) (closeState f g) :=
  closeStateW_sound (walkNear_near hf) hg
