-- Prove2me | solution 1 for LangtonsAnt.scratch_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:33.247375+00:00
-- url     : https://prove2.me/submissions/a429c663-b259-4cac-a897-5687ca95c028

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
import Theorems.hex_f1.hex_dd.Thm_LangtonsAnt_abs_cstep
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs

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

/-! ### Closing a state -/

/-! ### A state, from its start -/

theorem findStart_sound {r : Nat} {f : List Cell → CSt → Std.HashSet Cell → Bool} (hf : StateSound r f)
    {ζ : List Cell} {z : Cell} :
    ∀ (n : Nat) (c : CSt) (seen : Std.HashSet Cell) (s : Nat), findStart f ζ z n c seen = true →
      c.abs = run s (ofCells ζ) →
      (∀ x, seen.contains x = true → ∃ s', s' < s ∧ (run s' (ofCells ζ)).pos = x) →
      (∀ s', s' < s → (run s' (ofCells ζ)).pos ≠ z) →
      ∀ t, (run t (ofCells ζ)).pos = z → (∀ s', s' < t → (run s' (ofCells ζ)).pos ≠ z) →
        Closed r ζ (t + 1)
  | 0, _, _, _, h, _, _, _, _, _, _ => by simp [findStart] at h
  | n + 1, c, seen, s, h, hc, hseen, hnot, t, ht, hfirst => by
    unfold findStart at h
    have hpos : c.pos = (run s (ofCells ζ)).pos := by rw [← hc]; rfl
    by_cases hz : c.pos = z
    · rw [if_pos hz] at h
      have e : t = s := by
        apply Nat.le_antisymm
        · apply Nat.le_of_not_lt
          intro hlt
          exact hfirst s hlt (by rw [← hpos]; exact hz)
        · apply Nat.le_of_not_lt
          intro hlt
          exact hnot t hlt ht
      rw [e]
      exact hf ζ c seen s h hc hseen
    · rw [if_neg hz] at h
      refine findStart_sound hf n (cstep c) (seen.insert c.pos) (s + 1) h (by rw [abs_cstep, hc, run_succ'])
        (fun x hx => ?_) (fun s' hs' => ?_) t ht hfirst
      · rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hx
        rcases hx with hx | hx
        · exact ⟨s, by omega, by rw [← eq_of_beq hx, hpos]⟩
        · obtain ⟨s', hs', es⟩ := hseen x hx
          exact ⟨s', by omega, es⟩
      · by_cases e : s' = s
        · rw [e, ← hpos]; exact hz
        · exact hnot s' (by omega)

/-! ### Trees -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {r : Nat} {f : List Cell → CSt → Std.HashSet Cell → Bool} (hf : StateSound r f)
    {fuel : Nat} {ζ : List Cell} (h : scratch f fuel ζ = true) :
    ∀ t, FirstAt ζ t → Closed r ζ (t + 1) := by
  intro t hfirst
  cases ζ with
  | nil => exact absurd hfirst (fun h' => h')
  | cons z ζ' =>
    obtain ⟨hp, hn⟩ := hfirst
    refine findStart_sound hf fuel (initC (z :: ζ')) (Std.HashSet.ofList []) 0 h (by rw [initC_abs]; rfl)
      (fun x hx => ?_) (fun s' hs' => absurd hs' (Nat.not_lt_zero s')) t hp hn
    rw [Std.HashSet.contains_ofList] at hx
    simp at hx
