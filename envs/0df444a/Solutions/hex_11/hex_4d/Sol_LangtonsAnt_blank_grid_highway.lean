-- Prove2me | solution 1 for LangtonsAnt.blank_grid_highway
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:16.06321+00:00
-- url     : https://prove2.me/submissions/105dc11b-912a-4733-a76d-55e9cea056be

import Definitions.hex_4a.hex_6e.Def_LangtonsAnt_BlankGrid
import Theorems.hex_7a.hex_5a.Thm_LangtonsAnt_brun_sound
import Theorems.hex_8d.hex_7e.Thm_LangtonsAnt_cellOf_injective
import Theorems.hex_7a.hex_6a.Thm_LangtonsAnt_highway_from_blank_grid
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

/-
The highway from the blank grid.

Main result: from the blank grid, `pos (n + 104) = pos n + (-2, -2)` for every
`n ≥ 9976`, and `9976` is the smallest time with this property.

The proof has three parts.

1. A finite computation (`check`), evaluated by Lean's kernel:
   * replay the ant for `9976` steps, then `104` more;
   * run the ant at time `9976 + j` and the ant at time `10080 + j` in lockstep for
     `j < 528` and compare their positions;
   * at time `10504`, run one more period and check the hypotheses of the Highway Lemma.
2. The simulation theorems of `Bitmask.lean`, which turn the computation into
   statements about the real ant.
3. The Highway Lemma, which extends the last period to all later times.
-/

namespace LangtonsAnt

theorem abs_binit : binit.abs = blank := by
  apply State.ext
  · funext z
    simp [BState.abs, binit, blank]
  · show cellOf 8256 = ⟨0, 0⟩
    decide
  · rfl

theorem checkMin_eq_true : checkMin = true := by decide +kernel

/-- **Theorem.** The periodicity fails one step earlier: `9976` is the onset of the highway. -/
theorem highway_onset_minimal :
    (run (9975 + 104) blank).pos ≠ (run 9975 blank).pos + ⟨-2, -2⟩ := by
  have h := checkMin_eq_true
  unfold checkMin at h
  split at h
  · cases h
  rename_i a ha
  split at h
  · cases h
  rename_i b hb
  obtain ⟨hint, hne⟩ : Interior a.key ∧ b.key + 514 ≠ a.key := of_decide_eq_true h
  obtain ⟨ha_run, ha_clean⟩ := brun_sound 9975 binit a ha clean_zero
  rw [abs_binit] at ha_run
  obtain ⟨hb_run, _⟩ := brun_sound 104 a b hb ha_clean
  rw [run_add, ha_run, hb_run]
  show cellOf b.key ≠ cellOf a.key + ⟨-2, -2⟩
  rw [← cellOf_sub_514 a.key hint]
  intro e
  have := cellOf_injective e
  simp only [Interior] at hint
  omega

/-! ### Data points, for comparison with simulations -/

/-! ### The seed: the black cells of the half-plane at time `10504` -/

end LangtonsAnt

open LangtonsAnt in
theorem solution :
    (∀ n, 9976 ≤ n → (run (n + 104) blank).pos = (run n blank).pos + ⟨-2, -2⟩) ∧
    (run (9975 + 104) blank).pos ≠ (run 9975 blank).pos + ⟨-2, -2⟩ :=
  ⟨highway_from_blank_grid, highway_onset_minimal⟩
