-- Prove2me | solution 1 for LangtonsAnt.nearCore_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:56.687013+00:00
-- url     : https://prove2.me/submissions/c084bcef-d668-4b63-99a0-8e2d0f231ac8

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
import Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
import Theorems.hex_5b.hex_0c.Thm_LangtonsAnt_coverList_sound
import Theorems.hex_97.hex_c0.Thm_LangtonsAnt_crun_snd
import Theorems.hex_2e.hex_8a.Thm_LangtonsAnt_findHighway_period
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList
import Theorems.hex_34.hex_fc.Thm_LangtonsAnt_period_iter
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_1d.hex_6b.Thm_LangtonsAnt_single_sound
import Theorems.hex_39.hex_06.Thm_LangtonsAnt_usedUp_some

/-
The cells that the ant of a one-cell grid visits (`proofs/langtons_ant/two_black_cells.md`, Sections 4.1, 5
and 6.2), computed and proved in Lean.

* A *near* first cell `z1` is a single state. `nearData` runs it, finds its highway, and lists
  the cells of the ant from the time `t1` to `EXTRA` periods after the certificate, and the cells
  of the next period; a cell that the ant visits later is one of the latter, moved by a number of
  periods of the final highway. `nearCore` settles the two-cell states that arise: single states
  and families with one parameter (`nearCore_sound`).
* A *far* first cell is a member of a one-cell family: the base cell `z`, moved by `n` periods of
  the first highway. `farList` reads a guard of the family, tests it as `check1` does, and lists
  the cells of the ant of **every** member from the time `tmin + 104 n m₀` on, in the form of
  formula (4.1): cells that stay (`lo`), cells that move with the first cell (`hi`), cells of
  crossing blocks, which occur with `0, …, n` periods added (`cs`), and the cells of a period of
  the final highway (`qs`). `farList_sound` is formula (4.1). `farCore` settles the families of
  two-cell states that arise (`farCore_sound`).
-/

namespace LangtonsAnt

/-! ### Near first cells -/

theorem nearFam_at (z1 q : Cell) (w : Drift) (m : Nat) :
    (nearFam z1 q w).at m 0 = [z1, q + Cell.nsmul m w.vec] := rfl

/-- A second cell on the final highway of a near first cell. -/
theorem near_highway_cell {fams : List (Fam × Bool)} {toks rest : List Int}
    (hc : coverList fams toks = some rest) {z1 q : Cell} {w : Drift}
    (hfam : (nearFam z1 q w, false) ∈ fams) (m : Nat) : Good [z1, q + Cell.nsmul m w.vec] := by
  have hcov : Covered (nearFam z1 q w) false := coverList_sound fams toks rest hc _ hfam
  have h : Good ((nearFam z1 q w).at m 0) := hcov m
  rw [nearFam_at] at h
  exact h

/-! ### The rules of a block, with times and cells -/

/-! ### The part of a guard before the time `tmin` -/

/-! ### The part after `tmin`: the cells of the ant -/

/-! ### The lists of a far family -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {z1 : Cell} {t1 : Nat} {toks : List Int} (h : nearCore z1 t1 toks = true) :
    Good [z1] ∧ ∀ t, t1 ≤ t → ∀ z2, (run t (ofCells [z1])).pos = z2 → z2 ≠ z1 → Good [z1, z2] := by
  unfold nearCore at h
  cases hd : nearData z1 t1 with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some r =>
    obtain ⟨xs, fams⟩ := r
    rw [hd] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hx, hc⟩ := h
    have hc := usedUp_some hc
    unfold nearData at hd
    cases hf : findHighway FUEL 0 (initC [z1]) none with
    | none => rw [hf] at hd; exact absurd hd (by simp)
    | some r =>
      obtain ⟨F, w⟩ := r
      rw [hf] at hd
      dsimp only at hd
      by_cases hT : t1 ≤ P * (F + EXTRA)
      · rw [if_pos hT] at hd
        have e := Option.some.inj hd
        have exs := congrArg Prod.fst e
        have efs := congrArg Prod.snd e
        dsimp only at exs efs
        have hper := findHighway_period hf
        refine ⟨⟨w, P * F, hper⟩, ?_⟩
        intro t ht z2 hz2 hne
        by_cases hlt : t < P * (F + EXTRA)
        · -- the second cell is one of the single states
          have hm : z2 ∈ (crun (P * (F + EXTRA) - t1) (crunFast t1 (initC [z1]))).2 := by
            rw [crun_snd, abs_crunFast, initC_abs]
            have := mem_posList (P * (F + EXTRA) - t1) (run t1 (ofCells [z1])) (t - t1) (by omega)
            rw [← run_add] at this
            have e2 : t1 + (t - t1) = t := by omega
            rw [e2, hz2] at this
            exact this
          have hm2 : z2 ∈ xs := by
            rw [← exs]
            exact List.mem_filter.mpr ⟨mem_dedup hm, by simp [hne]⟩
          exact single_sound (List.all_eq_true.mp hx z2 hm2)
        · -- the second cell lies on the final highway
          have hd' : t - P * (F + EXTRA) = P * ((t - P * (F + EXTRA)) / P) + (t - P * (F + EXTRA)) % P :=
            (Nat.div_add_mod _ _).symm
          have hi : (t - P * (F + EXTRA)) % P < P := Nat.mod_lt _ P_pos
          have key := period_iter hper ((t - P * (F + EXTRA)) / P) (P * EXTRA + (t - P * (F + EXTRA)) % P)
          have e1 : P * F + (P * EXTRA + (t - P * (F + EXTRA)) % P) + P * ((t - P * (F + EXTRA)) / P) = t := by
            have : P * (F + EXTRA) = P * F + P * EXTRA := Nat.mul_add _ _ _
            omega
          have e2 : P * F + (P * EXTRA + (t - P * (F + EXTRA)) % P)
              = P * (F + EXTRA) + (t - P * (F + EXTRA)) % P := by
            have : P * (F + EXTRA) = P * F + P * EXTRA := Nat.mul_add _ _ _
            omega
          rw [e1, e2, hz2] at key
          have hq : (run (P * (F + EXTRA) + (t - P * (F + EXTRA)) % P) (ofCells [z1])).pos
              ∈ (crun P (crunFast (P * (F + EXTRA)) (initC [z1]))).2 := by
            rw [crun_snd, abs_crunFast, initC_abs]
            have := mem_posList P (run (P * (F + EXTRA)) (ofCells [z1])) _ hi
            rw [← run_add] at this
            exact this
          have hfam : (nearFam z1 (run (P * (F + EXTRA) + (t - P * (F + EXTRA)) % P) (ofCells [z1])).pos w, false)
              ∈ fams := by
            rw [← efs]
            exact List.mem_map.mpr ⟨_, mem_dedup hq, rfl⟩
          rw [key]
          exact near_highway_cell hc hfam _
      · rw [if_neg hT] at hd
        exact absurd hd (by simp)
