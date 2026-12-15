-- Prove2me | solution 1 for LangtonsAnt.crossing_backward_pos
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:18.451554+00:00
-- url     : https://prove2.me/submissions/f9764f88-e26f-4248-a193-60cdb3005639

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_7f.hex_35.Thm_LangtonsAnt_CrossBackward_lift
import Theorems.hex_cb.hex_42.Thm_LangtonsAnt_crossing_backward_one
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_2a.hex_36.Thm_LangtonsAnt_run_stretchN_high
import Theorems.hex_53.hex_ef.Thm_LangtonsAnt_run_stretch_low
import Theorems.hex_84.hex_86.Thm_LangtonsAnt_step_stretch
import Theorems.hex_87.hex_00.Thm_LangtonsAnt_stretchN_pos_high

/-
Stretching (`proofs/langtons_ant/two_black_cells.md`, Section 3).

A *leveling* is a vector `u` together with a level function on the cells that the translation
by `u` raises by 4; for a highway with drift `u = (2 e₁, 2 e₂)` the level is `e₁ x + e₂ y`.
`stretch L s σ` moves everything on the levels `≥ s` (the cells and, if it is there, the ant)
by `u` and fills the gap with a copy of the four levels below the seam `s`.
`stretchN L s n` does this `n` times.

Formalized here:

* `step_stretch`, `run_stretchN_low`, `run_stretchN_high` : the step of the ant commutes with
  stretching as long as the ant neither crosses the seam nor stands on the four levels below
  it (Lemma 3.2);
* `stretchN_seam` : the seam can be moved through levels on which the coloring is periodic
  (Lemma 3.3);
* `crossing_forward`, `crossing_backward` : a block of 104 steps that moves the ant by `±u` and
  carries the coloring with it absorbs the inserted periods (Lemma 3.4);
* `stretchN_pos_low`, …, `stretchN_col_gap` : what `stretchN` does to a state, in closed form
  (Definition 3.1);
* `crossing_forward_pos`, `crossing_backward_pos` : where the ant stands during the inserted
  periods (the last sentences of Lemma 3.4);
* `insertion`, `insertion_highway_low`, `insertion_highway_high` : the Insertion Theorem
  (Theorem 3.6, parts 1 and 3), for a guard given as a derivation (`Guarded`);
* `insertion_visited`, `insertion_complete_low`, `insertion_complete_high` : the Insertion Theorem
  with the cells on which the ant of the stretched run stands (all three parts of Theorem 3.6),
  for a guard that carries this set of cells (`GuardedV`);
* `insertion2` : the induction for two stretches, with hypotheses on the state that carries the
  inner stretch (`Guarded2`);
* `insertion_perp`, `insertion_perp_highway` : two perpendicular stretches (Theorem 3.8), with
  hypotheses on the base run only (`GuardedPerp`);
* `insertion_par`, `insertion_par_highway` : two stretches along the same leveling
  (Theorem 3.8), with hypotheses on the base run only (`GuardedPar`);
* `insertion_visited_from` : the cells of the ant from a later time on, for a guard cut in two;
* `stretchN_black_iff`, `stretch2_black_iff` (with `fill_white_perp`, `fill_white_par`,
  `moveCell_perp`, `moveCell_par`) : if the fill periods are white, the stretched states are the
  states in which the black cells above the seams are moved, the members of a family (Section 4).

Nothing here depends on the rule of the ant beyond the definition of `step`, and nothing
depends on the number 104, which is written `P` below.
-/

namespace LangtonsAnt

/-! ### Levelings -/

/-! ### Runs -/

/-! ### Stretching by one period -/

theorem stretch_pos_low {L : Leveling} {s : Int} {σ : State} (h : L.lev σ.pos < s) :
    (stretch L s σ).pos = σ.pos := by
  show (if L.lev σ.pos < s then σ.pos else σ.pos + L.u) = σ.pos
  rw [if_pos h]

/-- Commutation along a run on the high side: the ant stays at or above the seam. -/
theorem run_stretch_high (L : Leveling) (s : Int) :
    ∀ (k : Nat) (σ : State), (∀ i, i ≤ k → s ≤ L.lev (run i σ).pos) →
      run k (stretch L s σ) = stretch L s (run k σ)
  | 0, _, _ => rfl
  | k + 1, σ, h => by
    have h0 : s ≤ L.lev σ.pos := h 0 (by omega)
    have h1 : s ≤ L.lev (step σ).pos := by
      have := h 1 (by omega)
      rw [run_one] at this
      exact this
    rw [run_succ, step_stretch L s σ (Or.inr ⟨h0, h1⟩), run_succ]
    exact run_stretch_high L s k (step σ) (fun i hi => h (i + 1) (by omega))

/-! ### Stretching by `n` periods -/

theorem stretchN_succ (L : Leveling) (s : Int) (n : Nat) (σ : State) :
    stretchN L s (n + 1) σ = stretchN L s n (stretch L s σ) := rfl

/-! ### What `stretchN` does, in closed form (Definition 3.1) -/

/-! ### Crossing -/

/-! ### The Insertion Theorem -/

/-! ### Two stretches (Theorem 3.8)

The state is stretched by `n₂` periods along `L₂` (the inner stretch) and then by `n₁` periods
along `L₁` (the outer stretch). `Guarded2` is a guard for both, as a derivation; its rules speak
about the base state `τ` and about `stretchN L₂ b n₂ τ`, the state with the inner stretch applied.
The lemmas after the theorem show how these hypotheses follow from hypotheses on the base run,
for perpendicular stretches and for two stretches along the same leveling. -/

/-! ### The coloring of a stretched state, cell by cell -/

/-! ### Two perpendicular stretches -/

/-! ### Two stretches along the same leveling

The outer stretch is the lower one: its seam `a` stays at or below the seam `b` of the inner
stretch, so that the levels at and below `a` are not changed by the inner stretch. -/

/-! ### Theorem 3.8 with hypotheses on the base run only -/

/-! ### Certificates -/

/-! ### The Insertion Theorem with the visited cells (Theorem 3.6, all three parts) -/

/-! ### Two stretches: the highway (Theorem 3.8 (2)) -/

/-! ### The cells of the ant from a later time on -/

/-! ### The members of a family are the stretched states -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {L : Leveling} {P : Nat} (hP : 0 < P) :
    ∀ (n : Nat) (σ : State) (s s' : Int), CrossBackward L P σ s s' →
      ∀ j i, j < n → i ≤ P →
        (run (P * j + i) (stretchN L s n σ)).pos = (run i σ).pos + Cell.nsmul (n - j) L.u
| 0, _, _, _, _, j, _, hj, _ => by omega
  | n + 1, σ, s, s', h, j, i, hj, hi => by
    have h0lo : s + 4 ≤ L.lev σ.pos := h.lo 0 hP
    have hend : s ≤ L.lev (run P σ).pos := by rw [h.pos, L.lev_sub]; omega
    have hall : ∀ i, i ≤ P → s ≤ L.lev (run i σ).pos := by
      intro i hi
      by_cases e : i = P
      · rw [e]; exact hend
      · have := h.lo i (by omega); omega
    cases j with
    | zero =>
      have e0 : P * 0 + i = i := by simp
      rw [e0, run_stretchN_high L s i (n + 1) σ (fun k hk => hall k (by omega))]
      exact stretchN_pos_high L s (n + 1) (run i σ) (hall i hi)
    | succ j =>
      have e1 : P * (j + 1) + i = P + (P * j + i) := by rw [Nat.mul_succ]; omega
      have e2 : stretch L s (run P σ) = stretch L s' σ := by
        rw [← run_stretch_high L s P σ hall]
        exact crossing_backward_one hP h
      have e3 : n + 1 - (j + 1) = n - j := by omega
      -- the block of `stretch L s' σ` has the positions of the block of `σ`
      have h0hi : L.lev σ.pos + 5 ≤ s' := h.hi 0 hP
      have hend' : L.lev (run P σ).pos < s' := by rw [h.pos, L.lev_sub]; omega
      have hlow : ∀ i, i ≤ P → L.lev (run i σ).pos < s' := by
        intro i hi
        by_cases e : i = P
        · rw [e]; exact hend'
        · have := h.hi i (by omega); omega
      have hpos : (run i (stretch L s' σ)).pos = (run i σ).pos := by
        rw [run_stretch_low L s' i σ (fun k hk => by have := h.hi k (by omega); omega) (hlow i hi),
            stretch_pos_low (hlow i hi)]
      rw [e1, run_add, run_stretchN_high L s P (n + 1) σ hall, stretchN_succ, e2,
          solution hP n (stretch L s' σ) s s' (h.lift hP) j i (by omega) hi, hpos, e3]
