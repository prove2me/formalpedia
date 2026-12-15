-- Prove2me | Definitions.hex_6f.hex_38.Def_LangtonsAnt_Reduce
-- name    : LangtonsAnt_Reduce
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:56.05888+00:00
-- url     : https://prove2.me/theorems/6f385050-b626-512c-8004-d735662a7ff6
-- title:
--   Langton's ant — Reduce definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Reduce.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Reduction of two-black-cell configurations to first-contact pairs along the blank-grid trajectory.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Reduce`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Reduce.lean

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

/-
The reduction of the two-cell theorem to pairs "first cell, second cell"
(`proofs/langtons_ant/two_black_cells.md`, Section 6.1).

Put the ant at the origin, heading north, on a grid with the two black cells `a` and `b`. If the
ant of the blank grid visits neither, the run has the positions of the blank grid. Otherwise let
`a` be the one that it visits first, at the time `ta`. Up to `ta` the run is the run of the blank
grid, and from then on it is the run of the grid with the single black cell `a`, until the ant
stands on `b`. So it is enough to know, for every cell `a` that the ant of the blank grid visits,
at a first time `ta`:

* the grid with the single black cell `a` reaches the highway;
* for every cell `b ≠ a` on which the ant of that grid stands at a time `≥ ta`, the grid with the
  black cells `a` and `b` reaches the highway.

This is `two_cells_reduction`. "First contact" is `Agree.run` of `HighwayLemma.lean`: two states
that agree on a region have the same runs as long as the ant stays in the region.
-/

namespace LangtonsAnt

/-- The grid with the black cells of the list, the ant at the origin heading north, reaches a
highway. -/
def Good (cells : List Cell) : Prop := ∃ w, ReachesHighway w (ofCells cells)

/-- The cell of the ant of the blank grid at the time `t`. -/
def bpos (t : Nat) : Cell := (run t (ofCells [])).pos

/-- Two lists of black cells that have the same members in a region give states that agree
there. -/
theorem agree_ofCells {l l' : List Cell} {R : Cell → Prop} (h : ∀ z, R z → (z ∈ l ↔ z ∈ l')) :
    Agree R (ofCells l) (ofCells l') :=
  ⟨rfl, rfl, fun z hz => by
    show decide (z ∈ l) = decide (z ∈ l')
    exact decide_eq_decide.mpr (h z hz)⟩

/-- A state whose ant is always where the ant of `σ` is reaches the same highway. -/
theorem ReachesHighway.of_pos_eq {w : Drift} {σ σ' : State}
    (h : ∀ t, (run t σ').pos = (run t σ).pos) (hw : ReachesHighway w σ) : ReachesHighway w σ' := by
  obtain ⟨K, hK⟩ := hw
  exact ⟨K, fun j => by rw [h, h, hK j]⟩

/-! ### Periodic motion -/

end LangtonsAnt


