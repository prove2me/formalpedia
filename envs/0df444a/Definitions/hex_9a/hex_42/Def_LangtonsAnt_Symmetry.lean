-- Prove2me | Definitions.hex_9a.hex_42.Def_LangtonsAnt_Symmetry
-- name    : LangtonsAnt_Symmetry
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:13:51.589672+00:00
-- url     : https://prove2.me/theorems/9a420ad3-34c4-5970-b338-528d6c0deec9
-- title:
--   Langton's ant — Symmetry definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Symmetry.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Quarter-turn rotational and translational symmetries of Langton's ant, reducing arbitrary starting positions and headings to the origin facing north.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Symmetry`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Symmetry.lean

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells

/-
From the ant at the origin, heading north, to any starting cell and any heading
(`proofs/langtons_ant/two_black_cells.md`, Section 2), and the final statements of Theorems 1.1 and 1.2.

The rule of the ant commutes with translations (`run_shift` of `HighwayLemma.lean`) and with the
rotation by a quarter turn (`run_rotS` below). A state with exactly two black cells is therefore
a translate of a rotated copy of a state `ofCells [a, b]`, for which `two_black_cells_origin`
applies.
-/

namespace LangtonsAnt

/-! ### The quarter turn -/

/-- The rotation by a quarter turn that takes north to east. -/
def rotC (z : Cell) : Cell := ⟨z.y, -z.x⟩

/-- The inverse rotation. -/
def rotA (z : Cell) : Cell := ⟨-z.y, z.x⟩

theorem rotA_rotC (z : Cell) : rotA (rotC z) = z := by
  apply Cell.ext <;> simp [rotA, rotC]

theorem rotC_rotA (z : Cell) : rotC (rotA z) = z := by
  apply Cell.ext <;> simp [rotA, rotC]

/-- The rotated state. -/
def rotS (σ : State) : State where
  col := fun z => σ.col (rotA z)
  pos := rotC σ.pos
  dir := σ.dir.right

/-! ### Reaching the highway, for any state

`OnHighway σ` (`Statement.lean`): from some time on the ant moves with the period 104 and a drift
`(±2, ±2)`. -/

/-! ### Exactly two black cells -/

/-- The grid has exactly two black cells. -/
def TwoBlack (σ : State) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ z, σ.col z = true ↔ (z = a ∨ z = b)

/-! ### Exactly one black cell -/

/-- The grid has exactly one black cell. -/
def OneBlack (σ : State) : Prop := ∃ a, ∀ z, σ.col z = true ↔ z = a

end LangtonsAnt


