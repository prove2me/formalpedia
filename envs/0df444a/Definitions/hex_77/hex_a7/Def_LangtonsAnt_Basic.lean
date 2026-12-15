-- Prove2me | Definitions.hex_77.hex_a7.Def_LangtonsAnt_Basic
-- name    : LangtonsAnt_Basic
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:14.021634+00:00
-- url     : https://prove2.me/theorems/77a701dc-0232-5022-a188-520cc0178c07
-- title:
--   Langton's ant — Basic definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Basic.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Extensionality instances, cell subtraction, and basic run composition identities.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Basic`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Basic.lean

import Definitions.hex_33.hex_bc.Def_LangtonsAnt_Statement

/-
Langton's ant on the square lattice: first facts.

The definitions are in `Statement.lean`: the cells, the headings, the states, `step`, `run` and the
blank grid. Conventions: `y` points north, `true` means black, and the heading stored in a state is
the one with which the ant arrived at its current cell.
-/

namespace LangtonsAnt

attribute [ext] Cell State

deriving instance Repr for Cell
deriving instance Repr for Dir

instance : Sub Cell := ⟨fun a b => ⟨a.x - b.x, a.y - b.y⟩⟩

@[simp] theorem Cell.add_x (a b : Cell) : (a + b).x = a.x + b.x := rfl
@[simp] theorem Cell.add_y (a b : Cell) : (a + b).y = a.y + b.y := rfl
@[simp] theorem Cell.sub_x (a b : Cell) : (a - b).x = a.x - b.x := rfl
@[simp] theorem Cell.sub_y (a b : Cell) : (a - b).y = a.y - b.y := rfl

/-! ### Basic facts about runs -/

theorem run_succ (n : Nat) (s : State) : run (n + 1) s = run n (step s) := rfl

end LangtonsAnt


