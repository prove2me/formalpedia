-- Prove2me | Definitions.hex_d8.hex_01.Def_LangtonsAnt_ChainClosure
-- name    : LangtonsAnt_ChainClosure
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:14:31.852829+00:00
-- url     : https://prove2.me/theorems/d801e29e-b670-5251-8937-6701756f0a4e
-- title:
--   Langton's ant — ChainClosure definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/ChainClosure.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Inductive level-by-level closure of contact chains (`Closed`) via single-state and box verifiers.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_ChainClosure`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ChainClosure.lean

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox

/-
Closed states: what a covering of the contact chains has to establish, level by level
(`proofs/langtons_ant/three_black_cells_covering.md`, Section 3).

`Closed r ζ T` says of a list `ζ` of cells, met last first, and of a time `T` after its contacts:
the grid with the black cells of `ζ` reaches the highway; and if `r > 0`, the same holds, with
`r - 1`, for the list with one more cell `z`, for every cell `z` on which the ant of `ζ` stands
for the first time at a time `t ≥ T`. So `Closed m [] 0` says that every contact chain of at most
`m` cells reaches the highway (`good_of_closed`), which is what `onHighway_of_chains` needs.

The functions that establish `Closed` walk along the run of a state. `snap_run` is what they use:
up to the first contact with a new cell `z` the run is that of the state without `z`, and at the
contact the two states differ in the color of `z` only.
-/

namespace LangtonsAnt

/-! ### Closed states -/

/-- The state of `ζ` reaches the highway, and so does every state that arises from it by `r` or
fewer further contacts, the first of them at the time `T` or later. -/
def Closed : Nat → List Cell → Nat → Prop
  | 0, ζ, _ => Good ζ
  | r + 1, ζ, T => Good ζ ∧ ∀ z t, T ≤ t → z ∉ ζ → (run t (ofCells ζ)).pos = z →
      (∀ s, s < t → (run s (ofCells ζ)).pos ≠ z) → Closed r (z :: ζ) (t + 1)

/-! ### The first contact with a new cell -/

/-- The state with one more black cell under the ant. -/
def CSt.withBlack (c : CSt) (z : Cell) : CSt := ⟨c.black.insert z, c.pos, c.dir⟩

/-! ### What the functions of the covering establish -/

/-- The ant of the state of `ζ` stands on the first cell of the list for the first time at the
time `t`. -/
def FirstAt : List Cell → Nat → Prop
  | [], _ => False
  | z :: ζ, t => (run t (ofCells (z :: ζ))).pos = z ∧ ∀ s, s < t → (run s (ofCells (z :: ζ))).pos ≠ z

/-- A function that closes single states. It is given the list `ζ`, the state `c` of its run at a
time `t`, and a set of cells on all of which the ant has stood before that time; if it returns
`true`, the state is closed to the depth `r` from the time `t + 1` on. -/
def StateSound (r : Nat) (f : List Cell → CSt → Std.HashSet Cell → Bool) : Prop :=
  ∀ (ζ : List Cell) (c : CSt) (seen : Std.HashSet Cell) (t : Nat), f ζ c seen = true →
    c.abs = run t (ofCells ζ) →
    (∀ x, seen.contains x = true → ∃ s, s < t ∧ (run s (ofCells ζ)).pos = x) →
    Closed r ζ (t + 1)

/-- A function that closes boxes: if it returns `true` for a box, every member of the box whose
ant meets its first cell for the first time at a time `t` is closed to the depth `r` from the
time `t + 1` on. -/
def BoxSound (r : Nat) (g : Box → Bool) : Prop :=
  ∀ B, g B = true → ∀ ν t, FirstAt (boxAt B ν) t → Closed r (boxAt B ν) (t + 1)

end LangtonsAnt


