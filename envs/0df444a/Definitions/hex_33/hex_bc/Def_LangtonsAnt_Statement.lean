-- Prove2me | Definitions.hex_33.hex_bc.Def_LangtonsAnt_Statement
-- name    : LangtonsAnt_Statement
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:04.815592+00:00
-- url     : https://prove2.me/theorems/33bc6da7-d66e-596a-9c75-7cb6ec3d8e0f
-- title:
--   Langton's ant — Statement definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Statement.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Core state space ($\mathbb{Z}^2$ cells, four cardinal headings, colorings), single-step dynamics, multi-step runs, the blank grid, the period-104 highway predicate, and the three-black-cells and highway-conjecture statements.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Statement`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Statement.lean

/-
Langton's ant on a grid with at most three black cells: the statement.

This file imports nothing, and Lean 4 (version 4.35.0) checks it as it stands. It has every
definition that the statement uses, and the statement itself, `ThreeBlackCells`. Every other file
of the development imports this one, and the theorem

    theorem LangtonsAnt.threeBlackCells : ThreeBlackCells

of `ThreeBlackCells.lean` is about these definitions.

The grid is `ℤ²`. A cell is a pair `(x, y)` of integers; `y` points north. A cell is white or black
(`false` or `true`). The ant stands on a cell and has a heading. One step: the ant turns by 90°, to
the right on a white cell and to the left on a black cell; the colour of that cell is changed; the
ant moves one cell forward. The heading of a state is the one with which the ant arrived on its
cell, so a step begins with the turn.

The highway. From the blank grid the ant moves without a visible order for about ten thousand
steps. Then its motion repeats: every 104 steps it is two cells farther along a diagonal, for ever.
`OnHighway σ` says this of the ant that starts in the state `σ`: there are a time `K` and a vector
`w = (±2, ±2)` such that at every time `n ≥ K` the ant is, 104 steps later, on the cell `w` away.

The statement: on a grid with at most three black cells the ant, started on any cell with any
heading, is on the highway from some time on. For all grids with finitely many black cells this is
the highway conjecture, which is open (`HighwayConjecture`, at the end).
-/

namespace LangtonsAnt

/-! ### The ant -/

/-- A cell of the square lattice `ℤ²`. -/
structure Cell where
  x : Int
  y : Int
deriving DecidableEq

instance : Add Cell := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩

/-- The four headings. -/
inductive Dir where
  | N | E | S | W
deriving DecidableEq

namespace Dir

/-- Rotate a heading by 90° clockwise. -/
def right : Dir → Dir
  | N => E | E => S | S => W | W => N

/-- Rotate a heading by 90° counter-clockwise. -/
def left : Dir → Dir
  | N => W | W => S | S => E | E => N

/-- The unit vector of a heading. -/
def vec : Dir → Cell
  | N => ⟨0, 1⟩ | E => ⟨1, 0⟩ | S => ⟨0, -1⟩ | W => ⟨-1, 0⟩

end Dir

/-- A state: a colouring of the plane (`true` is black), the cell of the ant, and its heading. -/
structure State where
  col : Cell → Bool
  pos : Cell
  dir : Dir

/-- The heading after the turn: right on a white cell, left on a black cell. -/
def turn (s : State) : Dir :=
  if s.col s.pos then s.dir.left else s.dir.right

/-- One step of Langton's ant: turn, change the colour of the cell, move forward. -/
def step (s : State) : State where
  col := fun z => if z = s.pos then !s.col z else s.col z
  pos := s.pos + (turn s).vec
  dir := turn s

/-- `run n s` is the state reached from `s` after `n` steps. -/
def run : Nat → State → State
  | 0, s => s
  | n + 1, s => run n (step s)

/-- The blank grid: every cell white, the ant at the origin, facing north. -/
def blank : State where
  col := fun _ => false
  pos := ⟨0, 0⟩
  dir := .N

/-! ### The definitions, tried

The first five steps from the blank grid visit `(1, 0)`, `(1, -1)`, `(0, -1)`, `(0, 0)`,
`(-1, 0)`: four right turns on white cells, then a left turn on the origin, which is black by then
and white again afterwards. -/

/-! ### The statement -/

/-- The ant that starts in the state `σ` is on the highway from some time on: from the time `K` on
its motion has the period 104 and the drift `w = (±2, ±2)`. -/
def OnHighway (σ : State) : Prop :=
  ∃ (w : Cell) (K : Nat), (w.x = 2 ∨ w.x = -2) ∧ (w.y = 2 ∨ w.y = -2) ∧
    ∀ j, (run (K + j + 104) σ).pos = (run (K + j) σ).pos + w

/-- The grid of the state `σ` has at most `m` black cells: its black cells are the entries of a
list of length at most `m`. Nothing is asked of the cell and the heading of the ant. -/
def AtMostBlack (m : Nat) (σ : State) : Prop :=
  ∃ A : List Cell, A.length ≤ m ∧ ∀ z, σ.col z = true ↔ z ∈ A

/-- **At most three black cells.** On a grid with at most three black cells the ant, started on
any cell with any heading, is on the highway from some time on. -/
def ThreeBlackCells : Prop :=
  ∀ σ : State, AtMostBlack 3 σ → OnHighway σ

/-- **The highway conjecture**, which is open: the same on every grid with finitely many black
cells. `ThreeBlackCells` is its case of at most three black cells. -/
def HighwayConjecture : Prop :=
  ∀ σ : State, (∃ A : List Cell, ∀ z, σ.col z = true ↔ z ∈ A) → OnHighway σ

end LangtonsAnt


