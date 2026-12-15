-- Prove2me | Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask
-- name    : LangtonsAnt_Bitmask
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:32.711222+00:00
-- url     : https://prove2.me/theorems/b5fea1a5-fc85-5699-afb1-f4521b8f14b5
-- title:
--   Langton's ant — Bitmask definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Bitmask.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Bitmask-backed computable window model of Langton's ant for fast kernel verification of the blank-grid run.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Bitmask`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Bitmask.lean

import Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma

/-
A computable model of the ant, and the proof that it simulates the real one.

The grid is stored as one natural number (bit `k` set = the cell with key `k` is
black). Cell `(x, y)` has key `(x + y + 64) * 128 + (x + 64)`; the cells with
`-64 ≤ x < 64` and `x + y ≥ -64` (the window) are in bijection with the natural
numbers. With this numbering, and away from the boundary of the window,

* a step north / east / south / west changes the key by `+128 / +129 / -128 / -129`;
* the translation by `(-2, -2)` changes the key by `-514`;
* a cell lies in the half-plane `x + y ≤ -25` exactly when its key is below `5120`.

Lean's kernel computes with natural numbers natively, so statements about this
model can be checked by plain evaluation (`decide +kernel`).
-/

namespace LangtonsAnt

/-! ### Keys and cells -/

/-- The cell with key `k`. -/
def cellOf (k : Nat) : Cell := ⟨(k % 128 : Nat) - 64, (k / 128 : Nat) - (k % 128 : Nat)⟩

/-- The key of a cell (meaningful only for cells in the window). -/
def keyOf (z : Cell) : Nat := (z.x + z.y + 64).toNat * 128 + (z.x + 64).toNat

/-- The window of cells that have a key. -/
def InWin (z : Cell) : Prop := 0 ≤ z.x + 64 ∧ z.x + 64 < 128 ∧ 0 ≤ z.x + z.y + 64

instance (z : Cell) : Decidable (InWin z) := by unfold InWin; exact inferInstance

/-- Safety margin: a key that is well inside the window. -/
def Interior (k : Nat) : Prop := 8 ≤ k % 128 ∧ k % 128 ≤ 119 ∧ 1024 ≤ k

instance (k : Nat) : Decidable (Interior k) := by unfold Interior; exact inferInstance

/-- Moving the key by `-514` moves the cell by `(-2, -2)`. -/
theorem cellOf_sub_514 (k : Nat) (h : Interior k) : cellOf (k - 514) = cellOf k + ⟨-2, -2⟩ := by
  simp only [Interior] at h
  apply Cell.ext <;> simp only [cellOf, Cell.add_x, Cell.add_y] <;> omega

/-! ### The computable ant -/

/-- A state of the computable model: grid bits, the ant's key, the heading. -/
structure BState where
  grid : Nat
  key : Nat
  dir : Dir
deriving DecidableEq

/-- The key after one move in the given direction. -/
def move (k : Nat) : Dir → Nat
  | .N => k + 128 | .E => k + 129 | .S => k - 128 | .W => k - 129

/-- One step of the computable ant. -/
def bstep (b : BState) : BState :=
  let d := if b.grid.testBit b.key then b.dir.left else b.dir.right
  { grid := b.grid ^^^ (1 <<< b.key), key := move b.key d, dir := d }

/-- The real state that a computable state stands for. -/
def BState.abs (b : BState) : State where
  col := fun z => decide (InWin z) && b.grid.testBit (keyOf z)
  pos := cellOf b.key
  dir := b.dir

/-! ### Black cells stay inside the window -/

/-- Every black cell of the grid `g` is well inside the window. -/
def Clean (g : Nat) : Prop := ∀ i, g.testBit i = true → Interior i

theorem clean_zero : Clean 0 := by
  intro i hi
  simp at hi

/-! ### Runs -/

/-- `n` steps of the computable ant; fails if the ant ever leaves the interior. -/
def brun : Nat → BState → Option BState
  | 0, b => some b
  | n + 1, b => if Interior b.key then brun n (bstep b) else none

/-- Like `brun`, but also fails if the ant ever stands on a key `≥ 5120`,
i.e. outside the half-plane `x + y ≤ -25`. -/
def brunBelow : Nat → BState → Option BState
  | 0, b => some b
  | n + 1, b => if Interior b.key ∧ b.key < 5120 then brunBelow n (bstep b) else none

/-- Two computable ants run in lockstep for `n` steps. Fails unless, before every step,
both are in the interior and the second one sits at the first one's key minus `514`,
i.e. at the first one's cell plus `(-2, -2)`. Returns the final state of the first ant. -/
def lock : Nat → BState → BState → Option BState
  | 0, a, _ => some a
  | n + 1, a, b =>
    if Interior a.key ∧ Interior b.key ∧ b.key + 514 = a.key then lock n (bstep a) (bstep b)
    else none

/-! ### Bit masks of explicit lists of keys -/

/-! ### The finite check behind hypothesis (H2) -/

/-- Below key `5120`, the grid `g1` is the grid `g0` moved down by `514` keys. -/
def ShiftedBelow (g0 g1 : Nat) : Prop := (g0 % 2 ^ 5120) >>> 514 = g1 % 2 ^ 4606

instance (g0 g1 : Nat) : Decidable (ShiftedBelow g0 g1) := by unfold ShiftedBelow; exact inferInstance

end LangtonsAnt


