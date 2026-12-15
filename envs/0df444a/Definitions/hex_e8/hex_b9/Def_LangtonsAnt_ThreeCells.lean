-- Prove2me | Definitions.hex_e8.hex_b9.Def_LangtonsAnt_ThreeCells
-- name    : LangtonsAnt_ThreeCells
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:15:32.916287+00:00
-- url     : https://prove2.me/theorems/e8b9f866-b49d-5419-8abe-4bfb2fc30bd6
-- title:
--   Langton's ant — ThreeCells definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/ThreeCells.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Three-black-cell covering combinators combining windowed single-state search, line checks, and box trees.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_ThreeCells`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ThreeCells.lean

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells

/-
Three black cells: the covering argument, in Lean
(`proofs/langtons_ant/three_black_cells_covering.md`).

The file defines the checks and proves that they imply the theorem:

* `blankCheck` (of `TwoCells.lean`): the blank grid is on its highway from the block 101 on;
* `checkNear3 oracle t` for `t < 104 · 141`: the cell on which the ant of the blank grid stands at
  the time `t`, if this is its first visit, is a *near* first cell, and the state with that cell is
  closed to the depth 2 (`S2`): every second cell, and behind every state with two cells every
  third;
* for `j < 104`: the cell of the time `104 · 141 + j`, if the ant has not been on it since the
  block 101, is the base cell of the family of the *far* first cells of the times
  `104 · 141 + j + 104 n`. `farKids j g` reads a guard of that family from the list `g` and gives
  the boxes of the states with two cells behind it, and `B1 oracle K` closes such a box `K` to the
  depth 1.

`oracle` gives, for every box that comes up, the list of numbers of a tree for it. Neither it nor
the list `g` is trusted: `three_black_cells` holds whenever, for every `t` and every `j`, *some*
oracle and some list make the checks return `true`.

The levels. `S0` is the search for the highway of a state with three cells, from the state of the
run of two cells at the contact with the third. `B0` tests a tree for a box of states with three
cells (`coverBox`). `S1` closes a state with two cells: it walks along its run, searches for the
highway of the state with every near third cell (as `S0` does, but first in a window of bytes,
`fastNear`), and asks `B0` for every box of third cells on the final highway. `B1` tests a
tree for a box of states with two cells; a box without parameters is run from its start and given
to `S1`, and a box that is the family of a line needs its kids, each with `B0`. `S2` closes a
state with one cell in the same way, with `S1` and `B1`.
-/

namespace LangtonsAnt

/-! ### The levels -/

/-- A box of states with three cells: the tree that the oracle has for it, as `coverBox` reads
it. A single state of the tree is run in a window of bytes first (`single3`), and the line of a
leaf is given to the stack checker. -/
def B0 (oracle : Box → List Int) : Box → Bool :=
  closeBox (fun f ζ => single3 f ζ) (fun _ _ l _ => l.ok) oracle

/-- A state with two cells. The walk along its run is `fastNear`, which does for every near third
cell what `S0` does, in a window of bytes where that is possible (`Fast.lean`). -/
def S1 (oracle : Box → List Int) : List Cell → CSt → Std.HashSet Cell → Bool :=
  closeStateW fastNear (B0 oracle)

/-- A box that is the family of a line: `g` accepts all its kids. -/
def leafWith (g : Box → Bool) (k : Nat) (B : Box) (l : Line) (us : List Use) : Bool :=
  match leafKids k B l us with
  | none => false
  | some kids => kids.all g

/-- A box of states with two cells. -/
def B1 (oracle : Box → List Int) : Box → Bool :=
  closeBox (fun f ζ => scratch (S1 oracle) f ζ) (leafWith (B0 oracle)) oracle

/-- A state with one cell. -/
def S2 (oracle : Box → List Int) : List Cell → CSt → Std.HashSet Cell → Bool :=
  closeState (S1 oracle) (B1 oracle)

/-! ### Near first cells -/

/-- The check for the time `t < 104 · 141`: nothing to do if the ant of the blank grid has been on
the cell of that time before; otherwise the state with that cell is closed to the depth 2. -/
def checkNear3 (oracle : Box → List Int) (t : Nat) : Bool :=
  nearSeen t ||
    S2 oracle [(crunFast t (initC [])).pos]
      ((crunFast t (initC [])).withBlack (crunFast t (initC [])).pos)
      (Std.HashSet.ofList (crun t (initC [])).2)

/-! ### Far first cells -/

/-- The boxes of the states with two cells behind the far first cells of the residue `j`: the
list `g` has a line whose family is the family of these first cells, and the numbers that say so;
the boxes are the kids of that leaf. -/
def farKids (j : Nat) (g : List Int) : Option (List Box) :=
  match readLine g with
  | none => none
  | some (l, r) =>
    match readUses l.ds.length r with
    | none => none
    | some (us, _) =>
      if leafFits 1 [((crunFast (P * 141 + j) (initC [])).pos, [Drift.mm.vec])] l us then
        leafKids 1 [((crunFast (P * 141 + j) (initC [])).pos, [Drift.mm.vec])] l us
      else none

/-! ### The theorem -/

end LangtonsAnt


