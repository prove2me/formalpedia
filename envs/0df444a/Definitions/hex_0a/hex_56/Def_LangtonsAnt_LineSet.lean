-- Prove2me | Definitions.hex_0a.hex_56.Def_LangtonsAnt_LineSet
-- name    : LangtonsAnt_LineSet
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:15:59.512901+00:00
-- url     : https://prove2.me/theorems/0a56f4a5-e7e4-50c9-9457-58d258c17999
-- title:
--   Langton's ant — LineSet definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/LineSet.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Hash-set backed accepted-line lookup (`accSet`, `accInto`) for fast box-leaf verification.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_LineSet`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/LineSet.lean

import Definitions.hex_a6.hex_b4.Def_LangtonsAnt_FastLines

/-
The lines of the leaves of a box, checked once.

`B1` and `B1q` give the line of every leaf of every tree to the check of lines. Behind the far
first cells the same line is the leaf of many trees: one box of states with two cells can have
1.2 million leaves with a line, and 0.4 million different lines.

Here the lines come in a list `L`, beside the trees. `accSet L` is the set of the families of the
lines of the list that `Line.okQ` accepts: of a line, its stretches, its cells and the drift of its
final highway, which are all that the statement about a line names. `B1s S oracle` is `B1` with,
for the line of a leaf, the question whether the family of the line is in the set `S`.

* `lineSound_accSet`: the check `fun l => (accSet L).contains l.key` is sound for lines.
* `three_black_cells_s`: the theorem `three_black_cells`, with, for every box of states with two
  cells behind the far first cells, `true` from `B1`, from `B1q`, or from `B1s (accSet L)` for some
  list `L`.

The list `L` is not trusted, any more than the trees are: a line that the check does not accept is
not in the set, and a leaf whose family is not in the set is refused. The lines of the leaves of
the trees need no rules then; only their stretches and their cells are read.
-/

namespace LangtonsAnt

/-- What the statement about a line names: the stretches, the cells of the base state, and the
drift of the final highway. -/
abbrev FamKey := List (SDrift × Int) × List Cell × Drift

def Line.key (l : Line) : FamKey := (l.ds, l.cells, l.w)

/-- Every member of the family reaches the highway. -/
def FamKey.Covered (k : FamKey) : Prop :=
  ∀ ν : Nat → Nat, ReachesHighway k.2.2 (memberL ν (specs0 0 k.1) k.2.1)

/-- The families of the lines of the list that `Line.okQ` accepts, put into the set `S`. -/
def accInto (S : Std.HashSet FamKey) (L : List Line) : Std.HashSet FamKey :=
  L.foldl (fun S l => if l.okQ then S.insert l.key else S) S

/-- The families of the lines of the list that `Line.okQ` accepts. -/
def accSet (L : List Line) : Std.HashSet FamKey := accInto ∅ L

/-- A box of states with two cells: `B1`, with a set of families for the lines of the leaves. -/
def B1s (S : Std.HashSet FamKey) (oracle : Box → List Int) : Box → Bool :=
  B1W (fun l => S.contains l.key) oracle

end LangtonsAnt


