-- Prove2me | Definitions.hex_4b.hex_51.Def_LangtonsAnt_ThreeCellsBig
-- name    : LangtonsAnt_ThreeCellsBig
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:16:10.481909+00:00
-- url     : https://prove2.me/theorems/4b517992-0749-5267-a9ac-6974102b6d2c
-- title:
--   Langton's ant — ThreeCellsBig definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/ThreeCellsBig.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Full three-black-cell covering reduction (`closed_blank_g`, `three_black_cells_t`) using the $1024\times 1024$ windowed verifier and accepted-line sets.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_ThreeCellsBig`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ThreeCellsBig.lean

import Definitions.hex_0a.hex_56.Def_LangtonsAnt_LineSet
import Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig

/-
The checks behind the far first cells, with the window of 1024 by 1024 cells.

`B1s` (`LineSet.lean`) closes a box of states with two cells with the window of 512 by 512 cells
for the single states of its trees and for the walks along the runs of its states with two cells.
`B1t` is the same function with the search `single3B` for a single state of a tree of three
cells, which tries the larger window before it takes the way of the hash set, and with the walk
`Big.fastNear`, which has the larger window.

* `B0V single ok`, `S1V near single ok`, `B1V near single ok` are the functions `B0`, `S1`, `B1` of
  `ThreeCells.lean` with a search `single` for the single states of the trees of three cells, a
  walk `near` over the near third cells, and a check `ok` of lines; they are sound if these three
  are.
* `closed_blank_g` is `closed_blank` with what the checks establish in the place of the checks.
* `three_black_cells_t`: the theorem `three_black_cells`, with, for every box of states with two
  cells behind the far first cells, `true` from `B1`, from `B1q`, from `B1s (accSet L)` or from
  `B1t (accSet L)`.

The files of the functions `checkNear3`, `B1`, `B1q`, `B1s` are not changed: the values that a
compiled program has computed for them are values of the functions of this theorem.
-/

namespace LangtonsAnt

/-- A search for the highway of a single state is sound. -/
def SingleSound (single : Nat → List Cell → Bool) : Prop := ∀ f ζ, single f ζ = true → Good ζ

/-! ### The levels -/

/-- `B0`, with the search `single` for the single states and the check `ok` for the lines. -/
def B0V (single : Nat → List Cell → Bool) (ok : Line → Bool) (oracle : Box → List Int) : Box → Bool :=
  closeBox single (fun _ _ l _ => ok l) oracle

/-- `S1`, with the walk `near` over the near third cells. -/
def S1V (near : List Cell → Nat → CSt → Std.HashSet Cell → Bool) (single : Nat → List Cell → Bool)
    (ok : Line → Bool) (oracle : Box → List Int) : List Cell → CSt → Std.HashSet Cell → Bool :=
  closeStateW near (B0V single ok oracle)

/-- `B1`, with the walk `near`, the search `single` and the check `ok`. -/
def B1V (near : List Cell → Nat → CSt → Std.HashSet Cell → Bool) (single : Nat → List Cell → Bool)
    (ok : Line → Bool) (oracle : Box → List Int) : Box → Bool :=
  closeBox (fun f ζ => scratch (S1V near single ok oracle) f ζ) (leafWith (B0V single ok oracle)) oracle

/-- A box of states with two cells: `B1s`, with the window of 1024 by 1024 cells. -/
def B1t (S : Std.HashSet FamKey) (oracle : Box → List Int) : Box → Bool :=
  B1V Big.fastNear single3B (fun l => S.contains l.key) oracle

/-! ### The theorem -/

end LangtonsAnt


