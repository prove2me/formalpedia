-- Prove2me | Definitions.hex_23.hex_50.Def_LangtonsAnt_Certificates
-- name    : LangtonsAnt_Certificates
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:16:30.414119+00:00
-- url     : https://prove2.me/theorems/23504691-2b90-5281-8367-4c85b1c5e42f
-- title:
--   Langton's ant — Certificates definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Certificates.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Certificate parser (`Witness`, `nearCheck`, `farCheck`) and the final pure-kernel reduction theorem `threeBlackCells_of_tasks`.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Certificates`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Certificates.lean

import Definitions.hex_4b.hex_51.Def_LangtonsAnt_ThreeCellsBig

/-
The checks of the theorem for three black cells, as functions of a text.

`closed_blank_g` (`ThreeCellsBig.lean`) asks, for every time `t < 104 · 141` and for every residue
`j < 104`, for a statement that a check establishes with the help of an oracle (a tree for every
box that comes up) and of a list of lines. Here the oracle and the lines are read from a text, the
*certificate* of a task, so that the check of a task is a closed term of type `Bool`, which
`native_decide` evaluates.

* `Witness.read data`: the table of the trees and the set of the families of the accepted lines,
  read from the rows `BOX` and `LINE` of the text. The set carries the proof that it is `accSet L`
  for some list `L`; nothing else about the reading is proved, and nothing else is needed: the
  checks are sound for every table.
* `nearCheck big data t`: the check for the time `t`, `checkNear3V` with the set of the accepted
  lines, and with the window of 1024 by 1024 cells or the one of 512 by 512 for the walks.
  `nearCheck_sound`: if it is `true`, then `NearOK t`.
* `farCheck g data j lo hi`: the boxes number `lo ≤ i < hi` of `farKids j g`, each with `B1t`.
  `farCheck_sound`: if it is `true`, then `FarRange j g lo hi`.
* `FarRange.append`, `FarOK.of_range`, `near_of_rest`, `far_of_rest`: the statements of the tasks,
  put together.
* `threeBlackCells_of_tasks`: the statement `ThreeBlackCells` of `Statement.lean` holds if
  `blankCheck` is `true`, `NearOK t` holds for every `t < 104 · 141` and `FarOK j` for every
  `j < 104`.

The theorems of this file depend on the three standard axioms or on fewer. The modules of the
library `Checks` state the checks of the tasks, each with its certificate, and prove them by
`native_decide`; `ThreeBlackCells.lean` puts them into this theorem.
-/

namespace LangtonsAnt

/-! ### The near first cells, with a walk, a search for single states and a check of lines -/

/-! ### Reading a certificate -/

/-! A certificate can be packed (program `lzpack` of the scripts): a byte `!` and six bytes after it
stand for a run of bytes that the text has earlier, four bytes for the distance and two for the
length less 8, each byte 59 plus six bits. A text without `!` is its own packed form. -/

/-! ### The checks of the tasks -/

/-- What a check for the time `t` gives: if the ant of the blank grid stands on its cell of the
time `t` for the first time, the state with that cell is closed to the depth 2. -/
def NearOK (t : Nat) : Prop := (∀ s, s < t → bpos s ≠ bpos t) → Closed 2 [bpos t] (t + 1)

/-- A box of states with two cells is closed to the depth 1. -/
def BoxOK (K : Box) : Prop := ∀ ρ t, FirstAt (boxAt K ρ) t → Closed 1 (boxAt K ρ) (t + 1)

/-- What the checks for the residue `j` give: the hypothesis of `closed_blank_g` for `j`. -/
def FarOK (j : Nat) : Prop :=
  farSeen j = true ∨ ∃ g kids, farKids j g = some kids ∧ ∀ K, K ∈ kids → BoxOK K

/-! ### Putting the tasks together -/

end LangtonsAnt


