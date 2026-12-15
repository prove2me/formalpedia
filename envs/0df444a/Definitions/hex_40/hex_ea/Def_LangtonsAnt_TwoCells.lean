-- Prove2me | Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
-- name    : LangtonsAnt_TwoCells
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:13:35.308187+00:00
-- url     : https://prove2.me/theorems/40ea3e7b-08e1-51a4-b20a-a694bc634c4c
-- title:
--   Langton's ant — TwoCells definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/TwoCells.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Two-black-cell covering framework and conditional theorem for all two-black-cell configurations from the origin.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_TwoCells`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/TwoCells.lean

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists

/-
Two black cells: the covering argument (`proofs/langtons_ant/two_black_cells.md`, Section 6), in Lean.

The file defines three checks and proves that they imply the theorem:

* `blankCheck` : the blank grid is on its highway from the block 101 on;
* `checkNear t toks` for `t < 104 · 141` : the cell on which the ant of the blank grid stands at
  the time `t`, if this is its first visit, is treated as a *near* first cell (`nearCore`);
* `checkFar j toks` for `j < 104` : the cell of the time `104 · 141 + j`, if the ant has not been
  on it since the block 101, is the base cell of a *far* family (`farCore`), whose members are
  the cells that the ant visits first at the times `104 · 141 + j + 104 n`.

`toks` is a list of integers with the guards of the families. It is not trusted: the theorem
`two_black_cells_origin` holds whenever, for every `t` and every `j`, *some* list makes the check
return `true`.
-/

namespace LangtonsAnt

/-! ### Far first cells -/

/-- The second cell stays (`f = false`) or moves with the first cell (`f = true`). -/
def famV (z x : Cell) (f : Bool) : Fam := ⟨z, x, .mm, .mm, true, false, f, false⟩

/-- The second cell is a cell of a crossing block, `a` periods along the lane; the first cell is
`b` periods farther. -/
def famC (z x : Cell) : Fam := ⟨z, x, .mm, .mm, true, true, true, false⟩

/-- The second cell lies on the final highway, `m` periods after `q`. -/
def famQ (z q : Cell) (f : Bool) (w : Drift) : Fam := ⟨z, q, .mm, w, true, false, f, true⟩

/-- The families of two-cell states of a far one-cell family with the base cell `z`. -/
def farFams (z : Cell) (w : Drift) (L : FarList) : List (Fam × Bool) :=
  (dedup L.lo).map (fun x => (famV z x false, false)) ++
  (((dedup L.hi).filter (fun x => !decide (x = z))).map (fun x => (famV z x true, false)) ++
  ((dedup L.cs).map (fun x => (famC z x, true)) ++
  (dedup L.qs).map (fun q => (famQ z q L.f w, true))))

/-- For the far family with the base cell `z`, visited first at the time `tmin`: read its guard,
test it, compute the lists of formula (4.1), and return the families of two-cell states and the
rest of the list of numbers. -/
def farData (z : Cell) (tmin : Nat) (toks : List Int) : Option (List (Fam × Bool) × List Int) :=
  match readGuard 1 toks with
  | none => none
  | some (final, w, evs, rest) =>
    if (decide (5 ≤ Drift.mm.lev z) && check1 .mm 1 [z] w final evs) = true then
      match farList .mm 1 [z] w final evs tmin with
      | none => none
      | some L => if L.m0 ≤ 1 then some (farFams z w L, rest) else none
    else none

/-- The check for a far family. -/
def farCore (z : Cell) (tmin : Nat) (toks : List Int) : Bool :=
  match farData z tmin toks with
  | none => false
  | some (fams, rest) => usedUp (coverList fams rest)

/-! ### The blank grid -/

/-- The certificate of the blank grid: from the block 101 on it is on the highway with the drift
`(-2, -2)`. -/
def blankCheck : Bool := check0 [] .mm 101

/-- The ant of the blank grid has been on the cell of the time `t` before. -/
def nearSeen (t : Nat) : Bool :=
  decide ((crunFast t (initC [])).pos ∈ (crun t (initC [])).2)

/-- The check for the time `t < 104 · 141`: nothing to do if the cell has been visited before;
otherwise the cell is a near first cell, visited first at the time `t`. -/
def checkNear (t : Nat) (toks : List Int) : Bool :=
  nearSeen t || nearCore (crunFast t (initC [])).pos t toks

/-- The ant of the blank grid has been on the cell of the time `104 · 141 + j` at a time from
the block 101 on. -/
def farSeen (j : Nat) : Bool :=
  decide ((crunFast (P * 141 + j) (initC [])).pos ∈ (crun (P * 40 + j) (crunFast (P * 101) (initC []))).2)

/-- The check for the residue `j < 104`: nothing to do if the cell of the time `104 · 141 + j`
is not new; otherwise it is the base cell of a far family. -/
def checkFar (j : Nat) (toks : List Int) : Bool :=
  farSeen j || farCore (crunFast (P * 141 + j) (initC [])).pos (P * 141 + j) toks

/-! ### The theorem -/

end LangtonsAnt


