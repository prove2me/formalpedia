-- Prove2me | Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
-- name    : LangtonsAnt_KidsParam
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:14:44.247407+00:00
-- url     : https://prove2.me/theorems/1aedab89-1fb7-5e21-8577-c22c3cb79896
-- title:
--   Langton's ant — KidsParam definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/KidsParam.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Parametric child-generation and box decomposition behind guarded highway families.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_KidsParam`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/KidsParam.lean

import Definitions.hex_d8.hex_01.Def_LangtonsAnt_ChainClosure
import Definitions.hex_6e.hex_e5.Def_LangtonsAnt_NoMeet
import Definitions.hex_bf.hex_af.Def_LangtonsAnt_ChainLists

/-
From the entries of a list of visited cells to cells of boxes.

An entry of `ListsMany.lean` stands for the cells `cell + Σ ν i · v i + j · dir`, where the sum runs
over the stretches that move the cell and `j` is restricted by the range of the entry. A box
(`CoverBox.lean`) has cells `c + Σ ρ k · V k` with free parameters `ρ k ≥ 0`. This file turns the
one into the other, for a family with `ns` stretches:

* the parameters `0, …, ns - 1` of the box are the numbers of periods of the stretches, and the
  parameter `ns` is the index `j` of the entry;
* for an entry of the block of a crossing of the stretch `i`, whose index is restricted by the
  number `ν i` of periods of that stretch, the parameter `i` of the box is `ν i - j`. This turns
  both ranges `0 ≤ j < ν i` and `1 ≤ j ≤ ν i` into free parameters (and admits `j = 0` and
  `j = ν i` in both cases, which does no harm). The other cells of the state depend on `ν i` as
  well, and are rewritten with `parCell`.

`kidCell_at` and `parCell_at` say that the cell of the entry and the other cells of the member
`ν` are the cells of the box for the parameters `kidNu`.
-/

namespace LangtonsAnt

/-! ### Cells -/

theorem kd_add_zero (a : Cell) : a + ⟨0, 0⟩ = a := by
  apply Cell.ext <;> simp

theorem kd_nsmul_zero (n : Nat) : Cell.nsmul n ⟨0, 0⟩ = ⟨0, 0⟩ := by
  apply Cell.ext <;> simp [Cell.nsmul]

theorem kd_zero_nsmul (u : Cell) : Cell.nsmul 0 u = ⟨0, 0⟩ := by
  apply Cell.ext <;> simp [Cell.nsmul]

/-! ### Sums of the vectors of a box -/

/-- The vector of the parameter `i₀`, in a list whose first vector is that of the parameter `m`. -/
def vecOf : Nat → List Cell → Nat → Cell
  | _, [], _ => ⟨0, 0⟩
  | m, v :: vs, i₀ => if m = i₀ then v else vecOf (m + 1) vs i₀

/-! ### The stretches that move a cell, as vectors of parameters -/

/-- Add the vectors of the stretches of the list to the vectors `base` of the parameters: the
stretch with the number `i` moves by one more of its vector for every unit of the parameter `i`. -/
def moverVecs : List (Nat × SDrift) → List Cell → List Cell
  | [], base => base
  | x :: l, base => addAt x.2.vec x.1 (moverVecs l base)

/-- The sum of the vectors of the stretches, each taken its number of times. -/
def tot (ν : Nat → Nat) : List (Nat × SDrift) → Cell
  | [] => ⟨0, 0⟩
  | x :: l => tot ν l + Cell.nsmul (ν x.1) x.2.vec

/-- The numbers of the stretches of the list are below `ns`. -/
def idsBelow (ns : Nat) (l : List (Nat × SDrift)) : Bool := l.all (fun x => decide (x.1 < ns))

/-- A cell of a family with `ns` stretches, as a cell of a box with `ns` parameters. -/
def lineCell (ns : Nat) (cs : List Spec) (z : Cell) : BCell :=
  (z, moverVecs (movedOf cs z) (List.replicate ns ⟨0, 0⟩))

/-! ### Entries -/

/-- The vectors by which the numbers of periods of the `ns` stretches move the cell of an entry. -/
def entryVecs (ns : Nat) (e : Entry) : List Cell :=
  moverVecs e.outer (moverVecs e.inner (List.replicate ns ⟨0, 0⟩))

/-- The stretches of the entry have numbers below `ns`, and so has the stretch of its range. -/
def Entry.idsOk (ns : Nat) (e : Entry) : Bool :=
  idsBelow ns e.inner && idsBelow ns e.outer &&
  (match e.range with
   | .below i => decide (i < ns)
   | .upto i => decide (i < ns)
   | _ => true)

/-- The stretch whose number of periods restricts the index of the entry. -/
def Entry.split (e : Entry) : Option Nat :=
  match e.range with
  | .below i => some i
  | .upto i => some i
  | _ => none

/-- The cell of the entry, as a cell of a box with `ns + 1` parameters. -/
def kidCell (ns : Nat) (e : Entry) : BCell :=
  match e.range with
  | .point => (e.cell, entryVecs ns e ++ [⟨0, 0⟩])
  | .all => (e.cell, entryVecs ns e ++ [e.dir.vec])
  | .below i => (e.cell, entryVecs ns e ++ [e.dir.vec + vecOf 0 (entryVecs ns e) i])
  | .upto i => (e.cell, entryVecs ns e ++ [e.dir.vec + vecOf 0 (entryVecs ns e) i])

/-- A cell of a box with `ns` parameters, as a cell of the box of an entry, with `ns + 1`. -/
def parCell (sp : Option Nat) (c : BCell) : BCell :=
  match sp with
  | none => (c.1, c.2 ++ [⟨0, 0⟩])
  | some i => (c.1, c.2 ++ [vecOf 0 c.2 i])

/-- The parameters of the box of an entry, for the numbers of periods `ν` and the index `j`. -/
def kidNu (ns : Nat) (e : Entry) (ν : Nat → Nat) (j : Nat) : Nat → Nat :=
  match e.range with
  | .point => ν
  | .all => upd ν ns j
  | .below i => upd (upd ν i (ν i - j)) ns j
  | .upto i => upd (upd ν i (ν i - j)) ns j

end LangtonsAnt


