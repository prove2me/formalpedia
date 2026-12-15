-- Prove2me | Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
-- name    : LangtonsAnt_CoverBox
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:14:16.820877+00:00
-- url     : https://prove2.me/theorems/4e0d596d-84b0-5508-956e-86c050da9c79
-- title:
--   Langton's ant — CoverBox definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/CoverBox.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Parametric boxes of initial black-cell placements, affine line decompositions, and sound box-covering trees.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_CoverBox`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
import Definitions.hex_29.hex_3b.Def_LangtonsAnt_Chains

/-
Boxes, and a checker for coverings of a box
(`proofs/langtons_ant/three_black_cells_covering.md`, Sections 3.2 and 5).

The families of `CoverFamilies.lean` have two black cells and two parameters, and their coverings
have the form of `proofs/langtons_ant/two_black_cells.md`, Section 6.3. Here a family has any number
of cells and of parameters, and a covering may use every guard that the stack checker accepts:
opposite stretches, stretches by several periods, crossings in blocks of any length.

* A *box* is a list of cells, each with a vector for every parameter: `boxAt B ν` is the list of
  the cells `z + Σ ν j · v j`. Every parameter runs through all natural numbers. A lower bound, a
  fixed value and a progression are substitutions `a + b n` for a parameter `n` (`boxSub`), and
  they give a box again (`boxSub_at`).
* A *certificate* is a list of integers, which comes from outside and is not trusted. It is a
  tree, written in prefix form:

      0 f                       the box does not depend on its parameters, and `findSparse` finds
                                the highway of its state within `f` blocks;
      1 line uses               a line of the stack checker, as numbers (below), that the checker
                                accepts, and for every stretch of the line three numbers `j m q`:
                                the box is the family of the line in which that stretch is applied
                                `m + q n` times, where `n` is the parameter `j` of the box;
      2 j δ c₀ … c_{δ-1} c      certificates for the boxes with the parameter `j` equal to
                                `0, …, δ - 1`, and one for the box with the parameter `j` at least `δ`;
      3 j p c₀ … c_{p-1}        certificates for the boxes in which the parameter `j` is `r + p n`,
                                for every `r < p`.

  A line is `kind ns stretches ncells cells final drift nrules rules`, with the numbers of a line
  `CERT` (`kind` 0), `CERTQ` (1) or `CERTP` (2) of the program `stackcheck` in their order.
* `coverBox_sound`: if `coverBox` accepts a certificate for a box, every member of the box reaches
  the highway. `coverTree_sound` is the same with the lines apart: `coverTree` tests the tree and
  returns the lines of its leaves, and the theorem has the answers of the checker for these lines
  as a hypothesis.

What the functions read is not trusted and need not be: the theorem holds whatever the list is.
The test of a leaf compares the box with the family of the line as Lean computes it from the
stretches and the cells of the line (`lineBox`, `lineBox_at`), so that nothing rests on how the
caller understands a line.
-/

namespace LangtonsAnt

/-! ### Sums of cells -/

/-! ### Boxes -/

/-- A cell of a box: the cell for the parameters 0, and the vector by which each parameter moves
it. -/
abbrev BCell := Cell × List Cell

/-- A box: a family of lists of black cells, with any number of parameters. -/
abbrev Box := List BCell

/-- The sum of the vectors, the vector number `t` taken `ν (i + t)` times. -/
def lin (ν : Nat → Nat) : Nat → List Cell → Cell
  | _, [] => ⟨0, 0⟩
  | i, v :: vs => Cell.nsmul (ν i) v + lin ν (i + 1) vs

/-- The cell for the parameters `ν`. -/
def bcellAt (ν : Nat → Nat) (c : BCell) : Cell := c.1 + lin ν 0 c.2

/-- The black cells of the member of the box with the parameters `ν`. -/
def boxAt (B : Box) (ν : Nat → Nat) : List Cell := B.map (bcellAt ν)

/-! ### Substitutions -/

/-- The vectors after `a + b n` is put for the parameter `j`. The first vector of the list has the
number `i`. -/
def subVs (j b : Nat) : Nat → List Cell → List Cell
  | _, [] => []
  | i, v :: vs => (if i = j then Cell.nsmul b v else v) :: subVs j b (i + 1) vs

/-- What the substitution adds to the cell. -/
def subC (j a : Nat) : Nat → List Cell → Cell
  | _, [] => ⟨0, 0⟩
  | i, v :: vs => if i = j then Cell.nsmul a v + subC j a (i + 1) vs else subC j a (i + 1) vs

def bcellSub (j a b : Nat) (c : BCell) : BCell := (c.1 + subC j a 0 c.2, subVs j b 0 c.2)

/-- The box in which `a + b n` is put for the parameter `j`: with `b = 0` the parameter has the
value `a`, with `b = 1` it is at least `a`, and with `b = p` it runs through a progression. -/
def boxSub (j a b : Nat) (B : Box) : Box := B.map (bcellSub j a b)

/-- The parameters `ν` with the value `x` for the parameter `j`. -/
def upd (ν : Nat → Nat) (j x : Nat) : Nat → Nat := fun i => if i = j then x else ν i

theorem upd_at (ν : Nat → Nat) (j x : Nat) : upd ν j x j = x := by
  show (if j = j then x else ν j) = x
  rw [if_pos rfl]

/-! ### A box without parameters -/

def constVs (vs : List Cell) : Bool := vs.all (fun v => decide (v = ⟨0, 0⟩))

/-- No parameter moves a cell of the box. -/
def constB (B : Box) : Bool := B.all (fun c => constVs c.2)

/-- A single state: search for its highway, for at most `fuel` blocks. -/
def singleF (fuel : Nat) (cells : List Cell) : Bool := (findSparse fuel (initC cells) none 0).isSome

/-! ### The family of a line, as a box -/

/-- Add the vector to the entry number `j` of the list. -/
def addAt (v : Cell) : Nat → List Cell → List Cell
  | _, [] => []
  | 0, x :: xs => (x + v) :: xs
  | j + 1, x :: xs => x :: addAt v j xs

/-- How a covering uses a stretch of a line: the parameter `j` of the box, and two numbers `m`,
`q`. The stretch is applied `m + q n` times, where `n` is the parameter `j`. -/
abbrev Use := Nat × Nat × Nat

def usePar (us : List Use) (a : Nat) : Nat := (us.getD a (0, 0, 0)).1
def useOff (us : List Use) (a : Nat) : Nat := (us.getD a (0, 0, 0)).2.1
def useMul (us : List Use) (a : Nat) : Nat := (us.getD a (0, 0, 0)).2.2

/-- The numbers of periods of the stretches of the line, for the parameters `ν` of the box. -/
def useNu (us : List Use) (ν : Nat → Nat) : Nat → Nat :=
  fun a => useOff us a + useMul us a * ν (usePar us a)

/-- A cell of the line for the parameters 0 of the box. -/
def lbase (us : List Use) : List Spec → Cell → Cell
  | [], z => z
  | a :: cs, z =>
    if a.d.lev z < a.s then lbase us cs z else lbase us cs z + Cell.nsmul (useOff us a.id) a.d.vec

/-- The vectors by which the `k` parameters of the box move a cell of the line. -/
def lvec (k : Nat) (us : List Use) : List Spec → Cell → List Cell
  | [], _ => List.replicate k ⟨0, 0⟩
  | a :: cs, z =>
    if a.d.lev z < a.s then lvec k us cs z
    else addAt (Cell.nsmul (useMul us a.id) a.d.vec) (usePar us a.id) (lvec k us cs z)

/-- Every stretch of the line is given one of the `k` parameters of the box. -/
def usesOk (k : Nat) (us : List Use) (cs : List Spec) : Bool :=
  cs.all (fun a => decide (usePar us a.id < k))

/-- The family of a line, as a box with `k` parameters. -/
def lineBox (k : Nat) (us : List Use) (cs : List Spec) (cells : List Cell) : Box :=
  cells.map (fun z => (lbase us cs z, lvec k us cs z))

/-- The two boxes have the same cells, with the same vectors. -/
def sameB (B L : Box) : Bool := B.all (fun c => decide (c ∈ L)) && L.all (fun c => decide (c ∈ B))

/-! ### Lines -/

/-- A line of the stack checker: the stretches, the black cells of the base state, the drift of
the final highway, the block of the certificate, and the rules: without the lengths of the blocks
of the crossings (a line `CERT`, for `checkL`) or with them (a line `CERTQ` or `CERTP`, for
`listFrom`). The number `kind` (0, 1, 2 for `CERT`, `CERTQ`, `CERTP`) is kept for the printing
only. -/
structure Line where
  kind : Nat
  ds : List (SDrift × Int)
  cells : List Cell
  w : Drift
  final : Nat
  timed : Bool
  plain : List (Nat × Ev)
  rules : List (Nat × EvQ)

/-- The answer of the checker, as the program `stackcheck` asks for it. -/
def Line.ok (l : Line) : Bool :=
  if l.timed then (listFrom l.ds l.cells l.w l.final l.rules 0).isSome
  else checkL l.ds l.cells l.w l.final l.plain

/-- The test of a leaf, without the test of the line itself: every stretch of the line has a
parameter of the box, and the box is the family of the line. -/
def leafFits (k : Nat) (B : Box) (l : Line) (us : List Use) : Bool :=
  usesOk k us (specs0 0 l.ds) && sameB B (lineBox k us (specs0 0 l.ds) l.cells)

/-! ### Reading a line

Nothing is proved about these functions, and nothing has to be. They are as strict as the program
`stackcheck` is. -/

def readStretches (periods : Bool) : Nat → List Int → Option (List (SDrift × Int) × List Int)
  | 0, r => some ([], r)
  | n + 1, r =>
    match periods, r with
    | false, d :: lo :: r' =>
      match Drift.ofInt d, readStretches periods n r' with
      | some d, some (ds, r'') => some ((d.plain, lo) :: ds, r'')
      | _, _ => none
    | true, d :: p :: lo :: r' =>
      if 1 ≤ p then
        match Drift.ofInt d, readStretches periods n r' with
        | some d, some (ds, r'') => some ((⟨d, p.toNat - 1⟩, lo) :: ds, r'')
        | _, _ => none
      else none
    | _, _ => none

def readCells : Nat → List Int → Option (List Cell × List Int)
  | 0, r => some ([], r)
  | n + 1, x :: y :: r =>
    match readCells n r with
    | some (cs, r') => some (⟨x, y⟩ :: cs, r')
    | none => none
  | _, _ => none

/-- A rule with the length of its block: 0 for a rule "seam", at least 1 for a crossing. -/
def evQOfInts (ns : Nat) (kind k v q : Int) : Option EvQ :=
  if 0 ≤ k ∧ k.toNat < ns ∧ 0 ≤ q then
    match kind with
    | 0 => if q = 0 then some (EvQ.seam k.toNat v) else none
    | 1 => if q = 0 then none else some (EvQ.fwd k.toNat v q.toNat)
    | 2 => if q = 0 then none else some (EvQ.bwd k.toNat v q.toNat)
    | _ => none
  else none

/-- `n` rules, each given by five numbers: block, kind, stretch, new seam, length. -/
def readRulesQ (ns final : Nat) : Nat → Nat → List Int → Option (List (Nat × EvQ) × List Int)
  | 0, _, r => some ([], r)
  | n + 1, prev, b :: kind :: k :: v :: q :: r =>
    if 0 ≤ b ∧ prev ≤ b.toNat ∧ b.toNat ≤ final then
      match evQOfInts ns kind k v q, readRulesQ ns final n b.toNat r with
      | some ev, some (es, r') => some ((b.toNat, ev) :: es, r')
      | _, _ => none
    else none
  | _, _, _ => none

/-- The end of a line, after the cells: `final drift nrules` and the rules. -/
def readEnd (kind : Int) (ds : List (SDrift × Int)) (cells : List Cell) : List Int → Option (Line × List Int)
  | final :: w :: nrules :: r =>
    if 0 ≤ final ∧ 0 ≤ nrules then
      match Drift.ofInt w with
      | none => none
      | some w =>
        if kind = 0 then
          match readRules ds.length final.toNat nrules.toNat 0 r with
          | some (evs, rest) => some (⟨0, ds, cells, w, final.toNat, false, evs, []⟩, rest)
          | none => none
        else
          match readRulesQ ds.length final.toNat nrules.toNat 0 r with
          | some (evs, rest) => some (⟨kind.toNat, ds, cells, w, final.toNat, true, [], evs⟩, rest)
          | none => none
    else none
  | _ => none

/-- A line: `kind ns stretches ncells cells final drift nrules rules`. -/
def readLine : List Int → Option (Line × List Int)
  | kind :: ns :: r =>
    if (kind = 0 ∨ kind = 1 ∨ kind = 2) ∧ 0 ≤ ns then
      match readStretches (decide (kind = 2)) ns.toNat r with
      | some (ds, ncells :: r1) =>
        if 0 ≤ ncells then
          match readCells ncells.toNat r1 with
          | some (cells, r2) => readEnd kind ds cells r2
          | none => none
        else none
      | _ => none
    else none
  | _ => none

/-- For each of `n` stretches the three numbers `j m q`. -/
def readUses : Nat → List Int → Option (List Use × List Int)
  | 0, r => some ([], r)
  | n + 1, j :: m :: q :: r =>
    if 0 ≤ j ∧ 0 ≤ m ∧ 0 ≤ q then
      match readUses n r with
      | some (us, r') => some ((j.toNat, m.toNat, q.toNat) :: us, r')
      | none => none
    else none
  | _, _ => none

/-! ### The pieces of a certificate

A function that reads a certificate returns the rest of the list and the lines of the leaves that
it has read. It does not ask the checker about these lines: the theorems below have the answers
of the checker as a hypothesis, and `coverBox` asks for them at the end. So a caller that has many
boxes with the same lines can ask the checker once for every line. -/

/-! ### Coverings -/

end LangtonsAnt


