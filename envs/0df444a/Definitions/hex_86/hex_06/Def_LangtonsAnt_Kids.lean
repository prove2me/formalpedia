-- Prove2me | Definitions.hex_86.hex_06.Def_LangtonsAnt_Kids
-- name    : LangtonsAnt_Kids
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:14:55.479464+00:00
-- url     : https://prove2.me/theorems/8606a709-60dc-53b2-ac04-b0152e2ea284
-- title:
--   Langton's ant — Kids definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Kids.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Child-state enumeration behind one- and two-black-cell guarded families.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Kids`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Kids.lean

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam

/-
The states with one more cell behind a family with a guard.

A box that is the family of a line (`leafFits` of `CoverBox.lean`) is a leaf of a covering. If the
covering is to go one cell deeper, the leaf needs its *kids*: boxes that contain every state that
arises from a member of the family by one more contact. `leafKids` computes them:

* the cells of the line are matched with the cells of the box, whose first cell is the cell that
  was met last (`matchCells`);
* the time `tb` at which the ant of the base state first stands on that cell is found by a run,
  and `chainLists` gives the cells of the ant of every member before and after the corresponding
  time `T(ν)` of its own run;
* a test makes sure that the ant of no member stands on the last cell before the time `T(ν)`
  (`noMeet`, for every entry before that time), and that it does stand on it at that time (the
  stretches that move the cell are those of the start). So `T(ν)` is the time of the contact;
* every entry after that time gives a box with one more cell and one more parameter
  (`KidsParam.lean`). An entry of a step is left out if the same cell with the same stretches is
  an entry of a step before the contact: the ant of every member has been there. Of the entries
  of the final highway only the hindmost of every class are taken, and of their families the
  first members on which the ant has stood before the contact are left out.

`leafKids_sound`: if every kid is closed to the depth `r`, every member of the box whose ant
meets its first cell for the first time at some time is closed to the depth `r + 1`.
-/

namespace LangtonsAnt

/-! ### Sets of keys -/

instance : Hashable Drift := ⟨fun d => match d with | .mm => 0 | .mp => 1 | .pm => 2 | .pp => 3⟩

instance : Hashable SDrift := ⟨fun a => mixHash (hash a.d) (hash a.m)⟩

/-- A list of boxes without repetitions (in the order of a hash set). -/
def dedupB (l : List Box) : List Box := (Std.HashSet.ofList l).toList

/-- The cells of steps, each with the stretches that move it. -/
abbrev Seen := Std.HashSet (Cell × List (Nat × SDrift))

/-- The entries of the steps before the contact, as a set. -/
def beforeSet (steps : List Entry) : Seen :=
  Std.HashSet.ofList ((steps.filter (fun e => e.outer.isEmpty)).map (fun e => (e.cell, e.inner)))

/-! ### The kids of an entry -/

/-- The first members of the family of an entry on which the ant has stood before the contact:
their number, up to `fuel` more than `k`. -/
def lead (before : Seen) (e : Entry) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
    if before.contains (e.cell + Cell.nsmul k e.dir.vec, e.inner) then lead before e fuel (k + 1) else k

/-- The number of the first members of the family of an entry of the final highway that are
left out. -/
def leadOf (before : Seen) (e : Entry) : Nat := if e.outer.isEmpty then lead before e 64 0 else 0

/-- The box of the states with the cell of the entry, or `none` if the ant of every member has
stood on that cell before the contact, or if the cell is one of the cells of the state. `par` are
the cells of the state, as cells of a box with `ns` parameters. -/
def kidOf (ns : Nat) (before : Seen) (par : Box) (e : Entry) : Option Box :=
  match e.range with
  | .point =>
    if (e.outer.isEmpty && before.contains (e.cell, e.inner)) ||
        (par.map (parCell e.split)).contains (kidCell ns e) then none
    else some (kidCell ns e :: par.map (parCell e.split))
  | .all => some (boxSub ns (leadOf before e) 1 (kidCell ns e :: par.map (parCell e.split)))
  | _ => some (kidCell ns e :: par.map (parCell e.split))

/-! ### The entries of the final highway -/

def isAll (e : Entry) : Bool :=
  match e.range with
  | .all => true
  | _ => false

/-- The entry `e` is the entry `e'`, moved by `m` periods of its direction. -/
def hwShift (e' e : Entry) (m : Nat) : Bool :=
  decide (e.cell = e'.cell + Cell.nsmul m e'.dir.vec) && decide (e.inner = e'.inner) &&
  decide (e.dir = e'.dir) && e.outer.isEmpty && e'.outer.isEmpty && isAll e'

/-- No entry of the list lies 1 to 12 periods behind the entry. -/
def hwRear (hw : List Entry) (e : Entry) : Bool :=
  !(hw.any (fun e' => (List.range 12).any (fun m => hwShift e' e (m + 1))))

/-- The hindmost entries of the final highway. -/
def hwKept (post : List Entry) : List Entry :=
  (post.filter isAll).filter (hwRear (post.filter isAll))

/-- Every entry of the final highway is one of the hindmost entries, moved by 0 to 40 periods. -/
def hwCovered (post : List Entry) : Bool :=
  (post.filter isAll).all (fun e => (hwKept post).any (fun e' => (List.range 41).any (fun m => hwShift e' e m)))

/-- The boxes of the entries: those of the entries that are not of the final highway, and those
of the hindmost entries of the final highway. -/
def kidsOf (ns : Nat) (before : Seen) (par : Box) (post : List Entry) : List Box :=
  (post.filter (fun e => !isAll e)).filterMap (kidOf ns before par) ++
    (hwKept post).filterMap (kidOf ns before par)

/-! ### The cells of the line and the cells of the box -/

/-- The cells of the line that the cells of the box are, in the order of the box. -/
def matchCells (k : Nat) (us : List Use) (cs : List Spec) (cells : List Cell) : Box → Option (List Cell)
  | [] => some []
  | bc :: B =>
    match cells.find? (fun z => decide ((lbase us cs z, lvec k us cs z) = bc)) with
    | none => none
    | some z =>
      match matchCells k us cs cells B with
      | none => none
      | some zs => some (z :: zs)

/-- The first time, from the time `t` on and within `fuel` steps, at which the ant stands on `z`. -/
def firstAt (z : Cell) : Nat → Nat → CSt → Option Nat
  | 0, _, _ => none
  | fuel + 1, t, c => if c.pos = z then some t else firstAt z fuel (t + 1) (cstep c)

/-! ### The kids of a leaf -/

/-- The rules of a line, with the lengths of the blocks of their crossings. -/
def Line.rulesQ (l : Line) : List (Nat × EvQ) :=
  if l.timed then l.rules else l.plain.map (fun e => (e.1, e.2.toQ))

/-- The tests and the kids, from the cells of the line in the order of the box and the lists. -/
def leafKidsOf (ns : Nat) (cs0 : List Spec) (zs : List Cell) (CL : ChainL) : Option (List Box) :=
  match zs with
  | [] => none
  | b :: _ =>
    if zs.all (fun z => idsBelow ns (movedOf cs0 z)) &&
        (CL.steps ++ CL.cross).all (Entry.idsOk ns) && CL.post.all (Entry.idsOk ns) &&
        decide (movedOf CL.specs b = movedOf cs0 b) &&
        (CL.steps ++ CL.cross).all (fun e => noMeet (kidCell ns e) (parCell e.split (lineCell ns cs0 b))) &&
        hwCovered CL.post
    then some (dedupB (kidsOf ns (beforeSet CL.steps) (zs.map (lineCell ns cs0)) CL.post))
    else none

/-- The kids of a box that is the family of a line. -/
def leafKids (k : Nat) (B : Box) (l : Line) (us : List Use) : Option (List Box) :=
  match matchCells k us (specs0 0 l.ds) l.cells B with
  | none => none
  | some zs =>
    match zs.head? with
    | none => none
    | some b =>
      match firstAt b (P * (l.final + 1)) 0 (initC l.cells) with
      | none => none
      | some tb =>
        match chainLists l.ds l.cells l.w l.final l.rulesQ tb with
        | none => none
        | some CL => leafKidsOf l.ds.length (specs0 0 l.ds) zs CL

end LangtonsAnt


