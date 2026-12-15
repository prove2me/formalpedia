-- Prove2me | Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
-- name    : LangtonsAnt_CoverFamilies
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:13:11.286772+00:00
-- url     : https://prove2.me/theorems/bef1f18e-1a6a-5a10-9948-531096da24b8
-- title:
--   Langton's ant — CoverFamilies definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/CoverFamilies.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Parametric families of states with guards and sound family-level highway covering certificates.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_CoverFamilies`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverFamilies.lean

import Definitions.hex_dd.hex_db.Def_LangtonsAnt_Timed
import Definitions.hex_6f.hex_38.Def_LangtonsAnt_Reduce

/-
Single states and families of states with two black cells
(`proofs/langtons_ant/two_black_cells.md`, Sections 6.2 and 6.3).

* `findHighway` runs a state block after block until a certificate of the Highway Lemma
  appears, and returns the first block at which it holds. `findSparse` does the same with
  fewer tests; `single cells = true` implies that the state with these black cells reaches the
  highway (`single_sound`). No certificate from outside is needed.
* A `Fam` is a family of states with two black cells and two parameters `a, b ≥ 0`: each cell is
  moved by `a` periods of a first drift and by `b` periods of a second drift, or not, as four
  flags say. These are the families of Section 6.2.
* `cover1a`, `cover1b`, `cover2` cover a family as in Section 6.3: a base point at the distance
  `δ` above the lower bounds is settled by the checker of `Checker.lean` (`check1`, `check2`),
  which gives all points at or above the base point; the slabs below it are families with one
  parameter less, and a family without parameters is a single state. The numbers `δ` and the
  guards are read from a list of integers, which comes from outside and is not trusted:
  whatever the list is, if the function returns a value, every member of the family reaches
  the highway (`cover1a_sound`, `cover1b_sound`, `cover2_sound`, `coverList_sound`).
-/

namespace LangtonsAnt

/-! ### Lists -/

/-- A list of cells without repetitions (in the order of a hash set). -/
def dedup (l : List Cell) : List Cell := (Std.HashSet.ofList l).toList

theorem mem_dedup {l : List Cell} {x : Cell} (h : x ∈ l) : x ∈ dedup l := by
  apply mem_toList_of_contains
  rw [Std.HashSet.contains_ofList]
  exact List.contains_iff_mem.mpr h

/-! ### Single states -/

/-- The number of blocks after which the search for a certificate gives up. -/
def FUEL : Nat := 6000

/-- The drift by which a block has moved the ant, if it has the old heading. -/
def driftOfMove (c c' : CSt) : Option Drift :=
  if c'.dir = c.dir then
    if c'.pos = c.pos + Drift.mm.vec then some .mm
    else if c'.pos = c.pos + Drift.mp.vec then some .mp
    else if c'.pos = c.pos + Drift.pm.vec then some .pm
    else if c'.pos = c.pos + Drift.pp.vec then some .pp
    else none
  else none

/-- The certificate of the Highway Lemma for the block that starts at `c`, on the smallest
half-strip that contains the cells of the block. -/
def certHere (c : CSt) (w : Drift) : Bool :=
  certChk w (mkBlock c) (stripOf w (mkBlock c).ps)

/-- Run block after block. When a block moves the ant by a drift with the old heading, and the
block before it did the same, test the certificate. The result is the number of the block of
the certificate and the drift. -/
def findHighway : Nat → Nat → CSt → Option Drift → Option (Nat × Drift)
  | 0, _, _, _ => none
  | fuel + 1, B, c, prev =>
    match driftOfMove c (crunFast P c) with
    | none => findHighway fuel (B + 1) (crunFast P c) none
    | some w =>
      if (decide (prev = some w) && certHere c w) = true then some (B, w)
      else findHighway fuel (B + 1) (crunFast P c) (some w)

/-- When the search for the highway of a single state tests the certificate: after 2, 4, 8, …
consecutive blocks with the same drift. Any schedule would do. This one keeps the number of
tests small while the ant runs along a highway that is not its last one, and on the last one a
test comes at most a factor two later than the first block at which the certificate holds. -/
def testNow (streak : Nat) : Bool :=
  decide (2 ≤ streak) && (streak &&& (streak - 1) == 0)

/-- The drift by which a block has moved the ant, from the cell and the heading at its start. -/
def driftFrom (p : Cell) (d : Dir) (c' : CSt) : Option Drift :=
  if c'.dir = d then
    if c'.pos = p + Drift.mm.vec then some .mm
    else if c'.pos = p + Drift.mp.vec then some .mp
    else if c'.pos = p + Drift.pm.vec then some .pm
    else if c'.pos = p + Drift.pp.vec then some .pp
    else none
  else none

/-- The search for the highway of a single state: as `findHighway`, but the certificate is
tested only when `testNow` says so. `streak` is the number of consecutive blocks before the
present one that had the drift `prev`. The result is the drift.

(The two branches run the same block. In the second one the state at the start of the block is
not needed afterwards, so that the compiled program can update the set of black cells in
place; this is the branch that is taken almost always.) -/
def findSparse : Nat → CSt → Option Drift → Nat → Option Drift
  | 0, _, _, _ => none
  | fuel + 1, c, prev, streak =>
    if (prev.isSome && testNow (streak + 1)) = true then
      match driftFrom c.pos c.dir (mkBlock c).c' with
      | none => findSparse fuel (mkBlock c).c' none 0
      | some w =>
        if (decide (prev = some w) && certChk w (mkBlock c) (stripOf w (mkBlock c).ps)) = true then some w
        else findSparse fuel (mkBlock c).c' (some w) (if prev = some w then streak + 1 else 1)
    else
      match driftFrom c.pos c.dir (crunFast P c) with
      | none => findSparse fuel (crunFast P c) none 0
      | some w => findSparse fuel (crunFast P c) (some w) (if prev = some w then streak + 1 else 1)

/-- A single state: search for its highway. -/
def single (cells : List Cell) : Bool := (findSparse FUEL (initC cells) none 0).isSome

/-! ### Moving a cell -/

/-- Move the cell by `n` periods of the drift, if the flag is set. -/
def mv (f : Bool) (n : Nat) (d : Drift) (z : Cell) : Cell :=
  if f = true then z + Cell.nsmul n d.vec else z

/-! ### Families -/

/-- A family of states with two black cells and two parameters `a, b ≥ 0`. The cell `z1` is
moved by `a` periods of `d1` if `m11` is set and by `b` periods of `d2` if `m12` is set; the
cell `z2` likewise, with the flags `m21` and `m22`. -/
structure Fam where
  z1 : Cell
  z2 : Cell
  d1 : Drift
  d2 : Drift
  m11 : Bool
  m12 : Bool
  m21 : Bool
  m22 : Bool

def Fam.c1 (F : Fam) (a b : Nat) : Cell := mv F.m12 b F.d2 (mv F.m11 a F.d1 F.z1)

def Fam.c2 (F : Fam) (a b : Nat) : Cell := mv F.m22 b F.d2 (mv F.m21 a F.d1 F.z2)

/-- The black cells of the member `(a, b)`. -/
def Fam.at (F : Fam) (a b : Nat) : List Cell := [F.c1 a b, F.c2 a b]

/-! ### Reading a guard -/

def Drift.ofInt : Int → Option Drift
  | 0 => some .mm
  | 1 => some .mp
  | 2 => some .pm
  | 3 => some .pp
  | _ => none

/-- A rule: its kind (0 seam, 1 forward crossing, 2 backward crossing), the number of its stretch,
which must be one of the `ns` stretches, and its new seam. -/
def evOfInts (ns : Nat) (kind k v : Int) : Option Ev :=
  if 0 ≤ k ∧ k.toNat < ns then
    match kind with
    | 0 => some (Ev.seam k.toNat v)
    | 1 => some (Ev.fwd k.toNat v)
    | 2 => some (Ev.bwd k.toNat v)
    | _ => none
  else none

/-- `n` rules, each given by four numbers: block, kind, stretch, new seam. The numbers of the
blocks must not decrease, starting from `prev`, and must not exceed `final`. -/
def readRules (ns final : Nat) : Nat → Nat → List Int → Option (List (Nat × Ev) × List Int)
  | 0, _, r => some ([], r)
  | n + 1, prev, b :: kind :: k :: v :: r =>
    if 0 ≤ b ∧ prev ≤ b.toNat ∧ b.toNat ≤ final then
      match evOfInts ns kind k v, readRules ns final n b.toNat r with
      | some ev, some (es, r') => some ((b.toNat, ev) :: es, r')
      | _, _ => none
    else none
  | _, _, _ => none

/-- A guard for `ns` stretches: `final drift nrules (block kind k seam)^nrules`. The result is the
block of the certificate, the drift, the rules, and the rest of the list. The reading is
strict: no number may be negative where a count, a block or a stretch is meant, every rule must
name one of the stretches, and the blocks of the rules must be in order and not after the
certificate. (Nothing is proved about this function, and nothing has to be: the functions that
use it are sound whatever it returns.) -/
def readGuard (ns : Nat) : List Int → Option (Nat × Drift × List (Nat × Ev) × List Int)
  | final :: w :: nrules :: r =>
    if 0 ≤ final ∧ 0 ≤ nrules then
      match Drift.ofInt w, readRules ns final.toNat nrules.toNat 0 r with
      | some w, some (evs, rest) => some (final.toNat, w, evs, rest)
      | _, _ => none
    else none
  | _ => none

/-- The list of numbers has been used up. -/
def usedUp : Option (List Int) → Bool
  | some [] => true
  | _ => false

/-! ### Covering a family -/

/-- The lowest level of the white interval of a stretch: one more than the highest level of the
origin and of the cells that the stretch does not move. -/
def loOf (d : Drift) (c1 : Cell) (f1 : Bool) (c2 : Cell) (f2 : Bool) : Int :=
  1 + max 0 (max (if f1 = true then 0 else d.lev c1) (if f2 = true then 0 else d.lev c2))

/-- The cells that the stretch is meant to move are those at or above its first seam. -/
def flagsOK (d : Drift) (lo : Int) (c1 : Cell) (f1 : Bool) (c2 : Cell) (f2 : Bool) : Bool :=
  decide (f1 = decide (lo + 4 ≤ d.lev c1)) && decide (f2 = decide (lo + 4 ≤ d.lev c2))

/-- The first parameter is free, from `la` on; the second is `b`. The list gives `δ` and a guard
for the base point `la + δ`; the points below it are single states. The distance must not be
negative. -/
def cover1a (F : Fam) (la b : Nat) : List Int → Option (List Int)
  | [] => none
  | delta :: toks =>
    match readGuard 1 toks with
    | none => none
    | some (final, w, evs, rest) =>
      if (decide (0 ≤ delta) && flagsOK F.d1 (loOf F.d1 (F.c1 (la + delta.toNat) b) F.m11 (F.c2 (la + delta.toNat) b) F.m21)
            (F.c1 (la + delta.toNat) b) F.m11 (F.c2 (la + delta.toNat) b) F.m21 &&
          check1 F.d1 (loOf F.d1 (F.c1 (la + delta.toNat) b) F.m11 (F.c2 (la + delta.toNat) b) F.m21)
            (F.at (la + delta.toNat) b) w final evs &&
          (List.range delta.toNat).all (fun i => single (F.at (la + i) b))) = true
      then some rest else none

/-- The second parameter is free, from `lb` on; the first is `a`. -/
def cover1b (F : Fam) (a lb : Nat) : List Int → Option (List Int)
  | [] => none
  | delta :: toks =>
    match readGuard 1 toks with
    | none => none
    | some (final, w, evs, rest) =>
      if (decide (0 ≤ delta) && flagsOK F.d2 (loOf F.d2 (F.c1 a (lb + delta.toNat)) F.m12 (F.c2 a (lb + delta.toNat)) F.m22)
            (F.c1 a (lb + delta.toNat)) F.m12 (F.c2 a (lb + delta.toNat)) F.m22 &&
          check1 F.d2 (loOf F.d2 (F.c1 a (lb + delta.toNat)) F.m12 (F.c2 a (lb + delta.toNat)) F.m22)
            (F.at a (lb + delta.toNat)) w final evs &&
          (List.range delta.toNat).all (fun i => single (F.at a (lb + i)))) = true
      then some rest else none

/-- The slabs `a = la, …, la + cnt - 1` of a family with two parameters; in each of them the
second parameter is free, from `lb` on. -/
def slabsB (F : Fam) (lb : Nat) : Nat → Nat → List Int → Option (List Int)
  | 0, _, toks => some toks
  | cnt + 1, la, toks =>
    match cover1b F la lb toks with
    | none => none
    | some toks' => slabsB F lb cnt (la + 1) toks'

/-- The slabs `b = lb, …, lb + cnt - 1`; in each of them the first parameter is free, from `la`
on. -/
def slabsA (F : Fam) (la : Nat) : Nat → Nat → List Int → Option (List Int)
  | 0, _, toks => some toks
  | cnt + 1, lb, toks =>
    match cover1a F la lb toks with
    | none => none
    | some toks' => slabsA F la cnt (lb + 1) toks'

/-- Both parameters are free, from `la` and from `lb` on. The list gives `δ` and a guard for the
base point `(la + δ, lb + δ)`, and then what the slabs need: first the slabs `a = la, …`, then
the slabs `b = lb, …` with `a ≥ la + δ`. -/
def cover2 (F : Fam) (la lb : Nat) : List Int → Option (List Int)
  | [] => none
  | delta :: toks =>
    match readGuard 2 toks with
    | none => none
    | some (final, w, evs, rest) =>
      if (decide (0 ≤ delta) && flagsOK F.d1 (loOf F.d1 (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m11
              (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m21)
            (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m11
            (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m21 &&
          flagsOK F.d2 (loOf F.d2 (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m12
              (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m22)
            (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m12
            (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m22 &&
          check2 F.d1 (loOf F.d1 (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m11
              (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m21)
            F.d2 (loOf F.d2 (F.c1 (la + delta.toNat) (lb + delta.toNat)) F.m12
              (F.c2 (la + delta.toNat) (lb + delta.toNat)) F.m22)
            (F.at (la + delta.toNat) (lb + delta.toNat)) w final evs) = true
      then
        match slabsB F lb delta.toNat la rest with
        | none => none
        | some rest' => slabsA F (la + delta.toNat) delta.toNat lb rest'
      else none

/-! ### A list of families -/

/-- A family is covered: all members with `b = 0` (one parameter), or all members. -/
def Covered (F : Fam) : Bool → Prop
  | true => ∀ a b, Good (F.at a b)
  | false => ∀ a, Good (F.at a 0)

def coverRoot (F : Fam) (two : Bool) (toks : List Int) : Option (List Int) :=
  if two = true then cover2 F 0 0 toks else cover1a F 0 0 toks

/-- Cover the families of a list, one after the other, with one list of numbers. -/
def coverList : List (Fam × Bool) → List Int → Option (List Int)
  | [], toks => some toks
  | (F, two) :: rest, toks =>
    match coverRoot F two toks with
    | none => none
    | some toks' => coverList rest toks'

end LangtonsAnt


