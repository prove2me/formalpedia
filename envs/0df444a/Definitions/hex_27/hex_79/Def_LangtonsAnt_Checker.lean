-- Prove2me | Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
-- name    : LangtonsAnt_Checker
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:45.427824+00:00
-- url     : https://prove2.me/theorems/27798152-fd66-55eb-bf72-a8c342be8072
-- title:
--   Langton's ant — Checker definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Checker.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Executable guard, seam, clearance, and periodicity checkers for single-corridor highway families.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Checker`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

/-
A checker for guards (`proofs/langtons_ant/two_black_cells.md`, Section 4).

The guard program `proofs/langtons_ant/scripts/langton_guard.c` finds, for a base state and one or two stretches, a
guard in the sense of `Stretch.lean`, and can print it: the rules, with their seams, and the
block of the final certificate. This file defines a function that reads such a list and tests
every hypothesis of every rule, and proves: if the function returns `true`, every member of the
family reaches the highway. So the C program does not have to be trusted; what it prints is
checked.

The checker computes with a finite set of black cells (`Std.HashSet`). All statements "for all
cells of a level" are reduced to statements about the black cells of two states: if the black
cells of a level have black translates, and the black cells of the translated level come from
black cells, the two levels agree everywhere.
-/
import Std.Data.HashSet

namespace LangtonsAnt

instance : Hashable Cell := ⟨fun z => mixHash (hash z.x) (hash z.y)⟩

/-! ### The computable ant -/

/-- A state with finitely many black cells. -/
structure CSt where
  black : Std.HashSet Cell
  pos : Cell
  dir : Dir

/-- The state that a computable state stands for. -/
def CSt.abs (c : CSt) : State where
  col := fun z => c.black.contains z
  pos := c.pos
  dir := c.dir

/-- One step. -/
@[inline] def cstep (c : CSt) : CSt :=
  if c.black.contains c.pos then
    ⟨c.black.erase c.pos, c.pos + c.dir.left.vec, c.dir.left⟩
  else
    ⟨c.black.insert c.pos, c.pos + c.dir.right.vec, c.dir.right⟩

/-- `n` steps, without a record. -/
def crunFast : Nat → CSt → CSt
  | 0, c => c
  | n + 1, c => crunFast n (cstep c)

/-- `n` steps, with the list of the cells on which the ant stood before each of them. -/
def crun : Nat → CSt → CSt × List Cell
  | 0, c => (c, [])
  | n + 1, c =>
    let p := c.pos
    let r := crun n (cstep c)
    (r.1, p :: r.2)

/-- The cells of the ant during the first `n` steps of a run. -/
def posList : Nat → State → List Cell
  | 0, _ => []
  | n + 1, σ => σ.pos :: posList n (step σ)

theorem run_succ' : ∀ (n : Nat) (σ : State), run (n + 1) σ = step (run n σ)
  | 0, _ => rfl
  | n + 1, σ => by
    show run (n + 1) (step σ) = step (run n (step σ))
    exact run_succ' n (step σ)

/-! ### Drifts -/

/-- The length of a block. -/
def P : Nat := 104

theorem P_pos : 0 < P := by decide

theorem P_eq : P = 104 := rfl

-- the proofs below never need the value of `P`; this keeps the elaborator from unfolding 104 steps
attribute [irreducible] P

/-- The four drifts, in the order of the note: `(-2,-2)`, `(-2,2)`, `(2,-2)`, `(2,2)`. -/
inductive Drift where
  | mm | mp | pm | pp
deriving DecidableEq, Repr

def Drift.e1 : Drift → Int
  | .mm => -1 | .mp => -1 | .pm => 1 | .pp => 1

def Drift.e2 : Drift → Int
  | .mm => -1 | .mp => 1 | .pm => -1 | .pp => 1

theorem Drift.e1_sign (d : Drift) : d.e1 = 1 ∨ d.e1 = -1 := by cases d <;> simp [Drift.e1]
theorem Drift.e2_sign (d : Drift) : d.e2 = 1 ∨ d.e2 = -1 := by cases d <;> simp [Drift.e2]

/-- The leveling of a drift. -/
def Drift.lvl (d : Drift) : Leveling := Leveling.ofSigns d.e1 d.e2 d.e1_sign d.e2_sign

/-- The level of a cell, as the checker computes it. -/
@[inline] def Drift.lev (d : Drift) (z : Cell) : Int := d.e1 * z.x + d.e2 * z.y

/-- The coordinate across the drift. -/
@[inline] def Drift.tr (d : Drift) (z : Cell) : Int := d.e1 * z.x - d.e2 * z.y

/-- The drift as a vector. -/
@[inline] def Drift.vec (d : Drift) : Cell := ⟨2 * d.e1, 2 * d.e2⟩

theorem Drift.lvl_lev (d : Drift) (z : Cell) : d.lvl.lev z = d.lev z := rfl

theorem Drift.lev_add_vec (d : Drift) (z : Cell) : d.lev (z + d.vec) = d.lev z + 4 := by
  cases d <;> simp [Drift.lev, Drift.vec, Drift.e1, Drift.e2] <;> omega

/-! ### Comparing two colorings on all cells -/

/-- The test behind every "for all cells" of the checker. `blkF` and `blkG` are lists that
contain the black cells of `f` and of `g`. -/
def shiftChk (blkF blkG : List Cell) (f g : Cell → Bool) (v : Cell) (A : Cell → Bool) : Bool :=
  blkF.all (fun z => !A z || g (z + v)) && blkG.all (fun y => !A (y - v) || f (y - v))

/-! ### A block, as the checker sees it -/

/-- The state at the start of a block, the state at its end, the cells of the ant, and lists
that contain the black cells of the two states. -/
structure Block where
  c : CSt
  c' : CSt
  ps : List Cell
  blk : List Cell
  blk' : List Cell

/-- The data of a block describe the block of the state `τ`. -/
structure Block.Ok (b : Block) (τ : State) : Prop where
  start : b.c.abs = τ
  stop : b.c'.abs = run P τ
  ps : b.ps = posList P τ
  blk : ∀ z, τ.col z = true → z ∈ b.blk
  blk' : ∀ z, (run P τ).col z = true → z ∈ b.blk'

/-- The block that starts at the computable state `c`. -/
def mkBlock (c : CSt) : Block :=
  let r := crun P c
  { c := c, c' := r.1, ps := r.2, blk := c.black.toList, blk' := r.1.black.toList }

theorem mem_toList_of_contains (m : Std.HashSet Cell) (z : Cell) (h : m.contains z = true) : z ∈ m.toList :=
  Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr h)

/-! ### The tests of the rules -/

/-- The coloring of the start of the block is periodic on the levels `[lo, hi)`. -/
def periodicChk (d : Drift) (b : Block) (lo hi : Int) : Bool :=
  shiftChk b.blk b.blk (fun z => b.c.black.contains z) (fun z => b.c.black.contains z) d.vec
    (fun z => decide (lo ≤ d.lev z + 4 ∧ d.lev z + 4 < hi))

/-- The rule "seam": the levels between the two seams are periodic and free of the ant. -/
def seamChk (d : Drift) (b : Block) (s s' : Int) : Bool :=
  if s ≤ s' then periodicChk d b s s' && decide (d.lev b.c.pos < s ∨ s' ≤ d.lev b.c.pos)
  else periodicChk d b s' s && decide (d.lev b.c.pos < s' ∨ s ≤ d.lev b.c.pos)

/-- The hypotheses of Lemma 3.4 (a), with the seams `sm < s`. -/
def crossFwdChk (d : Drift) (b : Block) (sm s : Int) : Bool :=
  decide (b.c'.pos = b.c.pos + d.vec) && decide (b.c'.dir = b.c.dir) &&
  b.ps.all (fun p => decide (sm + 4 ≤ d.lev p ∧ d.lev p + 5 ≤ s)) &&
  periodicChk d b sm (sm + 4) &&
  shiftChk b.blk b.blk' (fun z => b.c.black.contains z) (fun z => b.c'.black.contains z) d.vec
    (fun z => decide (sm ≤ d.lev z ∧ d.lev z < s - 4))

/-- The hypotheses of Lemma 3.4 (b), with the seams `s < sp`. -/
def crossBwdChk (d : Drift) (b : Block) (s sp : Int) : Bool :=
  decide (b.c'.pos = b.c.pos - d.vec) && decide (b.c'.dir = b.c.dir) &&
  b.ps.all (fun p => decide (s + 4 ≤ d.lev p ∧ d.lev p + 5 ≤ sp)) &&
  periodicChk d b s (s + 4) &&
  shiftChk b.blk' b.blk (fun z => b.c'.black.contains z) (fun z => b.c.black.contains z) d.vec
    (fun z => decide (s ≤ d.lev z ∧ d.lev z < sp - 4))

/-- During the block the ant keeps clear of the seam `s`: all of `p_0, …, p_104` are below
`s - 4`, or all are at or above `s`. -/
def clearChk (d : Drift) (ps : List Cell) (last : Cell) (s : Int) : Bool :=
  (ps.all (fun p => decide (d.lev p < s - 4)) && decide (d.lev last < s - 4)) ||
  (ps.all (fun p => decide (s ≤ d.lev p)) && decide (s ≤ d.lev last))

/-! ### The certificate -/

/-- A half-strip: the cells whose level (for the drift `w`) is at least `amin` and whose
coordinate across the drift lies in `[bmin, bmax]`. -/
structure Strip where
  amin : Int
  bmin : Int
  bmax : Int

def inStrip (w : Drift) (r : Strip) (z : Cell) : Bool :=
  decide (r.amin ≤ w.lev z ∧ r.bmin ≤ w.tr z ∧ w.tr z ≤ r.bmax)

/-- The smallest half-strip that contains the cells of a list. (Nothing is proved about this
function: the checker tests that the cells of the block are in the strip.) -/
def stripOf (w : Drift) : List Cell → Strip
  | [] => ⟨0, 0, 0⟩
  | p :: ps =>
    ps.foldl (fun r q => ⟨min r.amin (w.lev q), min r.bmin (w.tr q), max r.bmax (w.tr q)⟩)
      ⟨w.lev p, w.tr p, w.tr p⟩

/-- The hypotheses of the Highway Lemma for the block, on the half-strip `r`. -/
def certChk (w : Drift) (b : Block) (r : Strip) : Bool :=
  decide (b.c'.pos = b.c.pos + w.vec) && decide (b.c'.dir = b.c.dir) && b.ps.all (inStrip w r) &&
  shiftChk b.blk b.blk' (fun z => b.c.black.contains z) (fun z => b.c'.black.contains z) w.vec (inStrip w r)

/-- An upper bound for the levels (of the drift `d`) of the cells of a half-strip of the drift
`w`, if there is one. -/
def levUpper (d w : Drift) (r : Strip) : Option Int :=
  if d.e1 * w.e1 = 1 then (if d.e2 * w.e2 = 1 then none else some r.bmax)
  else (if d.e2 * w.e2 = 1 then some (-r.bmin) else some (-r.amin))

/-- A lower bound, if there is one. -/
def levLower (d w : Drift) (r : Strip) : Option Int :=
  if d.e1 * w.e1 = 1 then (if d.e2 * w.e2 = 1 then some r.amin else some r.bmin)
  else (if d.e2 * w.e2 = 1 then some (-r.bmax) else none)

theorem levUpper_sound {d w : Drift} {r : Strip} {u : Int} {z : Cell}
    (hu : levUpper d w r = some u) (hz : inStrip w r z = true) : d.lev z ≤ u := by
  have hz' := of_decide_eq_true hz
  cases d <;> cases w <;>
    simp [levUpper, Drift.lev, Drift.tr, Drift.e1, Drift.e2] at hu hz' ⊢ <;> omega

theorem levLower_sound {d w : Drift} {r : Strip} {l : Int} {z : Cell}
    (hl : levLower d w r = some l) (hz : inStrip w r z = true) : l ≤ d.lev z := by
  have hz' := of_decide_eq_true hz
  cases d <;> cases w <;>
    simp [levLower, Drift.lev, Drift.tr, Drift.e1, Drift.e2] at hl hz' ⊢ <;> omega

/-- The half-strip lies below the seam `s` of a stretch with the drift `d`. -/
def belowChk (d w : Drift) (r : Strip) (s : Int) : Bool :=
  match levUpper d w r with
  | some u => decide (u < s)
  | none => false

/-- The half-strip lies at or above the seam. -/
def aboveChk (d w : Drift) (r : Strip) (s : Int) : Bool :=
  match levLower d w r with
  | some l => decide (s ≤ l)
  | none => false

/-! ### One stretch -/

/-- A rule of a guard as the C program prints it: the number of the stretch and the new seam. -/
inductive Ev where
  | seam (k : Nat) (s : Int)
  | fwd (k : Nat) (s : Int)
  | bwd (k : Nat) (s : Int)
deriving Repr

/-- Apply the rules of one block; the result is the new seam. -/
def applyEvs1 (d : Drift) (b : Block) : List Ev → Int → Option Int
  | [], s => some s
  | Ev.seam _ t :: rest, s => if seamChk d b s t then applyEvs1 d b rest t else none
  | Ev.fwd _ t :: rest, s => if crossFwdChk d b t s then applyEvs1 d b rest t else none
  | Ev.bwd _ t :: rest, s => if crossBwdChk d b s t then applyEvs1 d b rest t else none

/-- The events of the block number `B` at the head of the list, and the rest. -/
def eventsOf (B : Nat) (evs : List (Nat × Ev)) : List Ev × List (Nat × Ev) :=
  ((evs.takeWhile (fun e => e.1 == B)).map (fun e => e.2), evs.dropWhile (fun e => e.1 == B))

/-- The main loop for one stretch: block after block, up to the block `final` of the
certificate. `evs` are the rules, each with the number of its block. -/
def loop1 (d w : Drift) (final : Nat) : Nat → Nat → CSt → Int → List (Nat × Ev) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, B, c, s, evs =>
    if B = final then
      let b := mkBlock c
      match applyEvs1 d b (eventsOf B evs).1 s with
      | none => false
      | some s' =>
        let r := stripOf w b.ps
        certChk w b r && (belowChk d w r s' || aboveChk d w r s')
    else if (eventsOf B evs).1.isEmpty then
      let r := crun P c
      clearChk d r.2 r.1.pos s && loop1 d w final fuel (B + 1) r.1 s (eventsOf B evs).2
    else
      let b := mkBlock c
      match applyEvs1 d b (eventsOf B evs).1 s with
      | none => false
      | some s' => clearChk d b.ps b.c'.pos s' && loop1 d w final fuel (B + 1) b.c' s' (eventsOf B evs).2

/-- What the loop establishes: a guard that ends with a certificate on one side of the seam. -/
def Goal1 (d w : Drift) (σ : State) (s₀ : Int) : Prop :=
  ∃ (τ : State) (s' : Int) (m : Nat) (r : Strip), Guarded d.lvl P σ s₀ τ s' m ∧
    HighwayCert P w.vec (fun z => inStrip w r z = true) τ ∧
    ((∀ z, inStrip w r z = true → d.lvl.lev z < s') ∨ (∀ z, inStrip w r z = true → s' ≤ d.lvl.lev z))

/-! ### Families -/

/-- The state with the black cells of a list, the ant at the origin heading north. -/
def ofCells (cells : List Cell) : State where
  col := fun z => decide (z ∈ cells)
  pos := ⟨0, 0⟩
  dir := Dir.N

/-- The same state, for the checker. -/
def initC (cells : List Cell) : CSt := ⟨Std.HashSet.ofList cells, ⟨0, 0⟩, Dir.N⟩

/-- A state reaches the highway with the drift `w`. -/
def ReachesHighway (w : Drift) (σ : State) : Prop :=
  ∃ K, ∀ j, (run (K + j + P) σ).pos = (run (K + j) σ).pos + w.vec

/-- The member `n` of a family with one stretch: the black cells at or above the seam are moved
by `n` periods. -/
def member1 (d : Drift) (seam : Int) (cells : List Cell) (n : Nat) : State :=
  ofCells (cells.map (moveCell d.lvl seam n))

/-- The checker for a family with one stretch: the direction `d`, the lowest level `lo` of the
white interval (the first seam is `lo + 4`), the black cells, and what the C program prints for
its guard: the drift `w` of the final highway, the number `final` of the block of the
certificate, and the rules with the numbers of their blocks. -/
def check1 (d : Drift) (lo : Int) (cells : List Cell) (w : Drift) (final : Nat) (evs : List (Nat × Ev)) : Bool :=
  decide (1 ≤ lo) && cells.all (fun z => !decide (lo ≤ d.lev z ∧ d.lev z < lo + 4)) &&
  loop1 d w final (final + 1) 0 (initC cells) (lo + 4) evs

/-! ### No stretch: a single state -/

/-- The checker for a single state: run it to the block `final` and test the certificate. -/
def check0 (cells : List Cell) (w : Drift) (final : Nat) : Bool :=
  let b := mkBlock (crunFast (P * final) (initC cells))
  certChk w b (stripOf w b.ps)

/-! ### Two stretches -/

/-- Apply the rules of one block, for two perpendicular stretches. A crossing of one stretch
needs the ant clear of the seam of the other. -/
def applyEvsPerp (d1 d2 : Drift) (b : Block) : List Ev → Int → Int → Option (Int × Int)
  | [], a, bb => some (a, bb)
  | Ev.seam k t :: rest, a, bb =>
    if k = 0 then (if seamChk d1 b a t then applyEvsPerp d1 d2 b rest t bb else none)
    else (if seamChk d2 b bb t then applyEvsPerp d1 d2 b rest a t else none)
  | Ev.fwd k t :: rest, a, bb =>
    if k = 0 then
      (if crossFwdChk d1 b t a && clearChk d2 b.ps b.c'.pos bb then applyEvsPerp d1 d2 b rest t bb else none)
    else
      (if crossFwdChk d2 b t bb && clearChk d1 b.ps b.c'.pos a then applyEvsPerp d1 d2 b rest a t else none)
  | Ev.bwd k t :: rest, a, bb =>
    if k = 0 then
      (if crossBwdChk d1 b a t && clearChk d2 b.ps b.c'.pos bb then applyEvsPerp d1 d2 b rest t bb else none)
    else
      (if crossBwdChk d2 b bb t && clearChk d1 b.ps b.c'.pos a then applyEvsPerp d1 d2 b rest a t else none)

/-- Apply the rules of one block, for two stretches with the same drift. The seam of the first
stays at or below the seam of the second. -/
def applyEvsPar (d : Drift) (b : Block) : List Ev → Int → Int → Option (Int × Int)
  | [], a, bb => some (a, bb)
  | Ev.seam k t :: rest, a, bb =>
    if k = 0 then (if seamChk d b a t && decide (t ≤ bb) then applyEvsPar d b rest t bb else none)
    else (if seamChk d b bb t && decide (a ≤ t) then applyEvsPar d b rest a t else none)
  | Ev.fwd k t :: rest, a, bb =>
    if k = 0 then (if crossFwdChk d b t a then applyEvsPar d b rest t bb else none)
    else (if crossFwdChk d b t bb && decide (a ≤ t) then applyEvsPar d b rest a t else none)
  | Ev.bwd k t :: rest, a, bb =>
    if k = 0 then (if crossBwdChk d b a t && decide (t ≤ bb) then applyEvsPar d b rest t bb else none)
    else (if crossBwdChk d b bb t then applyEvsPar d b rest a t else none)

/-- The test of the certificate and of its side, for two stretches. -/
def finish2 (d1 d2 w : Drift) (b : Block) (a bb : Int) : Bool :=
  let r := stripOf w b.ps
  certChk w b r && (belowChk d1 w r a || aboveChk d1 w r a) && (belowChk d2 w r bb || aboveChk d2 w r bb)

/-- The main loop for two perpendicular stretches. -/
def loopPerp (d1 d2 w : Drift) (final : Nat) : Nat → Nat → CSt → Int → Int → List (Nat × Ev) → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, B, c, a, bb, evs =>
    if B = final then
      let b := mkBlock c
      match applyEvsPerp d1 d2 b (eventsOf B evs).1 a bb with
      | none => false
      | some t => finish2 d1 d2 w b t.1 t.2
    else if (eventsOf B evs).1.isEmpty then
      let r := crun P c
      clearChk d1 r.2 r.1.pos a && clearChk d2 r.2 r.1.pos bb &&
        loopPerp d1 d2 w final fuel (B + 1) r.1 a bb (eventsOf B evs).2
    else
      let b := mkBlock c
      match applyEvsPerp d1 d2 b (eventsOf B evs).1 a bb with
      | none => false
      | some t =>
        clearChk d1 b.ps b.c'.pos t.1 && clearChk d2 b.ps b.c'.pos t.2 &&
          loopPerp d1 d2 w final fuel (B + 1) b.c' t.1 t.2 (eventsOf B evs).2

def GoalPerp (d1 d2 w : Drift) (σ : State) (s₁ s₂ : Int) : Prop :=
  ∃ (τ : State) (a bb : Int) (m₁ m₂ : Nat) (r : Strip), GuardedPerp d1.lvl d2.lvl P σ s₁ s₂ τ a bb m₁ m₂ ∧
    HighwayCert P w.vec (fun z => inStrip w r z = true) τ ∧
    ((∀ z, inStrip w r z = true → d1.lvl.lev z < a) ∨ (∀ z, inStrip w r z = true → a ≤ d1.lvl.lev z)) ∧
    ((∀ z, inStrip w r z = true → d2.lvl.lev z < bb) ∨ (∀ z, inStrip w r z = true → bb ≤ d2.lvl.lev z))

/-- The main loop for two stretches with the same drift. -/
def loopPar (d w : Drift) (final : Nat) : Nat → Nat → CSt → Int → Int → List (Nat × Ev) → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, B, c, a, bb, evs =>
    if B = final then
      let b := mkBlock c
      match applyEvsPar d b (eventsOf B evs).1 a bb with
      | none => false
      | some t => finish2 d d w b t.1 t.2
    else if (eventsOf B evs).1.isEmpty then
      let r := crun P c
      clearChk d r.2 r.1.pos a && clearChk d r.2 r.1.pos bb &&
        loopPar d w final fuel (B + 1) r.1 a bb (eventsOf B evs).2
    else
      let b := mkBlock c
      match applyEvsPar d b (eventsOf B evs).1 a bb with
      | none => false
      | some t =>
        clearChk d b.ps b.c'.pos t.1 && clearChk d b.ps b.c'.pos t.2 &&
          loopPar d w final fuel (B + 1) b.c' t.1 t.2 (eventsOf B evs).2

def GoalPar (d w : Drift) (σ : State) (s₁ s₂ : Int) : Prop :=
  ∃ (τ : State) (a bb : Int) (m₁ m₂ : Nat) (r : Strip), GuardedPar d.lvl P σ s₁ s₂ τ a bb m₁ m₂ ∧
    HighwayCert P w.vec (fun z => inStrip w r z = true) τ ∧
    ((∀ z, inStrip w r z = true → d.lvl.lev z < a) ∨ (∀ z, inStrip w r z = true → a ≤ d.lvl.lev z)) ∧
    ((∀ z, inStrip w r z = true → d.lvl.lev z < bb) ∨ (∀ z, inStrip w r z = true → bb ≤ d.lvl.lev z))

/-- The member `(n1, n2)` of a family with two stretches: the second stretch moves the cells at
or above its seam by `n2` periods, then the first stretch moves the cells at or above its seam
by `n1` periods. By `moveCell_perp` and `moveCell_par` each cell is moved by `n1` periods of the
first drift if it is at or above the first seam, and by `n2` periods of the second drift if it
is at or above the second seam. -/
def member2 (d1 : Drift) (s1 : Int) (d2 : Drift) (s2 : Int) (cells : List Cell) (n1 n2 : Nat) : State :=
  ofCells (cells.map (fun z => moveCell d1.lvl s1 n1 (moveCell d2.lvl s2 n2 z)))

/-- The checker for a family with two stretches. The drifts must be equal or perpendicular; if
they are equal the first seam of the first stretch is at or below that of the second. -/
def check2 (d1 : Drift) (lo1 : Int) (d2 : Drift) (lo2 : Int) (cells : List Cell) (w : Drift) (final : Nat)
    (evs : List (Nat × Ev)) : Bool :=
  decide (1 ≤ lo1) && decide (1 ≤ lo2) &&
  cells.all (fun z => !decide (lo1 ≤ d1.lev z ∧ d1.lev z < lo1 + 4)) &&
  cells.all (fun z => !decide (lo2 ≤ d2.lev z ∧ d2.lev z < lo2 + 4)) &&
  (if d1 = d2 then
    decide (lo1 ≤ lo2) && loopPar d1 w final (final + 1) 0 (initC cells) (lo1 + 4) (lo2 + 4) evs
  else
    decide (d1.e1 * d2.e1 + d1.e2 * d2.e2 = 0) &&
      loopPerp d1 d2 w final (final + 1) 0 (initC cells) (lo1 + 4) (lo2 + 4) evs)

end LangtonsAnt


