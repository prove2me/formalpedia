-- Prove2me | Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
-- name    : LangtonsAnt_CheckerMany
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:13:11.668647+00:00
-- url     : https://prove2.me/theorems/35f65efe-b465-5afd-a33d-be5dfa18597e
-- title:
--   Langton's ant — CheckerMany definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/CheckerMany.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Executable guard, transparency, and crossing checkers for stacks of multiple stretches.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_CheckerMany`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CheckerMany.lean

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany

/-
A checker for guards of stacks of stretches (`StretchMany.lean`).

`Checker.lean` tests the guards of one stretch and of two stretches. Here the number of stretches
is arbitrary, and two of them may have opposite directions. The function `checkL` reads the
stretches (the drift and the white interval of each, the outermost first), the black cells of the
base state and a guard (the drift of the final highway, the number of the block of the
certificate, and the rules with the numbers of their blocks), and tests every hypothesis of every
rule of `GuardedL`. Soundness (`checkL_sound`): if the function returns `true`, every member of
the family reaches the highway, whatever the numbers of periods of the stretches are.

The tests of the single rules are those of `Checker.lean`, in the form of `Lanes.lean`: for a block of
any length, and for a stretch by several periods at a time (an `SDrift`). What is new are the tests
of the mutual position of the stretches: `transpChk` (transparency), `stackedChk`, `safeChk` and
`sideChk`. Two stretches may be perpendicular, with any numbers of periods; equal, as drifts and in
the number of periods; or opposite, if both are stretches by one period.
-/

namespace LangtonsAnt

/-! ### Stretches, as the checker sees them -/

/-- A stretch for the checker: the drift (with the number of periods that the stretch moves at a
time), the seam and a name. The checker does not know how often the stretch is applied: this is the
value at the name of a function `ν`, over which the soundness theorem quantifies. -/
structure Spec where
  d : SDrift
  s : Int
  id : Nat

/-- The same stretch with another seam. -/
def Spec.withSeam (c : Spec) (t : Int) : Spec := ⟨c.d, t, c.id⟩

/-- The layer of a stretch, if `ν` gives the numbers of periods. -/
def Spec.layer (ν : Nat → Nat) (c : Spec) : Layer := ⟨c.d.lvl, c.s, ν c.id⟩

/-- The stack of a list of stretches. -/
def layers (ν : Nat → Nat) (cs : List Spec) : List Layer := cs.map (Spec.layer ν)

theorem layers_split (ν : Nat → Nat) (bs : List Spec) (a : Spec) (cs : List Spec) :
    layers ν (bs ++ a :: cs) = layers ν bs ++ a.layer ν :: layers ν cs := by
  unfold layers
  rw [List.map_append, List.map_cons]

/-- A test that holds for every stretch of a list gives a property of every layer of its stack. -/
theorem all_layers {q : Spec → Bool} {p : Layer → Prop} (ν : Nat → Nat)
    (h : ∀ c, q c = true → p (c.layer ν)) : ∀ {cs : List Spec}, cs.all q = true → All p (layers ν cs)
  | [], _ => trivial
  | c :: cs, hc => by
    rw [List.all_cons, Bool.and_eq_true] at hc
    exact ⟨h c hc.1, all_layers ν h hc.2⟩

/-! ### The mutual position of two stretches -/

/-- The two drifts are perpendicular. -/
def Drift.perpB (d₁ d₂ : Drift) : Bool := decide (d₁.e1 * d₂.e1 + d₁.e2 * d₂.e2 = 0)

/-- The two drifts are opposite. -/
def Drift.oppB (d₁ d₂ : Drift) : Bool := decide (d₂.e1 = -d₁.e1 ∧ d₂.e2 = -d₁.e2)

/-- Two stretches are perpendicular if their drifts are, whatever their numbers of periods. -/
def SDrift.perpB (a b : SDrift) : Bool := a.d.perpB b.d

/-- Two stretches are opposite if their drifts are and both move by one period at a time. -/
def SDrift.oppB (a b : SDrift) : Bool := a.d.oppB b.d && decide (a.m = 0) && decide (b.m = 0)

/-- The stretch `c` is transparent for the levels `[lo, hi)` of the drift `d`
(`Transp.perp`, `Transp.above`, `Transp.below`). -/
def transpChk (d : SDrift) (lo hi : Int) (c : Spec) : Bool :=
  if d.perpB c.d then true
  else if d = c.d then decide (lo ≤ hi ∧ hi ≤ c.s)
  else d.oppB c.d && decide (lo ≤ hi ∧ -c.s < lo)

/-- `Stacked`: every stretch is transparent, on the four levels under the seam, for the stretches
inside it. -/
def stackedChk : List Spec → Bool
  | [] => true
  | a :: cs => cs.all (transpChk a.d (a.s - 4) a.s) && stackedChk cs

/-- `Safe`: during the block the ant is below the four levels under the seam `s` (below the seam at
the end), or at or above the seam. -/
def safeChk (d : SDrift) (ps : List Cell) (last : Cell) (s : Int) : Bool :=
  (ps.all (fun p => decide (d.lev p < s - 4)) && decide (d.lev last < s)) ||
  (ps.all (fun p => decide (s ≤ d.lev p)) && decide (s ≤ d.lev last))

/-- `Side`: the block is on one side of the seam of the outer stretch `c`, clear of the four levels
under it, and the vector of the crossing, of the stretch `d`, does not lead to the other side. -/
def sideChk (c : Spec) (d : SDrift) (ps : List Cell) (last : Cell) : Bool :=
  if c.d.perpB d then clearChkS c.d ps last c.s
  else if c.d = d then ps.all (fun p => decide (c.s ≤ c.d.lev p)) && decide (c.s ≤ c.d.lev last)
  else c.d.oppB d && (ps.all (fun p => decide (c.d.lev p < c.s - 4)) && decide (c.d.lev last < c.s - 4))

section

variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)

include hb

end

/-! ### The rules -/

/-- The stretch number `k` of a list, with the stretches outside it and those inside it. -/
def pick : Nat → List Spec → Option (List Spec × Spec × List Spec)
  | _, [] => none
  | 0, a :: cs => some ([], a, cs)
  | k + 1, a :: cs =>
    match pick k cs with
    | none => none
    | some (bs, x, rest) => some (a :: bs, x, rest)

/-- The rule "seam" for the stretch `a`, with the stretches `bs` outside it and `inner` inside it:
the test of `Checker.lean`, the transparency of the inner stretches on the levels that the seam
passes and on the four levels under them, and the new list is stacked. -/
def seamOk (b : Block) (bs : List Spec) (a : Spec) (inner : List Spec) (t : Int) : Bool :=
  seamChkS a.d b a.s t &&
  (if a.s ≤ t then inner.all (transpChk a.d (a.s - 4) t) else inner.all (transpChk a.d (t - 4) a.s)) &&
  stackedChk (bs ++ a.withSeam t :: inner)

/-- A forward crossing of the stretch `a` to the new seam `t`. -/
def fwdOk (b : Block) (bs : List Spec) (a : Spec) (inner : List Spec) (t : Int) : Bool :=
  crossFwdChkS a.d b t a.s && inner.all (fun c => safeChk c.d b.ps b.c'.pos c.s) &&
  inner.all (transpChk a.d (t - 4) a.s) && bs.all (fun c => sideChk c a.d b.ps b.c'.pos) &&
  stackedChk (bs ++ a.withSeam t :: inner)

/-- A backward crossing of the stretch `a` to the new seam `t`. -/
def bwdOk (b : Block) (bs : List Spec) (a : Spec) (inner : List Spec) (t : Int) : Bool :=
  crossBwdChkS a.d b a.s t && inner.all (fun c => safeChk c.d b.ps b.c'.pos c.s) &&
  inner.all (transpChk a.d (a.s - 4) t) && bs.all (fun c => sideChk c a.d b.ps b.c'.pos) &&
  stackedChk (bs ++ a.withSeam t :: inner)

section Rules

variable {b : Block} {τ : State} (hb : b.Ok τ) (ν : Nat → Nat) {σ : State} {As₀ : List Layer} {K : Nat}
  {bs : List Spec} {a : Spec} {inner : List Spec} {t : Int}

include hb

end Rules

/-- One rule of the guard: the new list of stretches, if all hypotheses of the rule hold. The
number in the rule is the position of the stretch in the list. -/
def applyEv (b : Block) (cs : List Spec) : Ev → Option (List Spec)
  | Ev.seam k t =>
    match pick k cs with
    | none => none
    | some (bs, a, inner) => if seamOk b bs a inner t then some (bs ++ a.withSeam t :: inner) else none
  | Ev.fwd k t =>
    match pick k cs with
    | none => none
    | some (bs, a, inner) => if fwdOk b bs a inner t then some (bs ++ a.withSeam t :: inner) else none
  | Ev.bwd k t =>
    match pick k cs with
    | none => none
    | some (bs, a, inner) => if bwdOk b bs a inner t then some (bs ++ a.withSeam t :: inner) else none

/-- The rules of one block, in their order. -/
def applyEvsL (b : Block) : List Ev → List Spec → Option (List Spec)
  | [], cs => some cs
  | e :: rest, cs =>
    match applyEv b cs e with
    | none => none
    | some cs' => applyEvsL b rest cs'

/-! ### The loop -/

/-- The test of the certificate: the hypotheses of the Highway Lemma on the half-strip of the
block, which lies on one side of every seam. -/
def finishL (w : Drift) (b : Block) (cs : List Spec) : Bool :=
  let r := stripOf w b.ps
  certChk w b r && cs.all (fun a => belowChkS a.d w r a.s || aboveChkS a.d w r a.s)

/-- The main loop: block after block, up to the block `final` of the certificate. `evs` are the
rules, each with the number of its block. After the rules of a block the ant must keep clear of
every seam during the block. -/
def loopL (w : Drift) (final : Nat) : Nat → Nat → CSt → List Spec → List (Nat × Ev) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, B, c, cs, evs =>
    if B = final then
      let b := mkBlock c
      match applyEvsL b (eventsOf B evs).1 cs with
      | none => false
      | some cs' => finishL w b cs'
    else if (eventsOf B evs).1.isEmpty then
      let r := crun P c
      cs.all (fun a => clearChkS a.d r.2 r.1.pos a.s) && loopL w final fuel (B + 1) r.1 cs (eventsOf B evs).2
    else
      let b := mkBlock c
      match applyEvsL b (eventsOf B evs).1 cs with
      | none => false
      | some cs' =>
        cs'.all (fun a => clearChkS a.d b.ps b.c'.pos a.s) &&
          loopL w final fuel (B + 1) b.c' cs' (eventsOf B evs).2

/-- What the loop establishes: a guard that ends with a certificate on one side of every seam. -/
def GoalL (w : Drift) (ν : Nat → Nat) (σ : State) (As₀ : List Layer) : Prop :=
  ∃ (τ : State) (cs : List Spec) (K : Nat) (r : Strip), GuardedL P σ As₀ τ (layers ν cs) K ∧
    HighwayCert P w.vec (fun z => inStrip w r z = true) τ ∧
    Sided (fun z => inStrip w r z = true) (layers ν cs)

/-! ### Families -/

/-- What a stacked list of stretches does to a cell: every stretch whose seam is at or below the
level of the cell adds its vector (`mvs_cons`). -/
def moveBy (ν : Nat → Nat) : List Spec → Cell → Cell
  | [], z => z
  | a :: cs, z => if a.d.lev z < a.s then moveBy ν cs z else moveBy ν cs z + Cell.nsmul (ν a.id) a.d.vec

/-- The member of a family with the numbers of periods `ν`: every stretch moves the black cells
at or above its first seam by its number of periods. -/
def memberL (ν : Nat → Nat) (cs : List Spec) (cells : List Cell) : State :=
  ofCells (cells.map (moveBy ν cs))

/-- The test of the first seams: every seam is at least 5, and no black cell lies on the four
levels under a seam. -/
def startChk (cs : List Spec) (cells : List Cell) : Bool :=
  cs.all (fun a => decide (5 ≤ a.s) && cells.all (fun z => !decide (a.s - 4 ≤ a.d.lev z ∧ a.d.lev z < a.s)))

/-- The stretches at the start: the drift, with its number of periods, and the lowest level `lo` of
the white interval of each, the outermost first. The first seam is `lo + 4`, and the names are the
positions in the list, counted from `i`. Where a drift is written, as in `(.mm, 1)`, the stretch
moves by one period at a time. -/
def specs0 : Nat → List (SDrift × Int) → List Spec
  | _, [] => []
  | i, x :: rest => ⟨x.1, x.2 + 4, i⟩ :: specs0 (i + 1) rest

/-- The checker for a family with any number of stretches: the stretches, the black cells of the
base state, and a guard: the drift `w` of the final highway, the number `final` of the block of
the certificate, and the rules with the numbers of their blocks. -/
def checkL (ds : List (SDrift × Int)) (cells : List Cell) (w : Drift) (final : Nat) (evs : List (Nat × Ev)) : Bool :=
  startChk (specs0 0 ds) cells && stackedChk (specs0 0 ds) &&
  loopL w final (final + 1) 0 (initC cells) (specs0 0 ds) evs

end LangtonsAnt


