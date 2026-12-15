-- Prove2me | Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
-- name    : LangtonsAnt_Lanes
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:57.450519+00:00
-- url     : https://prove2.me/theorems/ffe99f63-ccf7-5f32-96a7-eab5efb6b3da
-- title:
--   Langton's ant — Lanes definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Lanes.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** General block lengths, scaled diagonal drifts (`SDrift`), and multi-period returning lane guards.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Lanes`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Lanes.lean

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

/-
Blocks of any length, and stretches by several periods at a time.

**Blocks.** A crossing (`CrossForward`, `CrossBackward` in `Stretch.lean`) is a block of `P` steps that
moves the ant by plus or minus the vector of the stretch, gives it its old heading and carries the
coloring with it. The lemmas of `Stretch.lean` and `StretchMany.lean` hold for every `P ≥ 1`. The
checkers of `Checker.lean` test crossings in blocks of 104 steps only, which is the period of the
highway. The ant can travel between far parts of a pattern in other periodic ways (a *lane*): for six
black cells H. Ke found a lane of 116 steps (see Section 7.3 of
`proofs/langtons_ant/highway_conjecture_attempt_3.md`), and three black cells are enough for it (Section 7.4).
`Block.OkQ q b τ` says that the data `b` describe the `q` steps of the state `τ`, and the tests of this
file are proved sound for blocks of any length.

**Stretches by several periods.** A lane can move the ant by `p` periods of a drift in one period of
its own. With three black cells there are lanes with `p = 5`, `6` and `18` (found by the search
`proofs/langtons_ant/attempts/stacks/coordinator/lane_search.c`); the run then depends on the distance of the
cells modulo `p`, and a family is stretched by `p` periods at a time.

The theorems of `Stretch.lean` and `StretchMany.lean` need no change for such families. They are
stated for a `Leveling`: a vector `u` and a function `lev` with `lev (z + u) = lev z + 4`, of which
nothing else is used. For the vector `p u` the function `lev z / p`, rounded down, has this
property (`Leveling.scaled`). So `insertionL` holds for the layers of these levelings: a stretch by
`p` periods at a time, with crossings that are blocks moving the ant by `p u`.

An `SDrift` is one of the four drifts together with the number `p`. The tests of the rules of a
guard are written here for an `SDrift`, with the levels and the vector of its leveling; they are
the tests of `Checker.lean` word for word. `CheckerMany.lean` and `ListsMany.lean` use them, so
that the stretches of their families may be stretches by several periods.
-/

namespace LangtonsAnt

/-! ### Blocks of any length -/

/-- The data of a block describe the block of `q` steps of the state `τ`. -/
structure Block.OkQ (q : Nat) (b : Block) (τ : State) : Prop where
  start : b.c.abs = τ
  stop : b.c'.abs = run q τ
  ps : b.ps = posList q τ
  blk : ∀ z, τ.col z = true → z ∈ b.blk
  blk' : ∀ z, (run q τ).col z = true → z ∈ b.blk'

/-- The block of `q` steps that starts at the computable state `c`. -/
def mkBlockQ (q : Nat) (c : CSt) : Block :=
  let r := crun q c
  { c := c, c' := r.1, ps := r.2, blk := c.black.toList, blk' := r.1.black.toList }

/-- A block of the length `P` in the sense of `Checker.lean` is a block of `P` steps. -/
theorem Block.Ok.toQ {b : Block} {τ : State} (hb : b.Ok τ) : b.OkQ P τ :=
  ⟨hb.start, hb.stop, hb.ps, hb.blk, hb.blk'⟩

section

variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)

include hb

theorem Block.OkQ.pos' : b.c'.pos = (run q τ).pos := by
  rw [← hb.stop]; rfl

end

/-! ### Stretches by several periods at a time -/

/-- The leveling of `p` periods at a time: the vector is `p u`, and the level is `lev z / p`,
rounded down. -/
def Leveling.scaled (L : Leveling) (p : Nat) (hp : 0 < p) : Leveling where
  u := Cell.nsmul p L.u
  lev := fun z => L.lev z / p
  lev_add := by
    intro z
    have hp' : (p : Int) ≠ 0 := by omega
    rw [L.lev_add_nsmul p z, Int.add_mul_ediv_right _ _ hp']

/-- A drift, taken `m + 1` periods at a time. For `m = 0` it is the drift itself. -/
structure SDrift where
  d : Drift
  m : Nat
deriving DecidableEq, Repr

/-- The number of periods. -/
def SDrift.p (a : SDrift) : Nat := a.m + 1

theorem SDrift.p_pos (a : SDrift) : 0 < a.p := Nat.succ_pos a.m

/-- The leveling: the vector is `p` times the drift, and the levels are those of the drift divided
by `p`, rounded down. -/
def SDrift.lvl (a : SDrift) : Leveling := a.d.lvl.scaled a.p a.p_pos

/-- The level of a cell, as the checker computes it. -/
@[inline] def SDrift.lev (a : SDrift) (z : Cell) : Int := a.d.lev z / (a.p : Int)

/-- The vector, as the checker computes it. -/
@[inline] def SDrift.vec (a : SDrift) : Cell := Cell.nsmul a.p a.d.vec

/-- A drift as an `SDrift`: one period at a time. -/
def Drift.plain (d : Drift) : SDrift := ⟨d, 0⟩

instance : Coe Drift SDrift := ⟨Drift.plain⟩

/-- The four drifts, so that `.mm` can be written where an `SDrift` is expected. -/
def SDrift.mm : SDrift := Drift.mm.plain

theorem Drift.plain_vec (d : Drift) : d.plain.vec = d.vec := by
  apply Cell.ext <;> simp [SDrift.vec, SDrift.p, Drift.plain, Cell.nsmul]

/-! ### The tests of the rules

The tests of `Checker.lean`, for an `SDrift` and for a block of any length. -/

/-- The coloring of the start of the block is periodic on the levels `[lo, hi)`. -/
def periodicChkS (a : SDrift) (b : Block) (lo hi : Int) : Bool :=
  shiftChk b.blk b.blk (fun z => b.c.black.contains z) (fun z => b.c.black.contains z) a.vec
    (fun z => decide (lo ≤ a.lev z + 4 ∧ a.lev z + 4 < hi))

/-- The rule "seam": the levels between the two seams are periodic and free of the ant. -/
def seamChkS (a : SDrift) (b : Block) (s s' : Int) : Bool :=
  if s ≤ s' then periodicChkS a b s s' && decide (a.lev b.c.pos < s ∨ s' ≤ a.lev b.c.pos)
  else periodicChkS a b s' s && decide (a.lev b.c.pos < s' ∨ s ≤ a.lev b.c.pos)

/-- The hypotheses of Lemma 3.4 (a), with the seams `sm < s`. -/
def crossFwdChkS (a : SDrift) (b : Block) (sm s : Int) : Bool :=
  decide (b.c'.pos = b.c.pos + a.vec) && decide (b.c'.dir = b.c.dir) &&
  b.ps.all (fun p => decide (sm + 4 ≤ a.lev p ∧ a.lev p + 5 ≤ s)) &&
  periodicChkS a b sm (sm + 4) &&
  shiftChk b.blk b.blk' (fun z => b.c.black.contains z) (fun z => b.c'.black.contains z) a.vec
    (fun z => decide (sm ≤ a.lev z ∧ a.lev z < s - 4))

/-- The hypotheses of Lemma 3.4 (b), with the seams `s < sp`. -/
def crossBwdChkS (a : SDrift) (b : Block) (s sp : Int) : Bool :=
  decide (b.c'.pos = b.c.pos - a.vec) && decide (b.c'.dir = b.c.dir) &&
  b.ps.all (fun p => decide (s + 4 ≤ a.lev p ∧ a.lev p + 5 ≤ sp)) &&
  periodicChkS a b s (s + 4) &&
  shiftChk b.blk' b.blk (fun z => b.c'.black.contains z) (fun z => b.c.black.contains z) a.vec
    (fun z => decide (s ≤ a.lev z ∧ a.lev z < sp - 4))

/-- During the block the ant keeps clear of the seam `s`: all of its cells are below `s - 4`, or all
are at or above `s`. -/
def clearChkS (a : SDrift) (ps : List Cell) (last : Cell) (s : Int) : Bool :=
  (ps.all (fun p => decide (a.lev p < s - 4)) && decide (a.lev last < s - 4)) ||
  (ps.all (fun p => decide (s ≤ a.lev p)) && decide (s ≤ a.lev last))

/-- The half-strip of a certificate with the drift `w` lies below the seam `s`. -/
def belowChkS (a : SDrift) (w : Drift) (r : Strip) (s : Int) : Bool :=
  match levUpper a.d w r with
  | some u => decide (u / (a.p : Int) < s)
  | none => false

/-- The half-strip lies at or above the seam. -/
def aboveChkS (a : SDrift) (w : Drift) (r : Strip) (s : Int) : Bool :=
  match levLower a.d w r with
  | some l => decide (s ≤ l / (a.p : Int))
  | none => false

section

variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ) {a : SDrift}

include hb

end

end LangtonsAnt


