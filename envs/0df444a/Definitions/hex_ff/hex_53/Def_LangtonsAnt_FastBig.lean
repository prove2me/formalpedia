-- Prove2me | Definitions.hex_ff.hex_53.Def_LangtonsAnt_FastBig
-- name    : LangtonsAnt_FastBig
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:15:31.846104+00:00
-- url     : https://prove2.me/theorems/ff5350c2-bbd2-5af5-a435-4ed410c876fb
-- title:
--   Langton's ant — FastBig definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/FastBig.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Byte-array $1024\times 1024$ windowed simulator (`LangtonsAnt.Big`) for long three-black-cell excursions.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_FastBig`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastBig.lean

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast

/-
The window of `Fast.lean`, with 1024 by 1024 cells.

Behind the far first cells the trees have single states whose cells lie as far as 770 cells from
the origin, and such a state does not fit into the window of 512 by 512 cells. The search then
takes the way of the hash set. In one box of states with two cells that was looked at (the box
number 272 of the residue 25), 2.7 million single states of the trees have late highways, after
220,000 steps on the average, and a fifth of a sample of them does not fit into the window; each
of these takes 0.05 seconds with the hash set, and the check of the box more than ten hours.

This file is the part of `Fast.lean` that depends on the size of the window, written once more
with 1024 in the place of 512, in the namespace `Big`: the definitions and the proofs are the
same, word for word. What does not depend on the size (the levels above which no cell is black,
the scan of a half-strip, the drift of a block) is taken from `Fast.lean`. A copy of a window of
this size takes four times as long, so that it is tried after the small one (`single3B`).
-/

namespace LangtonsAnt

namespace Big

/-! ### Arrays of bytes -/

/-- The window with all cells white. -/
def blankWin : ByteArray := ⟨Array.replicate (1024 * 1024) 0⟩

/-! ### The window -/

/-- The place of the cell `z` in the window with the corner `o`, if it is in the window. -/
@[inline] def widx (o z : Cell) : Option Nat :=
  if o.x ≤ z.x ∧ z.x < o.x + 1024 ∧ o.y ≤ z.y ∧ z.y < o.y + 1024 then
    some ((z.x - o.x).toNat * 1024 + (z.y - o.y).toNat)
  else none

/-- The color of a cell: that of its byte, and white outside the window. -/
@[inline] def wcol (o : Cell) (g : ByteArray) (z : Cell) : Bool :=
  match widx o z with
  | none => false
  | some i => if h : i < g.size then g[i] != 0 else false

/-- The state that a window, a cell and a heading stand for. -/
def wabs (o : Cell) (g : ByteArray) (p : Cell) (d : Dir) : State := ⟨fun z => wcol o g z, p, d⟩

/-! ### Running in the window -/

/-- The cell of the window with the coordinates `a` and `b`. -/
def wcell (o : Cell) (a b : Nat) : Cell := ⟨o.x + a, o.y + b⟩

/-- `n` steps from the cell with the coordinates `a` and `b` of the window, with the heading `d`;
`none` if the ant would leave the window. (This is the loop in which the program spends its
time: a step reads one byte, writes it, and changes one coordinate.) -/
def wrun2 : Nat → ByteArray → Nat → Nat → Dir → Option (ByteArray × Nat × Nat × Dir)
  | 0, g, a, b, d => some (g, a, b, d)
  | n + 1, g, a, b, d =>
    if h : a * 1024 + b < g.size then
      if g[a * 1024 + b] != 0 then
        match d with
        | .N => if 0 < a then wrun2 n (g.set (a * 1024 + b) 0 h) (a - 1) b .W else none
        | .W => if 0 < b then wrun2 n (g.set (a * 1024 + b) 0 h) a (b - 1) .S else none
        | .S => if a + 1 < 1024 then wrun2 n (g.set (a * 1024 + b) 0 h) (a + 1) b .E else none
        | .E => if b + 1 < 1024 then wrun2 n (g.set (a * 1024 + b) 0 h) a (b + 1) .N else none
      else
        match d with
        | .N => if a + 1 < 1024 then wrun2 n (g.set (a * 1024 + b) 1 h) (a + 1) b .E else none
        | .E => if 0 < b then wrun2 n (g.set (a * 1024 + b) 1 h) a (b - 1) .S else none
        | .S => if 0 < a then wrun2 n (g.set (a * 1024 + b) 1 h) (a - 1) b .W else none
        | .W => if b + 1 < 1024 then wrun2 n (g.set (a * 1024 + b) 1 h) a (b + 1) .N else none
    else none

/-- `n` steps from the cell `p`; `none` if the ant leaves the window. -/
def wrunF (o : Cell) (n : Nat) (g : ByteArray) (p : Cell) (d : Dir) : Option (ByteArray × Cell × Dir) :=
  if o.x ≤ p.x ∧ p.x < o.x + 1024 ∧ o.y ≤ p.y ∧ p.y < o.y + 1024 then
    match wrun2 n g (p.x - o.x).toNat (p.y - o.y).toNat d with
    | none => none
    | some (g', a', b', d') => some (g', wcell o a' b', d')
  else none

/-- The same, with the list of the cells on which the ant stood before each of the steps. -/
def wrunL (o : Cell) : Nat → ByteArray → Int → Int → Dir → Option ((ByteArray × Cell × Dir) × List Cell)
  | 0, g, x, y, d => some ((g, ⟨x, y⟩, d), [])
  | n + 1, g, x, y, d =>
    match widx o ⟨x, y⟩ with
    | none => none
    | some i =>
      if h : i < g.size then
        match (if g[i] != 0 then wrunL o n (g.set i 0 h) (x + d.left.vec.x) (y + d.left.vec.y) d.left
          else wrunL o n (g.set i 1 h) (x + d.right.vec.x) (y + d.right.vec.y) d.right) with
        | none => none
        | some (r, ps) => some (r, ⟨x, y⟩ :: ps)
      else none

/-! ### A level above which no cell is black -/

/-! ### The certificate, in the window -/

/-- The cells of the half-strip up to the level `top`: the color after the block of the cell one
period ahead is the color before the block. -/
def wscan (o : Cell) (w : Drift) (r : Strip) (top : Int) (g g' : ByteArray) : Bool :=
  allBelow (fun i => allBelow (fun j =>
      ((r.amin + (j : Int) + (r.bmin + (i : Int))) % 2 != 0) ||
        (wcol o g' (cellLT w (r.amin + (j : Int)) (r.bmin + (i : Int)) + w.vec) ==
          wcol o g (cellLT w (r.amin + (j : Int)) (r.bmin + (i : Int)))))
    (top - r.amin + 1).toNat) (r.bmax - r.bmin + 1).toNat

/-- The hypotheses of the Highway Lemma for the block from `(g, p, d)` to `(g', p', d')` with the
cells `ps`, on the smallest half-strip that contains these cells; `top` is a level above which no
cell is black, before the block or after it. -/
def wcert (o : Cell) (w : Drift) (top : Int) (g g' : ByteArray) (p p' : Cell) (d d' : Dir) (ps : List Cell) : Bool :=
  decide (p' = p + w.vec) && decide (d' = d) && ps.all (inStrip w (stripOf w ps)) &&
    wscan o w (stripOf w ps) top g g'

/-! ### The search -/

/-- The search of `findSparse`, in the window: block after block, and a test of the certificate
when `testNow` says so. For a block with a test the window of its start is kept. `false` also if
the ant leaves the window. -/
def wfind (o : Cell) : Nat → ByteArray → Cell → Dir → Bound → Option Drift → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, g, p, d, b, prev, streak =>
    if (prev.isSome && testNow (streak + 1)) = true then
      match wrunL o P g p.x p.y d with
      | none => false
      | some ((g', p', d'), ps) =>
        match driftPD p d p' d' with
        | none => wfind o fuel g' p' d' (b.incl p (P : Nat)) none 0
        | some w =>
          if (decide (prev = some w) && wcert o w ((b.incl p (P : Nat)).get w) g g' p p' d d' ps) = true then true
          else wfind o fuel g' p' d' (b.incl p (P : Nat)) (some w) (if prev = some w then streak + 1 else 1)
    else
      match wrunF o P g p d with
      | none => false
      | some (g', p', d') =>
        match driftPD p d p' d' with
        | none => wfind o fuel g' p' d' (b.incl p (P : Nat)) none 0
        | some w => wfind o fuel g' p' d' (b.incl p (P : Nat)) (some w) (if prev = some w then streak + 1 else 1)

/-! ### The window of a walk -/

/-- Write the byte of the cell `p` the other way. If `p` is not in the window, the window is given
up: the result is the empty array. -/
def wtoggle (o : Cell) (g : ByteArray) (p : Cell) : ByteArray :=
  match widx o p with
  | none => ByteArray.empty
  | some i => if h : i < g.size then g.set i (if g[i] != 0 then 0 else 1) h else ByteArray.empty

/-- The window stands for the state of the walk, unless it has been given up. -/
def WOk (o : Cell) (g : ByteArray) (b : Bound) (c : CSt) : Prop :=
  g.size ≠ 0 → (∀ z, wcol o g z = c.black.contains z) ∧ Bnd b c.abs

/-- The search for the highway of the state of the walk with the cell `p` of the ant made black,
in a copy of the window. -/
def wprobe (o : Cell) (g : ByteArray) (b : Bound) (p : Cell) (d : Dir) : Bool :=
  match widx o p with
  | none => false
  | some i => if h : i < g.size then wfind o FUELS (g.set i 1 h) p d (b.incl p 0) none 0 else false

/-- The walk of `walkNear` for the last level, with the window of the walk next to its hash set:
a cell on which the ant has not stood before gives the state with that cell, whose highway is
searched for in the window first and with the hash set if that gives up. -/
def walkNear0 (o : Cell) : Nat → CSt → ByteArray → Bound → Std.HashSet Cell → Bool
  | 0, _, _, _, _ => true
  | n + 1, c, g, b, seen =>
    (seen.contains c.pos || wprobe o g b c.pos c.dir || singleFrom (c.withBlack c.pos)) &&
      walkNear0 o n (cstep c) (wtoggle o g c.pos) (b.incl c.pos 0) (seen.insert c.pos)

/-! ### The window of a state of the checker -/

/-- Make the byte of a cell black; the empty array if the cell is not in the window. -/
def wfill1 (o : Cell) (g : ByteArray) (z : Cell) : ByteArray :=
  match widx o z with
  | none => ByteArray.empty
  | some i => if h : i < g.size then g.set i 1 h else ByteArray.empty

/-- The window of a state: all its black cells, if they are in the window. -/
def winOf (o : Cell) (c : CSt) : ByteArray := c.black.fold (wfill1 o) blankWin

/-- The corner of a window with the black cells of the state and its ant in the middle. -/
def cornerOf (c : CSt) : Cell :=
  let bb := c.black.fold (fun (bb : Int × Int × Int × Int) z =>
    (min bb.1 z.x, max bb.2.1 z.x, min bb.2.2.1 z.y, max bb.2.2.2 z.y)) (c.pos.x, c.pos.x, c.pos.y, c.pos.y)
  ⟨(bb.1 + bb.2.1) / 2 - 512, (bb.2.2.1 + bb.2.2.2) / 2 - 512⟩

/-- The search for the highway of a state of the checker, in a window with the state in the
middle; `false` also if the window is too small. -/
def wsingle (c : CSt) : Bool :=
  let g := winOf (cornerOf c) c
  g.size != 0 && wfind (cornerOf c) FUELS g c.pos c.dir (bndOf c) none 0

/-- The walk for the last level, from a state of the checker. -/
def fastNear (_ζ : List Cell) (n : Nat) (c : CSt) (seen : Std.HashSet Cell) : Bool :=
  walkNear0 (cornerOf c) n c (winOf (cornerOf c) c) (bndOf c) seen

end Big

/-- A single state from its start: in the window of 512 by 512 cells, then in the window of 1024
by 1024 cells, and with the hash set if both give up. -/
def single3B (fuel : Nat) (cells : List Cell) : Bool :=
  wsingle (initC cells) || Big.wsingle (initC cells) || singleF fuel cells

end LangtonsAnt


