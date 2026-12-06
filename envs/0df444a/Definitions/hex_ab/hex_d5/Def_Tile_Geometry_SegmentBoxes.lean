-- Prove2me | Definitions.hex_ab.hex_d5.Def_Tile_Geometry_SegmentBoxes
-- name    : Tile_Geometry_SegmentBoxes
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:28:21.160808+00:00
-- url     : https://prove2.me/theorems/abd5f520-3b75-4fee-954c-fa8a3d4cf02c
-- title:
--   Tile.Geometry.SegmentBoxes
-- statement:
--   Cell lists covered by axis boxes, and box tests for separation.
--
--   Definition layer of module `Tile.Geometry.SegmentBoxes` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Geometry/SegmentBoxes.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Checker.SegmentBoxes

/-- A lattice cell `(x, y, z)`. -/
abbrev Pt3 := Tile.Geometry.Segments.Pt

/-- An axis box `lo ≤ c ≤ hi`, coordinatewise; `(lo, hi)`. -/
abbrev Box := Pt3 × Pt3

/-- `c` lies in the box `b`. -/
def inBoxB (b : Box) (c : Pt3) : Bool :=
  decide (b.1.1 ≤ c.1) && decide (c.1 ≤ b.2.1) && decide (b.1.2.1 ≤ c.2.1) &&
    decide (c.2.1 ≤ b.2.2.1) && decide (b.1.2.2 ≤ c.2.2) && decide (c.2.2 ≤ b.2.2.2)

/-- The cells of `cs`, read in order, lie in the boxes `bs`: each box consumes the longest prefix
of the remaining cells that lies in it, and no cell is left over. -/
def coverB : List Box → List Pt3 → Bool
  | [], cs => cs.isEmpty
  | b :: bs, cs => coverB bs (cs.dropWhile (inBoxB b))

/-- Every cell of `L` lies in a box of `S`. -/
def Cover (L : List Pt3) (S : List Box) : Prop := ∀ c ∈ L, ∃ b ∈ S, inBoxB b c = true

/-- The clash relation of `sepX bad`: same `y`, `z`, `x mod 32`, and `bad` at the column
offset. -/
def colClashB (bad : Int → Bool) (p q : Pt3) : Bool :=
  decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
    decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32)

/-- The boxes `s` and `t` are apart for `bad`: disjoint `y` or `z` ranges, or, for every column
offset `d` with `bad d`, disjoint `x` ranges after the shift `32 d`.  The `x` spans are required
below `192`, so `|d| ≤ 5`. -/
def boxSepB (bad : Int → Bool) (s t : Box) : Bool :=
  decide (s.2.2.1 < t.1.2.1) || decide (t.2.2.1 < s.1.2.1) ||
    decide (s.2.2.2 < t.1.2.2) || decide (t.2.2.2 < s.1.2.2) ||
    (decide (s.2.1 - t.1.1 < 192) && decide (t.2.1 - s.1.1 < 192) &&
      ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] : List Int).all fun d =>
        decide (s.2.1 < t.1.1 + 32 * d) || decide (t.2.1 + 32 * d < s.1.1) || !bad d)

/-- Every box of `S` apart from every box of `T` for `bad`. -/
def sepAllB (bad : Int → Bool) (S T : List Box) : Bool :=
  S.all fun s => T.all fun t => boxSepB bad s t

/-- The cell `b` shifted by `v`. -/
def shift (b v : Pt3) : Pt3 := (b.1 + v.1, b.2.1 + v.2.1, b.2.2 + v.2.2)

/-- The boxes `s` and `t + v` are separated on some coordinate. -/
def boxApartB (s t : Box) (v : Pt3) : Bool :=
  decide (s.2.1 < t.1.1 + v.1) || decide (t.2.1 + v.1 < s.1.1) ||
    decide (s.2.2.1 < t.1.2.1 + v.2.1) || decide (t.2.2.1 + v.2.1 < s.1.2.1) ||
    decide (s.2.2.2 < t.1.2.2 + v.2.2) || decide (t.2.2.2 + v.2.2 < s.1.2.2)

/-- The box `s` shifted by `v`. -/
def shiftBox (s : Box) (v : Pt3) : Box := (shift s.1 v, shift s.2 v)

/-- Every box of `S` apart from every box of `T` shifted by `v`. -/
def apartAllB (S T : List Box) (v : Pt3) : Bool :=
  S.all fun s => T.all fun t => boxApartB s t v

/-- The box of the segment from `a` to `b`. -/
def segBox (a b : Pt3) : Box :=
  ((min a.1 b.1, min a.2.1 b.2.1, min a.2.2 b.2.2),
    (max a.1 b.1, max a.2.1 b.2.1, max a.2.2 b.2.2))

/-- `c` continues the straight run from `a` through `b`: a unit step from `b`, and `c`
differs from `a` in at most one coordinate. -/
def continuesB (a b c : Pt3) : Bool :=
  ((c.1 - b.1).natAbs + (c.2.1 - b.2.1).natAbs + (c.2.2 - b.2.2).natAbs == 1) &&
    ((a.1 == c.1 && a.2.1 == c.2.1) || (a.1 == c.1 && a.2.2 == c.2.2) ||
      (a.2.1 == c.2.1 && a.2.2 == c.2.2))

/-- The boxes of the maximal straight runs, the current run going from `a` to `b`. -/
def segsFrom (a b : Pt3) : List Pt3 → List Box
  | [] => [segBox a b]
  | c :: cs =>
    match continuesB a b c with
    | true => segsFrom a c cs
    | false => segBox a b :: segsFrom c c cs

/-- The boxes of the maximal straight runs of a list of cells (a proposal only: soundness
is `coverB_sound`). -/
def segsOf : List Pt3 → List Box
  | [] => []
  | c :: cs => segsFrom c c cs

/-- The signed coordinate `k`: `x`, `-x`, `y`, `-y`, `z`, `-z` for `k = 0, …, 5`. -/
def key : Nat → Pt3 → Int
  | 0, c => c.1
  | 1, c => -c.1
  | 2, c => c.2.1
  | 3, c => -c.2.1
  | 4, c => c.2.2
  | _, c => -c.2.2

/-- The signed coordinate `k` increases strictly along the list. -/
def incB (k : Nat) : List Pt3 → Bool
  | a :: b :: l => decide (key k a < key k b) && incB k (b :: l)
  | _ => true

/-- A chunk `(k, b, cs)`: `cs` increases in the signed coordinate `k` and lies in `b`. -/
def chunkOK (r : Nat × Box × List Pt3) : Bool := incB r.1 r.2.2 && r.2.2.all (inBoxB r.2.1)

/-- Every chunk is good, and the box of each chunk is apart from the boxes of all later
chunks. -/
def nodupChunksB : List (Nat × Box × List Pt3) → Bool
  | [] => true
  | r :: rest =>
    chunkOK r && rest.all (fun r' => boxSepB (fun d => decide (d = 0)) r.2.1 r'.2.1) &&
      nodupChunksB rest

/-- The direction of the unit step from `a` to `b` (`0, …, 5` as in `key`), or `6`. -/
def stepKey (a b : Pt3) : Nat :=
  if b = (a.1 + 1, a.2.1, a.2.2) then 0
  else if b = (a.1 - 1, a.2.1, a.2.2) then 1
  else if b = (a.1, a.2.1 + 1, a.2.2) then 2
  else if b = (a.1, a.2.1 - 1, a.2.2) then 3
  else if b = (a.1, a.2.1, a.2.2 + 1) then 4
  else if b = (a.1, a.2.1, a.2.2 - 1) then 5
  else 6

/-- Close a chunk held in reverse order. -/
def mkChunk (k : Nat) (rev : List Pt3) : Nat × Box × List Pt3 :=
  (k, segBox (rev.reverse.headD (0, 0, 0)) (rev.headD (0, 0, 0)), rev.reverse)

/-- The chunks of the remaining cells; the current chunk is `rev` (reversed, nonempty) in
direction `k` (`6`: one cell, no direction yet). -/
def chunksFrom : Nat → List Pt3 → List Pt3 → List (Nat × Box × List Pt3)
  | k, rev, [] => [mkChunk k rev]
  | k, rev, c :: cs =>
    let k' := stepKey (rev.headD (0, 0, 0)) c
    if k == 6 && decide (k' < 6) then chunksFrom k' (c :: rev) cs
    else if k' == k && decide (k < 6) then chunksFrom k (c :: rev) cs
    else mkChunk k rev :: chunksFrom 6 [c] cs

/-- The maximal straight monotone runs of a list (a proposal only). -/
def chunksOf : List Pt3 → List (Nat × Box × List Pt3)
  | [] => []
  | c :: cs => chunksFrom 6 [c] cs

/-- The chunks of the list are good and pairwise apart. -/
def nodupRunsB (L : List Pt3) : Bool := nodupChunksB (chunksOf L)

export Tile.Geometry.Segments (axisSegment polyline)

/-- The boxes of the corner segments. -/
def cornerBoxes : List Pt3 → List Box
  | [] => []
  | [a] => [segBox a a]
  | a :: b :: rest => segBox a b :: cornerBoxes (b :: rest)

end Tile.Checker.SegmentBoxes


