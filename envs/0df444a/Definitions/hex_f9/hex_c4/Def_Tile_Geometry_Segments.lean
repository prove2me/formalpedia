-- Prove2me | Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
-- name    : Tile_Geometry_Segments
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:14:16.302808+00:00
-- url     : https://prove2.me/theorems/f9c4dbcb-3871-4a78-8e33-4c8fc9324333
-- title:
--   Tile.Geometry.Segments
-- statement:
--   Half-open axis segments of integer lattice paths.
--
--   Definition layer of module `Tile.Geometry.Segments` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Geometry/Segments.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- An integer lattice point. -/
abbrev Pt := Int × Int × Int

/-- The half-open axis segment from `a` to `b`: the cells after `a` up to and including `b`,
along the first coordinate where they differ. -/
def axisSegment (a b : Pt) : List Pt :=
  let dx := b.1 - a.1
  let dy := b.2.1 - a.2.1
  let dz := b.2.2 - a.2.2
  if dx != 0 then
    (List.range dx.natAbs).map fun i =>
      (a.1 + (if 0 < dx then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)
  else if dy != 0 then
    (List.range dy.natAbs).map fun i =>
      (a.1, a.2.1 + (if 0 < dy then 1 else -1) * ((i + 1 : Nat) : Int), a.2.2)
  else
    (List.range dz.natAbs).map fun i =>
      (a.1, a.2.1, a.2.2 + (if 0 < dz then 1 else -1) * ((i + 1 : Nat) : Int))

/-- A unit interpolation step lies between the source coordinate and its target.
The strict lower index bound also rules out the starting coordinate. -/
theorem signedStep_bounds (a d : Int) (i : Nat) (hi : i < d.natAbs) :
    min a (a + d) ≤ a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≤ max a (a + d) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≠ a := by
  cases d with
  | ofNat n =>
      change i < n at hi
      have he : Int.ofNat n = (n : Int) := rfl
      rw [he]
      have hd : 0 < (n : Int) := by omega
      simp only [hd, ite_true, one_mul]
      constructor
      · exact le_trans (min_le_left _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_right _ _)
      · omega
  | negSucc n =>
      change i < n + 1 at hi
      have he : Int.negSucc n = -((n : Int) + 1) := rfl
      rw [he]
      have hd : ¬ 0 < -((n : Int) + 1) := by omega
      simp only [hd, ite_false, neg_one_mul]
      constructor
      · exact le_trans (min_le_right _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_left _ _)
      · omega

theorem signedStep_halfBounds (a d : Int) (i : Nat) (hi : i < d.natAbs) :
    min (a + (if 0 < d then 1 else -1)) (a + d) ≤
      a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≤
      max (a + (if 0 < d then 1 else -1)) (a + d) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≠ a := by
  cases d with
  | ofNat n =>
      change i < n at hi
      have he : Int.ofNat n = (n : Int) := rfl
      rw [he]
      have hd : 0 < (n : Int) := by omega
      simp only [hd, ite_true, one_mul]
      constructor
      · exact le_trans (min_le_left _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_right _ _)
      · omega
  | negSucc n =>
      change i < n + 1 at hi
      have he : Int.negSucc n = -((n : Int) + 1) := rfl
      rw [he]
      have hd : ¬ 0 < -((n : Int) + 1) := by omega
      simp only [hd, ite_false, neg_one_mul]
      constructor
      · exact le_trans (min_le_right _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_left _ _)
      · omega

/-- The closed coordinate box spanned by two source waypoints. Source segments
use a half-open subset of this box; `axisSegment_ne_start` records that cut. -/
def InBox (a b q : Pt) : Prop :=
  min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 ∧
  min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 ∧
  min a.2.2 b.2.2 ≤ q.2.2 ∧ q.2.2 ≤ max a.2.2 b.2.2

instance (a b q : Pt) : Decidable (InBox a b q) := by
  unfold InBox
  infer_instance

/-- The first integer step selected by the source interpolator. On nonempty
segments this is their first cell; it is used only to specify a tight range. -/
def firstStep (a b : Pt) : Pt :=
  if b.1 - a.1 != 0 then
    (a.1 + (if 0 < b.1 - a.1 then 1 else -1), a.2.1, a.2.2)
  else if b.2.1 - a.2.1 != 0 then
    (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1), a.2.2)
  else
    (a.1, a.2.1, a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1))

/-- Every interpolated cell lies in the box from the first unit step to the
endpoint. These tighter boxes separate adjacent segments without cell expansion. -/
theorem axisSegment_inHalfBox (a b q : Pt) (hq : q ∈ axisSegment a b) :
    InBox (firstStep a b) b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_halfBounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    dsimp only [firstStep]
    simp only [hx, ite_true, ite_false]
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_halfBounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      dsimp only [firstStep]
      simp only [hx, hy, ite_true, ite_false]
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_halfBounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      dsimp only [firstStep]
      simp only [hx, hy, ite_true, ite_false]
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

/-- Two closed integer boxes are separated along at least one coordinate.
This finite source-waypoint condition implies disjointness of all interpolated
cells, regardless of segment lengths. -/
def BoxesApart (a b c d : Pt) : Prop :=
  max a.1 b.1 < min c.1 d.1 ∨ max c.1 d.1 < min a.1 b.1 ∨
  max a.2.1 b.2.1 < min c.2.1 d.2.1 ∨ max c.2.1 d.2.1 < min a.2.1 b.2.1 ∨
  max a.2.2 b.2.2 < min c.2.2 d.2.2 ∨ max c.2.2 d.2.2 < min a.2.2 b.2.2

instance (a b c d : Pt) : Decidable (BoxesApart a b c d) := by
  unfold BoxesApart
  infer_instance

/-- The tight half-open cell boxes of two source segments are disjoint. -/
def SegmentApart (ab cd : Pt × Pt) : Prop :=
  BoxesApart (firstStep ab.1 ab.2) ab.2 (firstStep cd.1 cd.2) cd.2

instance (ab cd : Pt × Pt) : Decidable (SegmentApart ab cd) := by
  unfold SegmentApart
  infer_instance

/-- The cells after `a` of the polyline continuing through the corners `cs`: one half-open
segment per corner. -/
def polyFrom : Pt → List Pt → List Pt
  | _, [] => []
  | a, c :: rest => axisSegment a c ++ polyFrom c rest

/-- The polyline through a corner list: its first corner, then the half-open segments. -/
def polyline : List Pt → List Pt
  | [] => []
  | a :: rest => a :: polyFrom a rest

/-- The consecutive corner pairs after `a`. -/
def segPairs : Pt → List Pt → List (Pt × Pt)
  | _, [] => []
  | a, c :: rest => (a, c) :: segPairs c rest

theorem polyFrom_eq_flatMap : ∀ (a : Pt) (cs : List Pt),
    polyFrom a cs = (segPairs a cs).flatMap (fun ab => axisSegment ab.1 ab.2)
  | _, [] => rfl
  | a, c :: rest => by
    simp only [polyFrom, segPairs, List.flatMap_cons, polyFrom_eq_flatMap c rest]

/-- The half-open box of each segment, and the first corner as a point box. -/
def pieceBoxes : List Pt → List (Pt × Pt)
  | [] => []
  | a :: rest => (a, a) :: (segPairs a rest).map (fun ab => (firstStep ab.1 ab.2, ab.2))

/-- Every cell of `L` lies in one of the boxes `bs` (a box is a pair of opposite corners). -/
def Covers (L : List Pt) (bs : List (Pt × Pt)) : Prop :=
  ∀ q ∈ L, ∃ bx ∈ bs, InBox bx.1 bx.2 q

theorem covers_polyFrom (a : Pt) (cs : List Pt) :
    Covers (polyFrom a cs) ((segPairs a cs).map (fun ab => (firstStep ab.1 ab.2, ab.2))) := by
  intro q hq
  rw [polyFrom_eq_flatMap, List.mem_flatMap] at hq
  obtain ⟨ab, hab, hq⟩ := hq
  exact ⟨(firstStep ab.1 ab.2, ab.2), List.mem_map.mpr ⟨ab, hab, rfl⟩,
    axisSegment_inHalfBox _ _ q hq⟩

theorem inBox_self (a : Pt) : InBox a a a :=
  ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _,
    min_le_left _ _, le_max_left _ _⟩

/-- **A polyline lies in its segment boxes**: read off the corners, no cell computed. -/
theorem covers_polyline : ∀ xs : List Pt, Covers (polyline xs) (pieceBoxes xs)
  | [] => fun q hq => by simp [polyline] at hq
  | a :: rest => fun q hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with hq | hq
    · refine ⟨(a, a), by simp [pieceBoxes], ?_⟩
      rw [hq]
      exact inBox_self a
    · obtain ⟨bx, hbx, h⟩ := covers_polyFrom a rest q hq
      exact ⟨bx, by simp only [pieceBoxes, List.mem_cons]; exact Or.inr hbx, h⟩

/-- `q` lies in the region `[x0, x1] × [y0, y1] × [z0, z1]`. -/
def InReg (x0 x1 y0 y1 z0 z1 : Int) (q : Pt) : Prop :=
  x0 ≤ q.1 ∧ q.1 ≤ x1 ∧ y0 ≤ q.2.1 ∧ q.2.1 ≤ y1 ∧ z0 ≤ q.2.2 ∧ q.2.2 ≤ z1

/-- The box with corners `u`, `v` lies in the region. -/
def BoxIn (x0 x1 y0 y1 z0 z1 : Int) (bx : Pt × Pt) : Prop :=
  x0 ≤ min bx.1.1 bx.2.1 ∧ max bx.1.1 bx.2.1 ≤ x1 ∧
    y0 ≤ min bx.1.2.1 bx.2.2.1 ∧ max bx.1.2.1 bx.2.2.1 ≤ y1 ∧
    z0 ≤ min bx.1.2.2 bx.2.2.2 ∧ max bx.1.2.2 bx.2.2.2 ≤ z1

instance (x0 x1 y0 y1 z0 z1 : Int) (bx : Pt × Pt) : Decidable (BoxIn x0 x1 y0 y1 z0 z1 bx) := by
  unfold BoxIn
  infer_instance

/-- **Region from covers**: if every box lies in the region, every cell does. -/
theorem region_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs)
    {x0 x1 y0 y1 z0 z1 : Int} (h : ∀ bx ∈ bs, BoxIn x0 x1 y0 y1 z0 z1 bx) :
    ∀ q ∈ L, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  obtain ⟨bx, hbx, hin⟩ := hc q hq
  have hb := h bx hbx
  unfold InBox at hin
  unfold BoxIn at hb
  unfold InReg
  omega

/-- No box contains `e`. -/
def PointOff (e : Pt) (bs : List (Pt × Pt)) : Prop := ∀ bx ∈ bs, ¬ InBox bx.1 bx.2 e

instance (e : Pt) (bs : List (Pt × Pt)) : Decidable (PointOff e bs) := by
  unfold PointOff
  infer_instance

/-- The cell `q` shifted by `(vx, vy, vz)`. -/
def shiftPt (vx vy vz : Int) (q : Pt) : Pt := (q.1 + vx, q.2.1 + vy, q.2.2 + vz)

/-- Every box of `S` is apart from every box of `T` shifted by `(vx, vy, vz)`. -/
def BoxesShiftApart (S T : List (Pt × Pt)) (vx vy vz : Int) : Prop :=
  ∀ s ∈ S, ∀ t ∈ T, BoxesApart s.1 s.2 (shiftPt vx vy vz t.1) (shiftPt vx vy vz t.2)

instance (S T : List (Pt × Pt)) (vx vy vz : Int) : Decidable (BoxesShiftApart S T vx vy vz) := by
  unfold BoxesShiftApart
  infer_instance

/-- The smallest box containing the boxes `a` and `b` (corners in any order). -/
def joinBox (a b : Pt × Pt) : Pt × Pt :=
  ((min (min a.1.1 a.2.1) (min b.1.1 b.2.1), min (min a.1.2.1 a.2.2.1) (min b.1.2.1 b.2.2.1),
      min (min a.1.2.2 a.2.2.2) (min b.1.2.2 b.2.2.2)),
    (max (max a.1.1 a.2.1) (max b.1.1 b.2.1), max (max a.1.2.1 a.2.2.1) (max b.1.2.1 b.2.2.1),
      max (max a.1.2.2 a.2.2.2) (max b.1.2.2 b.2.2.2)))

/-- The hull of a list of boxes (any box for the empty list, which covers nothing). -/
def hull : List (Pt × Pt) → Pt × Pt
  | [] => ((0, 0, 0), (0, 0, 0))
  | [b] => b
  | b :: c :: rest => joinBox b (hull (c :: rest))

/-- The box `b` shifted by `(vx, vy, vz)`. -/
def shiftBox (vx vy vz : Int) (b : Pt × Pt) : Pt × Pt :=
  (shiftPt vx vy vz b.1, shiftPt vx vy vz b.2)

/-- The boxes of `S` that are not apart from the box `H`. -/
def meets (H : Pt × Pt) (S : List (Pt × Pt)) : List (Pt × Pt) :=
  S.filter fun s => !decide (BoxesApart s.1 s.2 H.1 H.2)

/-- Every box of `S` near the shifted hull of `T` is apart from every shifted box of `T` near
the hull of `S`. -/
def ClipApart (S T : List (Pt × Pt)) (vx vy vz : Int) : Prop :=
  ∀ s ∈ meets (shiftBox vx vy vz (hull T)) S,
    ∀ t ∈ meets (hull S) (T.map (shiftBox vx vy vz)), BoxesApart s.1 s.2 t.1 t.2

instance (S T : List (Pt × Pt)) (vx vy vz : Int) : Decidable (ClipApart S T vx vy vz) := by
  unfold ClipApart
  infer_instance

end Tile.Geometry.Segments


