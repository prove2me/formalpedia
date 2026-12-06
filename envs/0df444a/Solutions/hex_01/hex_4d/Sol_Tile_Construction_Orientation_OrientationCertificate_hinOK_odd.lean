-- Prove2me | solution 1 for Tile.Construction.Orientation.OrientationCertificate.hinOK_odd
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:02:35.551929+00:00
-- url     : https://prove2.me/submissions/aa7f37a4-4d97-4831-bb70-ac85fd7dd220

import Definitions.hex_78.hex_85.Def_Tile_Construction_Orientation_ChainAlias
import Theorems.hex_15.hex_4a.Thm_Tile_Construction_Orientation_StationPort_hinOK_station
import Definitions.hex_7f.hex_3e.Def_Tile_Construction_Orientation_OrientationCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem signedStep_injective (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint ab cd hab)⟩

end Tile.Geometry.Segments



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

theorem portCode_name : labelName[portCode]? = some "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by decide

end Tile.Construction.Seed.ColumnsTdn



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Odd.StationQueryHeads
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

theorem QueryHead.text_eq_qprefix (q : QueryHead) :
    q.text = "c43-r1-Q" ++ q.qtail := by
  cases q <;> rfl

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup :=
  Tile.Geometry.Segments.pairSegments_nodup segments h

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Prefix.PolylineAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PolylineAdjacency

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment)

/-- A unit grid step reverses its `toward` face at the receiver. -/
theorem toward_reverse_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward b a = e.opposite := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp [nbr,ptPos,pos,toward,Direction.opposite,Direction.step,
      Position.translate,AxisSign.coefficient,xp,xm,yp,ym,zp,zm] at hx hy hz ⊢ <;>
    split_ifs <;> simp_all [Direction.opposite,AxisSign.opposite] <;> omega

theorem toward_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward a b = e := by
  have hrev : nbr (ptPos b) e.opposite = ptPos a := by
    rw [← h]
    exact nbr_nbr_opposite _ _
  have hr := toward_reverse_of_nbr b a e.opposite hrev
  simpa only [Direction.opposite_opposite] using hr

/-- Consecutive interpolated cells in an x-directed source segment form one
grid edge, independent of its length. -/
theorem axisSegment_x_step (a b : Pt) (hx : b.1 ≠ a.1)
    (j : Nat) (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.1 - a.1 then xp else xm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdx : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
  have hplus : Matrix.vecHead (Pi.single (0 : Fin 3) (1 : Int)) =
      (1 : Int) := by decide
  have hminus : Matrix.vecHead (Pi.single (0 : Fin 3) (-1 : Int)) =
      (-1 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hdx,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,xp,xm] at hj ⊢
  split_ifs <;> simp_all [hplus,hminus,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The analogous uniform step for a y-directed source segment. -/
theorem axisSegment_y_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 ≠ a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.1 - a.2.1 then yp else ym) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdy : b.2.1 - a.2.1 ≠ 0 := sub_ne_zero.mpr hy
  have hplusX : Matrix.vecHead (Pi.single (1 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (1 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int))) = (1 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int))) = (-1 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hx,hdy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,yp,ym] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The final interpolation branch moves along z, including a zero-length
segment where the successor bound makes this statement vacuous. -/
theorem axisSegment_z_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 = a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.2 - a.2.2 then zp else zm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hplusX : Matrix.vecHead (Pi.single (2 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (2 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int)))) = (1 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int)))) = (-1 : Int) := by decide
  simp [axisSegment,hx,hy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,zp,zm] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- Every consecutive pair inside a source interpolated segment is a lattice
edge, and the receiving `toward` face is its reverse. -/
theorem axisSegment_indexed_step (a b : Pt) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    let q := (axisSegment a b)[j]'(by omega)
    let r := (axisSegment a b)[j+1]'hj
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hstep : ∃ e : Direction 3,
      nbr (ptPos ((axisSegment a b)[j]'(by omega))) e =
        ptPos ((axisSegment a b)[j+1]'hj) := by
    by_cases hx : b.1 = a.1
    · by_cases hy : b.2.1 = a.2.1
      · exact ⟨if 0 < b.2.2 - a.2.2 then zp else zm,
          axisSegment_z_step a b hx hy j hj⟩
      · exact ⟨if 0 < b.2.1 - a.2.1 then yp else ym,
          axisSegment_y_step a b hx hy j hj⟩
    · exact ⟨if 0 < b.1 - a.1 then xp else xm,
        axisSegment_x_step a b hx j hj⟩
  obtain ⟨e,he⟩ := hstep
  rw [toward_of_nbr _ _ e he]
  exact ⟨he,toward_reverse_of_nbr _ _ e he⟩

theorem Link.geometry {q r : Pt} (h : Link q r) :
    nbr (ptPos q) (toward q r) = ptPos r := by
  funext k
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

/-- An indexed edge equation gives the source list's recursive chain proof. -/
theorem chain_of_indexed (xs : List Pt)
    (h : ∀ j (hj : j + 1 < xs.length),
      Link (xs[j]'(by omega)) (xs[j+1]'hj)) : Chain xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest =>
      constructor
      · simpa [Link] using h 0 (by simp)
      · apply ih
        intro j hj
        have hh := h (j+1) (by simp at hj ⊢; omega)
        simpa using hh

theorem chain_indexed (xs : List Pt) (h : Chain xs)
    (j : Nat) (hj : j + 1 < xs.length) :
    Link (xs[j]'(by omega)) (xs[j+1]'hj) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases xs with
    | nil => simp at hj
    | cons b rest =>
      cases j with
      | zero => simpa using h.1
      | succ k =>
        have hk : k + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        simpa using ih h.2 k hk

theorem axisSegment_chain (a b : Pt) : Chain (axisSegment a b) := by
  apply chain_of_indexed
  intro j hj
  obtain ⟨hg,hf⟩ := axisSegment_indexed_step a b j hj
  exact ⟨congrFun hg 0,congrFun hg 1,congrFun hg 2,hf⟩

/-- Concatenating adjacent source chains preserves every internal edge. -/
theorem chain_append (xs ys : List Pt) (hx : Chain xs) (hy : Chain ys)
    (hb : ∀ q r, xs.getLast? = some q → ys.head? = some r → Link q r) :
    Chain (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b rest =>
        exact ⟨hb a b rfl rfl,hy⟩
    | cons b rest =>
      have hab : Link a b := hx.1
      have htail : Chain (b :: rest) := hx.2
      have hb' : ∀ q r, (b :: rest).getLast? = some q →
          ys.head? = some r → Link q r := by
        intro q r hq hr
        exact hb q r hq hr
      exact ⟨hab, ih htail hb'⟩

open Tile.Construction.Prefix.PathGeometry (firstStep)

theorem goodSegments_head {ab : Pt × Pt} {tail : List (Pt × Pt)}
    (h : GoodSegments (ab :: tail)) : GoodSegment ab := by
  cases tail with
  | nil => exact h
  | cons _ _ => exact h.1

/-- A waypoint list whose consecutive source segments meet at their corners
expands to a chain. This theorem is independent of the concrete Q6 paths. -/
theorem flatMap_axisSegment_chain (segs : List (Pt × Pt))
    (h : GoodSegments segs) :
    Chain (segs.flatMap (fun ab => axisSegment ab.1 ab.2)) := by
  induction segs with
  | nil => trivial
  | cons ab tail ih =>
    cases tail with
    | nil => simpa using axisSegment_chain ab.1 ab.2
    | cons cd rest =>
      have hab : GoodSegment ab := h.1
      have hjoin : ab.2 = cd.1 := h.2.1
      have htail : GoodSegments (cd :: rest) := h.2.2
      have hcd : GoodSegment cd := goodSegments_head htail
      change Chain (axisSegment ab.1 ab.2 ++
        (cd :: rest).flatMap (fun x => axisSegment x.1 x.2))
      apply chain_append _ _ (axisSegment_chain _ _) (ih htail)
      intro q r hq hr
      have hq' : q = ab.2 := by
        rw [hab.2.2] at hq
        cases hq
        rfl
      have hr' : r = firstStep cd.1 cd.2 := by
        simp only [List.flatMap_cons] at hr
        simp [hcd.1] at hr
        cases hr
        rfl
      subst q
      subst r
      rw [hjoin]
      exact hcd.2.1

end Tile.Construction.Prefix.PolylineAdjacency



end

-- source: Tile.Construction.Prefix.ProbeTailSealGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSealGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline axisSegment)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.PolylineAdjacency

open Tile.Construction.Prefix.ProbeTailRoutePt (cp)

open Tile.Construction.Prefix.SealLN (Phase points producer)

/-- The coordinate embedding retains every component of the source point. -/
theorem cp_injective : Function.Injective cp := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  simp only [cp, pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

/-- At three consecutive distinct cells of a unit grid chain, the middle
cell's backward and forward directions differ. No finite index check is used. -/
theorem chain_no_backtrack (xs : List Pt) (hn : xs.Nodup) (hc : Chain xs)
    (j : Nat) (hj : j + 2 < xs.length) :
    toward (xs[j+1]'(by omega)) (xs[j]'(by omega)) ≠
      toward (xs[j+1]'(by omega)) (xs[j+2]'hj) := by
  intro he
  have hleft := chain_indexed xs hc j (by omega)
  have hright := chain_indexed xs hc (j+1) (by omega)
  have hforward : nbr (cp (xs[j]'(by omega)))
      (toward (xs[j]'(by omega)) (xs[j+1]'(by omega))) = cp (xs[j+1]'(by omega)) :=
    hleft.geometry
  have hback : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j]'(by omega))) = cp (xs[j]'(by omega)) := by
    rw [hleft.2.2.2, ← hforward]
    exact nbr_nbr_opposite _ _
  have hnext : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j+2]'hj)) = cp (xs[j+2]'hj) :=
    hright.geometry
  rw [he] at hback
  have hp : (xs[j]'(by omega)) = xs[j+2]'hj :=
    cp_injective (hback.symm.trans hnext)
  have hi : j = j + 2 := hn.getElem_inj_iff.mp hp
  omega

/-- The half-open expansion is exactly the original source path with its two neighbours. -/
theorem source_segments (p : Phase) :
    producer p :: (points p ++ [exitPoint p]) =
      ((corners p).zip (corners p).tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  cases p <;>
    simp only [corners, points, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc] <;> rfl

/-- Only the fourteen, eleven, or seven waypoint boxes are compared here. -/
theorem segments_apart (p : Phase) :
    ((corners p).zip (corners p).tail).Pairwise SegmentApart := by
  cases p <;> decide

/-- The existing segment endpoint API checks joins at source corners. -/
theorem segments_good (p : Phase) :
    GoodSegments ((corners p).zip (corners p).tail) := by
  cases p <;> decide

/-- The augmented source path has no repeated cell, by affine segment injectivity. -/
theorem extended_nodup (p : Phase) : (producer p :: (points p ++ [exitPoint p])).Nodup := by
  rw [source_segments]
  exact pairSegments_nodup _ (segments_apart p)

/-- The augmented source path is a unit grid chain, by symbolic segment adjacency. -/
theorem extended_chain (p : Phase) : Chain (producer p :: (points p ++ [exitPoint p])) := by
  rw [source_segments]
  exact flatMap_axisSegment_chain _ (segments_good p)

end Tile.Construction.Prefix.ProbeTailSealGeometry



end

-- source: Tile.Construction.Prefix.ProbeTailSealGeometryDirections
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSealGeometryDirections

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.SealLN (Phase points producer)

open Tile.Construction.Prefix.ProbeTailSealGeometry

theorem middle_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val+1]'(by simp <;> omega) = xs[i.val] := by
  simp only [List.getElem_cons_succ, List.getElem_append_left i.isLt]

theorem previous_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val]'(by simp <;> omega) =
      if h : i.val = 0 then a else xs[i.val-1]'(by omega) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Fin.val_mk, dif_neg (Nat.succ_ne_zero j), Nat.add_one_sub_one,
      List.getElem_cons_succ, List.getElem_append_left (show j < xs.length by omega)]

theorem next_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = xs[i.val+1]'hi := by
  simp only [List.getElem_cons_succ, List.getElem_append_left hi]

theorem final_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : ¬ i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = z := by
  simp only [List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have he : i.val + 1 - xs.length = 0 := by omega
  simp only [he, List.getElem_cons_zero]

theorem points_length_pos (p : Phase) : 0 < (points p).length := by
  cases p <;> exact Nat.succ_pos _

/-- Three final source corners each lead one step upward to the appended neighbour. -/
theorem final_toward (p : Phase) :
    toward ((points p)[(points p).length-1]'(by have := points_length_pos p; omega))
      (exitPoint p) = zp := by
  cases p <;> rfl

/-- Every original seal serial tile has distinct input and output directions.
The statement includes all cap indices, hence in particular the retained suffix;
its endpoint convention is exactly the source serialTile's final `zp` face. -/
theorem input_ne_output (p : Phase) (i : Fin (points p).length) :
    toward ((points p)[i.val])
        (if h : i.val = 0 then producer p else (points p)[i.val-1]'(by omega)) ≠
      (if h : i.val+1 < (points p).length then
        toward ((points p)[i.val]) ((points p)[i.val+1]'h) else zp) := by
  have hc := chain_no_backtrack (producer p :: (points p ++ [exitPoint p]))
    (extended_nodup p) (extended_chain p) i.val (by simp <;> omega)
  rw [middle_get, previous_get] at hc
  by_cases hi : i.val+1 < (points p).length
  · rw [dif_pos hi]
    rwa [next_get _ _ _ i hi] at hc
  · rw [dif_neg hi]
    rw [final_get _ _ _ i hi] at hc
    have hj : i.val = (points p).length-1 := by omega
    have hout : toward ((points p)[i.val]) (exitPoint p) = zp := by
      simpa only [hj] using final_toward p
    rwa [hout] at hc

end Tile.Construction.Prefix.ProbeTailSealGeometryDirections



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.Seed.RootedNative
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Simulation

section Presenter

variable {SL : Type} [DecidableEq SL]

end Presenter

section Exposure

open Tile.Checker.FiniteSeed

open Tile.Construction.Seed.Columns (Entry dirOf dirIndex decodePort seedManifest cellPos colCell colTemplate gateCell)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile)

open Tile.Construction.Seed.MacroSeedCensus (pos lanePath laneX laneY trunk)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (centreRel)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headFix tdnTemplates headEntry)

open Tile.Construction.Seed.MacroSeedValid

end Exposure

section NativePorts

open Tile.Construction.Seed.MacroSeedValid

section SeedEq

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

end SeedEq

/-- The port label has the north namespace byte `n` at index 7. -/
theorem port_char (k : Fin 4) :
    (Tile.Construction.Seed.Inventory.runtimeLabel (Tile.Construction.Seed.ColumnsTdn.portCode,
        k)).toList[7]? = some 'n' := by
  have hname : Tile.Construction.Seed.Inventory.labelName
      Tile.Construction.Seed.ColumnsTdn.portCode =
      Tile.Construction.Labels.DRPString.portLabel := by
    simp only [Tile.Construction.Seed.Inventory.labelName,
        Tile.Construction.Seed.ColumnsTdn.portCode_name, Option.getD_some]
    rfl
  unfold Tile.Construction.Seed.Inventory.runtimeLabel
  rw [hname]
  fin_cases k <;> decide

/-- No frame suffix contains the byte `n`. -/
theorem suffix_no_n : ∀ j : Fin 4, 'n' ∉ (Tile.Construction.Frames.Frozen.suffix j).toList := by
    decide

/-- A frame suffix does not create the namespace byte. -/
theorem char7_of_label (j : Fin 4) (a : String)
    (h : (Tile.Construction.Frames.Frozen.label j a).toList[7]? = some 'n') : a.toList[7]? =
        some 'n' := by
  unfold Tile.Construction.Frames.Frozen.label at h
  rw [String.toList_append] at h
  by_cases hl : 7 < a.toList.length
  · rwa [List.getElem?_append_left hl] at h
  · rw [List.getElem?_append_right (by omega)] at h
    exact absurd (List.mem_of_getElem? h) (suffix_no_n j)

end NativePorts

section ItemTwo

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Census

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Census

end ItemTwo

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Prefix.ProbeTailChainPrivateWire
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailChainPrivateWire

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls chainHeads)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

theorem private_head (w : W) (hr : w ≠ .resetEntry) (hl : w ≠ .launch) :
    ChainCls (spellW w) := by
  change HeadIn chainHeads (spellW w)
  cases w with
  | resetEntry => exact False.elim (hr rfl)
  | launch => exact False.elim (hl rfl)
  | rLower first =>
    cases first <;>
      dsimp only [spellW, Tile.Construction.Prefix.WorkingReset.firstLabel,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> (open Tile.Construction.Family Tile.Construction.Frames.Frozen in (
                                                                      repeat (first
                                                                          | (exact headIn_of_any (by decide))
                                                                          | apply HeadIn.append)))
  | rEdge ph n =>
    dsimp only [spellW, Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
    (open Tile.Construction.Family Tile.Construction.Frames.Frozen in (
        repeat (first
            | (exact headIn_of_any (by decide))
            | apply HeadIn.append)))
  | sEdge ph n =>
    dsimp only [spellW, Tile.Construction.Prefix.SealLN.spell,
        Tile.Construction.Prefix.SealLN.oddNamespace]
    (open Tile.Construction.Family Tile.Construction.Frames.Frozen in (
        repeat (first
            | (exact headIn_of_any (by decide))
            | apply HeadIn.append)))
  | retE n | retM n | retT n =>
    dsimp only [spellW, Tile.Construction.Prefix.Return.spell, Tile.Construction.Prefix.Return.lab]
    (open Tile.Construction.Family Tile.Construction.Frames.Frozen in (
        repeat (first
            | (exact headIn_of_any (by decide))
            | apply HeadIn.append)))
  | rWestIn | rUpper | rTailFork | rArrive | fromHead | toQ0
  | retFork | retCont | retStop | sFork | sCont | sStop =>
    exact headIn_of_any (by decide)

/-- Every actual CHAIN wire is private, the completed-Q6 input, or the final
PROBE launch. The alternatives retain the exact semantic wire constructors. -/
theorem wire_classification (w : W) :
    ChainCls (spellW w) ∨ w = .resetEntry ∨ w = .launch := by
  by_cases hr : w = .resetEntry
  · exact Or.inr (Or.inl hr)
  by_cases hl : w = .launch
  · exact Or.inr (Or.inr hl)
  exact Or.inl (private_head w hr hl)

end Tile.Construction.Prefix.ProbeTailChainPrivateWire



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainTyped
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

theorem ioT_in (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) :
    ioT a wa outs a = some wa := by simp [ioT]

theorem spellW_retW (p : Tile.Construction.Prefix.Return.Port) : spellW (retW p) =
    Tile.Construction.Prefix.Return.spell p := by
  cases p <;> rfl

theorem spellW_sealW (p : Tile.Construction.Prefix.SealLN.Port) :
    spellW (sealW p) = Tile.Construction.Prefix.SealLN.spell p := by
  cases p <;> rfl

theorem spell_firstW (p : ResetPhase) :
    spellW (firstW p) = Tile.Construction.Prefix.WorkingReset.firstLabel p := by cases p <;> rfl

theorem spell_finalW (p : ResetPhase) :
    spellW (finalW p) = Tile.Construction.Prefix.WorkingReset.finalLabel p := by cases p <;> rfl

theorem spell_rEdge (p : ResetPhase) (k : ℕ) :
    spellW (.rEdge p k) = Tile.Construction.Prefix.WorkingReset.edge p k := rfl

/-- The reset serial tile. -/
theorem reset_faces_eq (p : ResetPhase) (i : Fin (points p).length) :
    Tile.Construction.Prefix.WorkingReset.resetTile p i = spellTile (TW (.inl (.inl ⟨p, i⟩))) := by
  funext d
  simp only [Tile.Construction.Prefix.WorkingReset.resetTile, spellTile, TW, inF, inW, outs, ioT,
      ioOut,
    rInF, rInW, rOutF, rOutW, rPrev]
  by_cases h : i.val + 1 < (points p).length
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spell_firstW, spell_rEdge]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spell_firstW, spell_finalW, spell_rEdge]

/-- The reset forks. -/
theorem fork_faces_eq (b : Bool) :
    Tile.Construction.Prefix.WorkingReset.resetFork b = spellTile (TW (.inl (.inr b))) := by
  funext d
  cases b <;>
    simp only [Tile.Construction.Prefix.WorkingReset.resetFork, spellTile, TW, inF, inW, outs, ioT,
        ioOut,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> rfl

/-- The typed return tiles agree with their symbolic input/output normal forms. -/
theorem ret_tile2_eq (a b : Direction 3) (wa wb : Tile.Construction.Prefix.Return.Port)
    (hab : a ≠ b) (e : Direction 3) :
    (Tile.Construction.Prefix.Return.tile2 a wa b wb e).map retW =
      ioT a (retW wa) [(b, retW wb)] e := by
  simp only [Tile.Construction.Prefix.Return.tile2, ioT, ioOut]
  split_ifs <;> simp_all

theorem ret_terminal_low (i : Fin 36) (e : Direction 3) (hi : i.val < 22) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ 5 ≤ i.val := by omega
  rcases hcases with h | h | h | h | h | h
  · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi2 : i = ⟨2, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi3 : i = ⟨3, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi4 : i = ⟨4, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h35 : i.val ≠ 35 := by omega
    have h23 : ¬ 23 ≤ i.val := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : i.val ≤ 21 := by omega
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h35,
      h23, hle4, hle3, hle21, hi, h] using
      (ret_tile2_eq yp ym (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)

theorem ret_terminal_high (i : Fin 36) (e : Direction 3) (hi : 22 ≤ i.val) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 22 ∨ (23 ≤ i.val ∧ i.val < 34) ∨
      i.val = 34 ∨ i.val = 35 := by
    have := i.isLt
    omega
  rcases hcases with h | h | h | h
  · have hi22 : i = ⟨22, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h34 : i.val ≠ 34 := by omega
    have h35 : i.val ≠ 35 := by omega
    have hlt22 : ¬ i.val < 22 := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : ¬ i.val ≤ 21 := by omega
    have hle33 : i.val ≤ 33 := by omega
    have h23 : 23 ≤ i.val := h.1
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h34, h35,
      hlt22, hle4, hle3, hle21, hle33, h23] using
      (ret_tile2_eq zp zm (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)
  · have hi34 : i = ⟨34, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi35 : i = ⟨35, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel

theorem ret_typed_eq : ∀ (r : Tile.Construction.Prefix.Return.Role) (e : Direction 3),
    (Tile.Construction.Prefix.Return.typedFaces r e).map retW =
        ioT (retInF r) (retInW r) (retOuts r) e := by
  intro r e
  cases r with
  | entrance i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.entranceTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | middle i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.middleTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | terminal i =>
      by_cases hi : i.val < 22
      · exact ret_terminal_low i e hi
      · exact ret_terminal_high i e (by omega)
  | fork =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.forkTile,
        retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [retW]

theorem seal_io_swap (a b : Direction 3) (wa wb : W)
    (hab : a ≠ b) (e : Direction 3) :
    (if e = b then some wb else if e = a then some wa else none) =
      ioT a wa [(b, wb)] e := by
  by_cases ha : e = a
  · subst e
    simp [ioT, ioOut, hab]
  · by_cases hb : e = b
    · subst e
      simp [ioT, ioOut, Ne.symm hab]
    · simp [ioT, ioOut, ha, hb]

theorem seal_serial_typed_eq (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length) (e : Direction 3) :
    (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
      ioT (sInF p i) (sInW p i) [(sOutF p i, sOutW p i)] e := by
  have hne : sInF p i ≠ sOutF p i := by
    simpa only [sInF, sOutF, sPrev] using
      Tile.Construction.Prefix.ProbeTailSealGeometryDirections.input_ne_output p i
  have hnormal :
      (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
        (if e = sOutF p i then some (sOutW p i)
         else if e = sInF p i then some (sInW p i) else none) := by
    by_cases hnext : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_pos,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_neg,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
  rw [hnormal]
  exact seal_io_swap _ _ _ _ hne e

/-- The retained seal tiles agree with their symbolic input/output normal forms. -/
theorem seal_typed_eq : ∀ (r : Tile.Construction.Prefix.SealLN.Role) (e : Direction 3),
    (Tile.Construction.Prefix.SealLN.typedFaces r e).map sealW =
        ioT (sealInF r) (sealInW r) (sealOuts r) e := by
  intro r e
  cases r with
  | cap i =>
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
        subst i
        revert e
        decide +kernel
      · simpa only [Tile.Construction.Prefix.SealLN.typedFaces,
          Tile.Construction.Prefix.SealLN.capTile,
          sealInF, sealInW, sealOuts, hi, false_and, ↓reduceIte] using
          seal_serial_typed_eq .cap (Tile.Construction.Prefix.SealLN.capIndex i) e
  | west i =>
      exact seal_serial_typed_eq .west i e
  | head i =>
      exact seal_serial_typed_eq .head i e
  | fork =>
      revert e
      decide +kernel

/-- **Every CHAIN source tile is the spelling of its typed tile.** -/
theorem faces_eq (r : Role) : Tile.Construction.Passes.Lift.ChainStock.faces r =
    spellTile (TW r) := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · exact reset_faces_eq p i
  · exact fork_faces_eq b
  · funext e
    show (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = _
    simp only [spellTile, TW, inF, inW, outs, ← ret_typed_eq, Option.map_map]
    congr 1
    funext p
    exact (spellW_retW p).symm
  · funext e
    show (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = _
    simp only [spellTile, TW, inF, inW, outs, ← seal_typed_eq, Option.map_map]
    congr 1
    funext p
    exact (spellW_sealW p).symm

end Tile.Construction.Prefix.ProbeTailRouteChainTyped



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRoutePt (UnitStep)

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

/-- Every node really carries its input wire. -/
theorem node_input (q : Node) :
    nodeTile q (nodeInF q) = some (spellW (nodeInW q)) := by
  cases q with
  | role r =>
      rw [nodeTile, nodeInF, nodeInW, faces_eq]
      change (ioT (inF r) (inW r) (outs r) (inF r)).map spellW = _
      rw [ioT_in]
      rfl
  | exit => rfl

end Tile.Construction.Prefix.ProbeTailRouteChainReceiver



end

-- source: Tile.Construction.Orientation.RaceRet
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.RaceRet

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Race.Race55Source (Role nativeTile aIn sIn)

open Tile.Construction.Return.Generated (inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Race.Labels (raceTile theta)

open Tile.Construction.Return.RetContact (predOf)

open Tile.Construction.Return.RetLabels (stripped tag)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

attribute [local irreducible] Tile.Construction.Return.RetContact.retCheck

/-- A label with an admissible byte `7` keeps it under a suffix and a frame. -/
theorem not_port_of_byte7 (j : Fin 4) (a t : String) (ha : byte7OK a = true) :
    ¬ Tile.Construction.Seed.RootedNative.portP (Tile.Construction.Frames.Frozen.label j
        (a ++ t)) := by
  rintro ⟨k, hk⟩
  have h := Tile.Construction.Seed.RootedNative.port_char k
  rw [← hk] at h
  have h7 := Tile.Construction.Seed.RootedNative.char7_of_label j _ h
  unfold byte7OK at ha
  cases hx : a.toList[7]? with
  | none => rw [hx] at ha; cases ha
  | some c =>
    rw [hx] at ha
    have hlt : 7 < a.toList.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hx
      cases hx
    rw [String.toList_append, List.getElem?_append_left hlt, hx] at h7
    cases h7
    exact absurd ha (by decide)

end Tile.Construction.Orientation.RaceRet



end

-- source: Tile.Construction.Prefix.SealReceivers
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.SealReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls chainHeads)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (ioT spellTile TW inF inW outs sealInF sealInW sealOuts sOutW sInW)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node recv nodeTile nodeInF nodeInW)

open Tile.Construction.Prefix.SealLN (Role Phase)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- A CHAIN label is a private query head followed by a tail. -/
theorem query_of_chainCls {l : String} (h : ChainCls l) :
    ∃ q : QueryHead, ∃ tail, l = q.text ++ tail := by
  obtain ⟨hd, hh, t, ht⟩ := h
  have key : ∀ q : QueryHead, q.text.toList ++ t = l.toList →
      l = q.text ++ String.ofList t := by
    intro q hq
    calc l = String.ofList l.toList := (String.ofList_toList).symm
      _ = String.ofList (q.text.toList ++ t) := by rw [hq]
      _ = String.ofList q.text.toList ++ String.ofList t := String.ofList_append
      _ = q.text ++ String.ofList t := by rw [String.ofList_toList]
  simp only [chainHeads, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact ⟨.workingReset, _, key .workingReset ht⟩
  · exact ⟨.periodicReturn, _, key .periodicReturn ht⟩
  · exact ⟨.directReturn, _, key .directReturn ht⟩
  · exact ⟨.oddSeal, _, key .oddSeal ht⟩

/-- A CHAIN label begins with `c43-r1-Q`. -/
theorem q_of_chainCls {l : String} (h : ChainCls l) : ∃ tail, l = "c43-r1-Q" ++ tail := by
  obtain ⟨q, tail, rfl⟩ := query_of_chainCls h
  exact ⟨q.qtail ++ tail, by rw [QueryHead.text_eq_qprefix, String.append_assoc]⟩

/-- The designated input wire of a seal role is a CHAIN wire (never the reset entry or the
launch). -/
theorem sealInW_ne (r : Role) : sealInW r ≠ .resetEntry ∧ sealInW r ≠ .launch := by
  cases r with
  | cap i =>
    dsimp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW]
    split_ifs with h0 h1
    · exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
    · exact absurd h1 (by simp [Tile.Construction.Prefix.SealLN.capIndex])
    · exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | west i =>
    dsimp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW]
    split_ifs <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | head i =>
    dsimp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW]
    split_ifs <;> exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | fork => exact ⟨(by intro h; cases h), (by intro h; cases h)⟩

end Tile.Construction.Prefix.SealReceivers



end

-- source: Tile.Construction.Orientation.OddCore
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OddCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tileRaw_reset (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    tileRaw (.reset turn r) = Tile.Construction.Prefix.WorkingResetContact.frameRole turn r := rfl

theorem tileRaw_ret (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    tileRaw (.ret turn r) = Tile.Construction.Prefix.PeriodicReturnContact.frameRole turn r := rfl

theorem tileRaw_seal (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role) :
    tileRaw (.seal turn r) = Tile.Construction.Prefix.SealReceivers.frameRole turn r := rfl

theorem input_reset (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    input (.reset turn r) = turnJ turn (Tile.Construction.Prefix.WorkingResetContact.roleIn r) := by
  simp only [input]

theorem input_ret (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    input (.ret turn r) = turnJ turn (Tile.Construction.Prefix.PeriodicReturnContact.roleIn r) := by
  simp only [input]

theorem input_seal (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role) :
    input (.seal turn r) = turnJ turn (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInF
        r) := by
  simp only [input]

end Tile.Construction.Orientation.OddCore



end

-- source: Tile.Construction.Orientation.ChainAlias
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.ChainAlias

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (inF inW)

open Tile.Construction.Orientation.OddCore (Src tileRaw input tileRaw_reset tileRaw_ret tileRaw_seal input_reset input_ret input_seal)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem reset_inF (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    inF (.inl r) = Tile.Construction.Prefix.WorkingResetContact.roleIn r := by
  rcases r with ⟨p, i⟩ | b
  · rfl
  · rfl

theorem ret_inF (r : Tile.Construction.Prefix.Return.Role) :
    inF (.inr (.inl r)) = Tile.Construction.Prefix.PeriodicReturnContact.roleIn r := by
  cases r with
  | entrance i =>
    change Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInF (.entrance i) =
        Tile.Construction.Prefix.PeriodicReturnContact.entIn i
    revert i; decide
  | middle i =>
    change Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInF (.middle i) =
        Tile.Construction.Prefix.PeriodicReturnContact.midIn i
    revert i; decide
  | terminal i =>
    change Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInF (.terminal i) =
        Tile.Construction.Prefix.PeriodicReturnContact.termIn i
    revert i; decide
  | fork => rfl

theorem ofChain_tile (turn : Fin 4) (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    tileRaw (ofChain turn r) = Tile.Construction.Frames.Frozen.tile turn
        (Tile.Construction.Passes.Lift.ChainStock.faces r) := by
  rcases r with r | r | r
  · rw [ofChain, tileRaw_reset]; rfl
  · rw [ofChain, tileRaw_ret]; rfl
  · rw [ofChain, tileRaw_seal]; rfl

theorem ofChain_input (turn : Fin 4) (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    input (ofChain turn r) = turnJ turn (inF r) := by
  rcases r with r | r | r
  · rw [ofChain, input_reset, reset_inF]
  · rw [ofChain, input_ret, ret_inF]
  · rw [ofChain, input_seal]; rfl

theorem firstW_ne_launch (p : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Tile.Construction.Prefix.ProbeTailRouteChainTyped.firstW p ≠ .launch := by
  cases p <;> (intro h; cases h)

theorem inW_ne_launch : ∀ r : Tile.Construction.Passes.Lift.ChainStock.Role, inW r ≠ .launch
  | .inl (.inl ⟨p, i⟩) => by
      change Tile.Construction.Prefix.ProbeTailRouteChainTyped.rInW p i ≠ _
      unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.rInW
      split_ifs
      · exact firstW_ne_launch p
      · intro h; cases h
  | .inl (.inr b) => by
      change (if b then W.rTailFork else W.rArrive) ≠ _
      cases b <;> (intro h; cases h)
  | .inr (.inl r) => by
      change Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInW r ≠ _
      cases r <;> dsimp only [Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInW] <;>
        (try split_ifs) <;> (intro h; cases h)
  | .inr (.inr r) => (Tile.Construction.Prefix.SealReceivers.sealInW_ne r).2

theorem resetEntry_byte7 : Tile.Construction.Orientation.RaceRet.byte7OK (spellW .resetEntry) =
    true := by
  decide

/-- The spelled input wire of every CHAIN role has an admissible byte `7`. -/
theorem inW_byte7 (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    Tile.Construction.Orientation.RaceRet.byte7OK (spellW (inW r)) = true := by
  rcases Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_classification (inW r) with
      h | h | h
  · obtain ⟨tail, ht⟩ := Tile.Construction.Prefix.SealReceivers.q_of_chainCls h
    rw [ht]
    unfold Tile.Construction.Orientation.RaceRet.byte7OK
    rw [String.toList_append, List.getElem?_append_left (by decide)]
    decide
  · rw [h]; exact resetEntry_byte7
  · exact absurd h (inW_ne_launch r)

/-- **The input face of a framed CHAIN role is not a port face.** -/
theorem chain_not_port (turn : Fin 4) (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (ofChain turn r))
        (input (ofChain turn r)) := by
  rintro ⟨hz, l, hl, hport⟩
  rw [← hz, ofChain_tile, ofChain_input, tile_face] at hl
  have hf := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_input (.role r)
  change Tile.Construction.Passes.Lift.ChainStock.faces r (inF r) = some (spellW (inW r)) at hf
  rw [hf, Option.map_some] at hl
  cases hl
  have h := Tile.Construction.Orientation.RaceRet.not_port_of_byte7 turn (spellW (inW r)) ""
      (inW_byte7 r)
  rw [String.append_empty] at h
  exact h hport

theorem hinOK_reset (turn : Fin 4) (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.reset turn r))
        (input (.reset turn r)) :=
  chain_not_port turn (.inl r)

theorem hinOK_ret (turn : Fin 4) (r : Tile.Construction.Prefix.Return.Role) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.ret turn r)) (input (.ret turn r)) :=
  chain_not_port turn (.inr (.inl r))

theorem hinOK_seal (turn : Fin 4) (r : Tile.Construction.Prefix.SealLN.Role) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.seal turn r)) (input (.seal turn r)) :=
  chain_not_port turn (.inr (.inr r))

end Tile.Construction.Orientation.ChainAlias



end

-- source: Tile.Construction.Orientation.OrientationCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem hinOK_odd_proof : ∀ s : Tile.Construction.Orientation.OddCore.Src,
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.odd s)) (input (.odd s))
  | .station turn s b k hk => Tile.Construction.Orientation.StationPort.hinOK_station turn s b k hk
  | .reset turn r => Tile.Construction.Orientation.ChainAlias.hinOK_reset turn r
  | .ret turn r => Tile.Construction.Orientation.ChainAlias.hinOK_ret turn r
  | .seal turn r => Tile.Construction.Orientation.ChainAlias.hinOK_seal turn r

end Tile.Construction.Orientation.OrientationCertificate



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.OrientationCertificate in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ s : Tile.Construction.Orientation.OddCore.Src,
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.odd s)) (input (.odd s)) :=
  @Tile.Construction.Orientation.OrientationCertificate.hinOK_odd_proof
end
