-- Prove2me | Definitions.hex_6e.hex_33.Def_Tile_Construction_Prefix_PathGeometry
-- name    : Tile_Construction_Prefix_PathGeometry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:28:37.547833+00:00
-- url     : https://prove2.me/theorems/6e33a93e-bc4b-49b0-a8f0-9efa63f18c78
-- title:
--   Tile.Construction.Prefix.PathGeometry
-- statement:
--   Structural geometry of the Q6SER source polylines.
--
--   Definition layer of module `Tile.Construction.Prefix.PathGeometry` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PathGeometry.lean

import Definitions.hex_8d.hex_a1.Def_Tile_Construction_Prefix_ProbeGuide_grp
import Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Removing the initial waypoint leaves exactly the half-open segments between
successive source waypoints. The segment interpolator stays opaque in this
identity, so a long source path is joined at its waypoint boundaries. -/
theorem polyline_drop_one_eq_pairSegments (ps : List Pt) :
    (polyline ps).drop 1 =
      (ps.zip ps.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  induction ps with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest =>
          simpa only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero,
            List.tail_cons, List.zip_cons_cons, List.flatMap_cons] using
            congrArg (fun xs => axisSegment a b ++ xs) ih

/-- The closed coordinate box spanned by two source waypoints (`Tile.Geometry.Segments.InBox`).
Source segments use a half-open subset of this box; `axisSegment_ne_start` records that cut. -/
abbrev InBox : Pt → Pt → Pt → Prop := Tile.Geometry.Segments.InBox

/-- The first integer step selected by the source interpolator
(`Tile.Geometry.Segments.firstStep`). -/
abbrev firstStep : Pt → Pt → Pt := Tile.Geometry.Segments.firstStep

/-- Every interpolated cell lies in the box from the first unit step to the endpoint. -/
theorem axisSegment_inHalfBox (a b q : Pt) (hq : q ∈ axisSegment a b) :
    InBox (firstStep a b) b q :=
  Tile.Geometry.Segments.axisSegment_inHalfBox a b q hq

/-- The tight half-open cell boxes of two source segments are disjoint
(`Tile.Geometry.Segments.SegmentApart`). -/
abbrev SegmentApart : Pt × Pt → Pt × Pt → Prop := Tile.Geometry.Segments.SegmentApart

/-- The marker's original nine source corners, preceded by the LO waypoint.
Adding LO makes role zero the first half-open cell rather than dropping it. -/
def markerCorners : List Pt :=
  [(7,1,0), (7,1,-1), (7,1,-16), (-3,1,-16), (-3,18,-16),
   (-4,18,-16), (-4,0,-16), (8,0,-16), (8,0,-1), (8,1,-1)]

/-- The guide's thirteen original source waypoints, from LO through the fork. -/
def guideCorners : List Pt :=
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

end Tile.Construction.Prefix.PathGeometry


