-- Prove2me | Definitions.hex_93.hex_77.Def_Tile_Construction_Select_Station
-- name    : Tile_Construction_Select_Station
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:04:23.97025+00:00
-- url     : https://prove2.me/theorems/93772035-def7-4a74-91ba-956d8c6066d7
-- title:
--   Tile.Construction.Select.Station
-- statement:
--   The BF station shapes as corner polylines.
--
--   Definition layer of module `Tile.Construction.Select.Station` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Station.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
import Definitions.hex_95.hex_1a.Def_Tile_Construction_Select_BF0oGenerated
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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

namespace Tile.Construction.Select.Select.BFStation

open Tile.Geometry

open Tile.Geometry.Segments (Pt polyline polyFrom segPairs pieceBoxes InBox Covers covers_polyline)

open Tile.Checker.TreeStock (tripleKey)

/-- Reader corners through the read-bit choice `b`. -/
def readerCorners (b : Bool) : List Pt :=
  let y : Int := if b then 3 else -1
  let c : Int := if b then 2 else 0
  [(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0),
    (2, c, 0), (1, c, 0), (1, y, 0), (0, y, 0)]

/-- Store and return corners of the stock of parity `odd` (before the elbow). -/
def storeCorners (odd b bp : Bool) : List Pt :=
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  if odd then
    [(-1, y, 0), (-1, y, 2), (-1, h, 2), (-1, h, 1),
      (2, h, 1), (2, h, 0), (4, h, 0), (4, h, 3), (4, 20, 3),
      (5, 20, 3), (5, 1, 3), (5, 1, 0)]
  else
    [(0, y, 2), (0, h, 2), (2, h, 2), (2, h, 0), (3, h, 0)] ++
      (if bp then [(3, 19, 0)] else []) ++
      [(3, 19, 3), (3, 1, 3), (3, 1, 0)]

/-- The guide corners shared by all shapes. -/
def guideCorners : List Pt :=
  [(12, 1, 0), (12, 6, 0), (12, 6, 7), (31, 6, 7), (31, 9, 7),
    (31, 9, 6), (31, 7, 6), (26, 7, 6), (26, 7, 0), (26, 1, 0), (31, 1, 0)]

/-- The corners of shape `(b, bp)` of the stock of parity `odd`. -/
def stationCorners (odd b bp : Bool) : List Pt :=
  readerCorners b ++ storeCorners odd b bp ++ guideCorners

/-- The index of the fork (the choice slot): the last reader corner for `b = false`, the
read-bit branch cell `(2, 2, 0)` for `b = true`. -/
def forkIdx (b : Bool) : ℕ := if b then 5 else 8

/-- The entry modes of a shape: `Mode.choice` at the fork, `Mode.plain` elsewhere. -/
def modeRule (odd b bp : Bool) : List Mode :=
  (List.replicate (polyline (stationCorners odd b bp)).length Mode.plain).set (forkIdx b)
    Mode.choice

/-- The station stock of parity `odd` on side `0`. -/
def stock : Bool → Data
  | false => BF.data
  | true => BF0o.data

/-- `Data.geomB` on a coordinate triple. -/
def geomPt (q : Pt) : Bool :=
  decide (-1 ≤ q.1) && decide (q.1 ≤ 31) &&
  (!(decide (q.1 = -1)) || (decide (q.2.2 ≤ 2) && !(decide (q = (-1, 1, 0))))) &&
  (!(decide (q.1 = 31)) || decide (q = (31, 1, 0)) || decide (6 ≤ q.2.2))

/-- The extent test on a box: every cell of the box passes `geomPt`. -/
def geomBox (bx : Pt × Pt) : Bool :=
  let x0 := min bx.1.1 bx.2.1
  let x1 := max bx.1.1 bx.2.1
  let y0 := min bx.1.2.1 bx.2.2.1
  let y1 := max bx.1.2.1 bx.2.2.1
  let z0 := min bx.1.2.2 bx.2.2.2
  let z1 := max bx.1.2.2 bx.2.2.2
  decide (-1 ≤ x0) && decide (x1 ≤ 31) &&
  (!(decide (x0 = -1)) ||
    (decide (z1 ≤ 2) && !(decide (y0 ≤ 1 ∧ 1 ≤ y1 ∧ z0 ≤ 0 ∧ 0 ≤ z1)))) &&
  (!(decide (x1 = 31)) || (decide (y0 = 1 ∧ y1 = 1 ∧ z0 = 0 ∧ z1 = 0)) || decide (6 ≤ z0))

end Tile.Construction.Select.Select.BFStation


