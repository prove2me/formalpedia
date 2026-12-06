-- Prove2me | Definitions.hex_6e.hex_7e.Def_Tile_Construction_Passes_Lift_Lift1StationShear
-- name    : Tile_Construction_Passes_Lift_Lift1StationShear
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:44:31.57832+00:00
-- url     : https://prove2.me/theorems/6e7e0067-57d4-4584-9446-a816c213af44
-- title:
--   Tile.Construction.Passes.Lift.Lift1StationShear
-- statement:
--   The LIFT_1 station cells, piece by piece.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.Lift1StationShear` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lift1StationShear.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_60.hex_b5.Def_Tile_Construction_Passes_Lift_Lift1JBase
import Definitions.hex_97.hex_61.Def_Tile_Geometry_Shear
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1StationShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Geometry.Segments (Covers InBox pieceBoxes inBox_self)

open Tile.Geometry.Shear

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt MoveL LL P3 Ent annotate ents stationL stationPieceL nativeStationPieceL readerPieceL nativeStorePieceL rawStorePieceL nativeReturnPieceL nativeReturnPathL loPieceL guidePieceL forkTileL storeBridgeL returnBridgeL shearMovesL shearGoL shiftedL crossesUpL crossesDownL crossedGlueL beforeBridgeL afterBridgeL bridgeMovesL)

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown)

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint)

/-- The cell of a local move. -/
def cellL (m : MoveL) : Pt := P3 m.1

/-- The reader cells. -/
def readerC (b : Bool) : List Pt :=
  [(-1, 1, 1), (0, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0),
   (2, if b then 2 else 0, 0), (1, if b then 2 else 0, 0), (1, if b then 3 else -1, 0)]

/-- The cells of the store start. -/
def startC (p : Parity) (b : Bool) : List Pt :=
  [(0, sourceStartY b, 0)] ++
    (if p = .odd then [(-1, sourceStartY b, 0)] else []) ++
    [(storeX p, sourceStartY b, 1), (storeX p, sourceStartY b, 2)]

/-- The cells of the store column's north run. -/
def runC (p : Parity) (b w : Bool) : List Pt :=
  (List.finRange (northRunCount b w)).map fun i =>
    (storeX p, sourceStartY b + 1 + (i.val : ℤ), 2)

/-- The cells of the store terminal. -/
def termC (p : Parity) (w : Bool) : List Pt :=
  if p = .odd then
    [(-1, sourceStoreY w, 2), (-1, sourceStoreY w, 1), (0, sourceStoreY w, 1),
     (1, sourceStoreY w, 1), (2, sourceStoreY w, 1), (2, sourceStoreY w, 0)]
  else
    [(0, sourceStoreY w, 2), (1, sourceStoreY w, 2), (2, sourceStoreY w, 2),
     (2, sourceStoreY w, 1), (2, sourceStoreY w, 0)]

/-- The store bridge cell in front of a lifted source cell. -/
def preS (p : Parity) (w : Bool) (m : MoveL) : List Pt :=
  if m.1 = pos (storeX p) (sourceStoreY w) 2 then [(storeX p, sourceStoreY w, 2)] else []

/-- The lifted store cells with the store bridge. -/
def storeC (p : Parity) (b w : Bool) : List Pt :=
  (rawStorePieceL p b w).flatMap fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []

/-- The return bridge cell after a lifted return cell. -/
def postR (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) : List Pt :=
  if crossesDown p w i then [(if p = .odd then 5 else 3, sourceStoreY w, 3)] else []

/-- The lifted return cells with the return bridge. -/
def retC (p : Parity) (w : Bool) : List Pt :=
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i

/-- The LO tail cells. -/
def loC (p : Parity) : List Pt :=
  if p = .odd then [(7, 1, 0)] else [(5, 1, 0), (6, 1, 0), (7, 1, 0)]

/-- The guide cells. -/
def guideC : List Pt := (List.finRange 63).map thisPoint

/-- The guide corners (`Tile.Construction.Passes.Fan.StructuralGuide.guidePoints`). -/
def guideCorners : List Pt :=
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

/-- Point boxes of a cell list. -/
def pts (L : List Pt) : List (Pt × Pt) := L.map fun q => (q, q)

/-- The boxes of the source store cells. -/
def rawStoreB (p : Parity) (b w : Bool) : List (Pt × Pt) :=
  pts (startC p b) ++ [upBox (storeX p) (sourceStartY b + 1) 2 (northRunCount b w)] ++
    pts (termC p w)

/-- The boxes of the source return cells. -/
def rawReturnB (p : Parity) (w : Bool) : List (Pt × Pt) :=
  if p = .odd then
    pts ([(3, sourceStoreY w, 0), (4, sourceStoreY w, 0), (4, sourceStoreY w, 1),
        (4, sourceStoreY w, 2), (4, sourceStoreY w, 3)] ++
        (List.range (19 - sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), sourceStoreY w + 1 + (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      [downBox 5 18 3 18] ++ pts [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)]
  else
    pts ((if w then [(3, sourceStoreY w, 0), (3, 17, 0), (3, 18, 0)]
        else [(3, sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      [downBox 3 17 3 17] ++ pts [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)]

/-- **The boxes of the unsheared LIFT_1 station** of shape `(p, b, w)`. -/
def stBoxes (p : Parity) (b w : Bool) : List (Pt × Pt) :=
  pts (readerC b) ++
    ((rawStoreB p b w).map (nsB (sourceStoreY w)) ++
      [((storeX p, sourceStoreY w, 2), (storeX p, sourceStoreY w, 2))]) ++
    (((rawReturnB p w).map (nsB (sourceStoreY w)) ++
      [((if p = .odd then 5 else 3, sourceStoreY w, 3),
        (if p = .odd then 5 else 3, sourceStoreY w, 3))]) ++ pts (loC p)) ++
    pieceBoxes guideCorners ++ [((31, 1, 0), (31, 1, 0))]

end Tile.Construction.Passes.Lift.Lift1StationShear


