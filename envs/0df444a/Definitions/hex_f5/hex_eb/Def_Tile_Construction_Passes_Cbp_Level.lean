-- Prove2me | Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
-- name    : Tile_Construction_Passes_Cbp_Level
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:31:27.084605+00:00
-- url     : https://prove2.me/theorems/f5eb3578-e0a7-458e-860b-666d91b98dd5
-- title:
--   Tile.Construction.Passes.Cbp.Level
-- statement:
--   The CBP rows as grid levels (colored one-step proof §4.6, CBP part).
--
--   Definition layer of module `Tile.Construction.Passes.Cbp.Level` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/Level.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_08.hex_7f.Def_Tile_Construction_Passes_Cbp_GridNodup
import Definitions.hex_29.hex_08.Def_Tile_Construction_Passes_Fup_StockCodes_grp
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- Lattice point of a position. -/
def toPt (p : Position 3) : Pt := (p 0, p 1, p 2)

/-- The slot points of a CBP station. -/
def slotPts (side : Fin 4) (odd b bp : Bool) : List Pt :=
  ((cbpData side odd).slots b bp).map fun s => toPt s.1

/-- The keyed-return pieces in column coordinates (`sh k` puts piece `k` at column `k - 1`
plus `x = 31`). -/
def retShift : Pt := (31, 0, 0)

/-- The last-column component: extra, tail, first lower segment. -/
def cbpLst : List Pt :=
  (31, 2, 0) :: (Tile.Construction.Passes.Out.BtermLiftJ.tailC.map (· + retShift) ++
    (Tile.Construction.Passes.Out.BtermLiftJ.segC .first).map (· + retShift))

/-- The not-last component: a middle lower segment. -/
def cbpNL : List Pt := (Tile.Construction.Passes.Out.BtermLiftJ.segC .middle).map (· + retShift)

/-- The first-column component: the head path (`sh 0 = (-1,0,0)`). -/
def cbpFst : List Pt := (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map Prod.fst).map
    (· + (-1, 0, 0))

/-- The bits of a CBP column: read bit, written bit. -/
def cbpDom : List Bits :=
  [(false, false, 0), (false, true, 0), (true, false, 0), (true, true, 0)]

/-- **A CBP row as a level.** -/
def cbpLevel (odd : Bool) : LevelData where
  dom := cbpDom
  S := fun d => slotPts 0 odd d.1 d.2.1
  Lst := cbpLst
  NL := cbpNL
  Fst := cbpFst

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

/-- Reader corners through the read-bit choice. -/
def readerCorners (b : Bool) : List Pt :=
  let y : Int := if b then 3 else -1
  let c : Int := if b then 2 else 0
  [(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0),
    (2, c, 0), (1, c, 0), (1, y, 0), (0, y, 0)]

open Tile.Geometry.Segments (axisSegment polyFrom)

/-- Store and return corners, including the odd station's elbow. -/
def storeCorners (odd b bp : Bool) : List Pt :=
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  if odd then
    [(0, y, 1), (-1, y, 1), (-1, y, 2), (-1, h, 2), (-1, h, 1),
      (2, h, 1), (2, h, 0), (4, h, 0), (4, h, 3), (4, 20, 3),
      (5, 20, 3), (5, 1, 3), (5, 1, 0)]
  else
    [(0, y, 2), (0, h, 2), (2, h, 2), (2, h, 0), (3, h, 0)] ++
      (if bp then [(3, 19, 0)] else []) ++
      [(3, 19, 3), (3, 1, 3), (3, 1, 0)]

/-- The guide corners shared by all CBP stations. -/
def guideCorners : List Pt :=
  [(12, 1, 0), (12, 6, 0), (12, 6, 7), (31, 6, 7), (31, 9, 7),
    (31, 9, 6), (31, 7, 6), (26, 7, 6), (26, 7, 0), (26, 1, 0), (31, 1, 0)]

def stationCorners (odd b bp : Bool) : List Pt :=
  readerCorners b ++ storeCorners odd b bp ++ guideCorners

def segsS (odd : Bool) (d : Bits) : List Box :=
  cornerBoxes (stationCorners odd d.1 d.2.1)

/-- Corners of the last return component in column coordinates. -/
def lastCorners : List Pt :=
  [(31, 2, 0), (31, 2, 5), (32, 2, 5), (32, 8, 5), (31, 8, 5), (31, 8, 4), (31, 9, 4),
    (30, 9, 4), (30, 9, 9), (30, 18, 9), (30, 18, 1), (32, 18, 1), (32, 18, -1), (30, 18, -1),
    (30, 8, -1), (30, 8, 5), (-1, 8, 5)]

/-- Corners of the middle return component in column coordinates. -/
def middleCorners : List Pt :=
  [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 19, 9), (30, 19, 0), (31, 19, 0),
    (31, 19, -1), (30, 19, -1), (30, 8, -1), (30, 8, 5), (-1, 8, 5)]

/-- Corners of the head return component in column coordinates. -/
def headCorners : List Pt :=
  [(-1, 8, 6), (-3, 8, 6), (-3, 8, 11), (-3, 24, 11), (-3, 24, 4), (-3, 25, 4), (1, 25, 4),
    (1, 25, -1), (-1, 25, -1), (-1, 18, -1), (-1, 18, 0)]

def segsFst : List Box := cornerBoxes headCorners

def segsNL : List Box := cornerBoxes middleCorners

def segsLst : List Box := cornerBoxes lastCorners

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- **A CBP row as corner geometry.** Each component of `cbpLevel` written as the polyline of its
corners (`Boxes.stationCorners`, `Boxes.lastCorners`, `Boxes.middleCorners`, `Boxes.headCorners`).
The level and pair checks are stated on this level, which reads no generated station table;
`cbpGeom_eq` identifies it with the installed level through `Boxes.slotPts_polyline` and the three
return polylines. -/
def cbpGeom (odd : Bool) : LevelData where
  dom := cbpDom
  S := fun d => Tile.Checker.SegmentBoxes.polyline (Boxes.stationCorners odd d.1 d.2.1)
  Lst := Tile.Checker.SegmentBoxes.polyline Boxes.lastCorners
  NL := Tile.Checker.SegmentBoxes.polyline Boxes.middleCorners
  Fst := Tile.Checker.SegmentBoxes.polyline Boxes.headCorners

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- The column coupling of two consecutive CBP rows: written bit below = read bit above. -/
def writeRead (d d' : Bits) : Bool := d.2.1 == d'.1

end Tile.Construction.Passes.Cbp.Level


