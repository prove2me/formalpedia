-- Prove2me | Definitions.hex_13.hex_e3.Def_Tile_Construction_Passes_Fup_Level
-- name    : Tile_Construction_Passes_Fup_Level
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:37:51.112811+00:00
-- url     : https://prove2.me/theorems/13e33ed8-c886-4f2f-9600-f1135548fe96
-- title:
--   Tile.Construction.Passes.Fup.Level
-- statement:
--   The FUP passes as grid levels (colored one-step proof §4.6, FUP part).
--
--   Definition layer of module `Tile.Construction.Passes.Fup.Level` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Level.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c3.hex_17.Def_Tile_Construction_Passes_Fup_RouteTables
import Definitions.hex_6e.hex_7e.Def_Tile_Construction_Passes_Lift_Lift1StationShear
import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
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

namespace Tile.Construction.Passes.Fup.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt cbpLevel writeRead)

/-- The cells of a FUP entry table. -/
def entryPts (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) : List Pt :=
  t.map fun e => toPt (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry e).1

/-- The bits of a FUP column: its read bit. -/
def fupDom : List Bits := [(false, false, 0), (true, false, 0)]

/-- **FUP pass `j` at parity `p` as a level.** -/
def fupLevel (j : Fin 9) (p : Bool) : LevelData where
  dom := fupDom
  S := fun d => entryPts (Tile.Construction.Passes.Fup.Tables.stationTable j p d.1)
  Lst := entryPts (Tile.Construction.Passes.Fup.RouteTables.prefixTable j p) ++
    entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable j p true)
  NL := entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable j p false)
  Fst := entryPts (Tile.Construction.Passes.Fup.RouteTables.headTable j p)

/-- The column coupling of two passes: the same read bit. -/
def readRead (d d' : Bits) : Bool := d.1 == d'.1

/-- The cells of the pass-`0` station table (the representative for every pass). -/
def stationPts0 (p b : Bool) : List Pt := entryPts
    (Tile.Construction.Passes.Fup.Tables.stationTable 0 p b)

/-- The cells of the pass-`0` return prefix. -/
def prefixPts0 (p : Bool) : List Pt :=
    entryPts (Tile.Construction.Passes.Fup.RouteTables.prefixTable 0 p)

/-- The cells of the pass-`0` segments. -/
def segPts0 (p east : Bool) : List Pt := entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable
    0 p east)

/-- The cells of the pass-`0` head. -/
def headPts0 (p : Bool) : List Pt := entryPts (Tile.Construction.Passes.Fup.RouteTables.headTable 0
    p)

section Covers

open Tile.Geometry.Segments (Covers InReg BoxesShiftApart)

/-- FUP level built directly from the station and route rules. -/
def fupGeom (p : Bool) : LevelData :=
    { dom := fupDom
      S := fun d => (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) d.1
                      d.1).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL
      Lst := Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            Tile.Construction.Passes.Lift.Lift1RouteJ.cellR
      NL := (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR
      Fst := Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR }

/-- A box with its corners ordered coordinatewise. -/
def normBox (bx : Pt × Pt) : Pt × Pt :=
  ((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1, min bx.1.2.2 bx.2.2.2),
    (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1, max bx.1.2.2 bx.2.2.2))

end Covers

end Tile.Construction.Passes.Fup.Level


