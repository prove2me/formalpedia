-- Prove2me | Definitions.hex_9b.hex_b6.Def_Tile_Construction_Passes_Fan_Level
-- name    : Tile_Construction_Passes_Fan_Level
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T02:04:03.482403+00:00
-- url     : https://prove2.me/theorems/9bb6ddc4-e77e-52c7-82a8-38d1f2d7c26b
-- title:
--   Tile.Construction.Passes.Fan.Level
-- statement:
--   The FAN as a grid level (colored one-step proof §4.6, FAN part).
--
--   Definition layer of module `Tile.Construction.Passes.Fan.Level` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Level.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Definitions.hex_6e.hex_7e.Def_Tile_Construction_Passes_Lift_Lift1StationShear
import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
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
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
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
import Init.Data.String.Lemmas.Splits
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
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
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
import Init.System.IO
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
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
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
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
import Mathlib.Data.Nat.Size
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false

set_option Elab.async false

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

/-- The cells of a list of moves. -/
def pts {α : Type} (l : List (Position 3 × α)) : List Pt := l.map fun m => toPt m.1

/-- The three representative control states of the station cells. -/
def repState : Fin 3 → Tile.Construction.Passes.Fan.Core.State
  | 0 => .header
  | 1 => .data false 4
  | 2 => .data true 4

/-- The class of a control state for the station cells. -/
def stateClass (s : Tile.Construction.Passes.Fan.Core.State) : Fin 3 :=
  if s = .data false 4 then 1 else if s = .data true 4 then 2 else 0

/-- The bits of a FAN column: read bit and state class. -/
def fanDom : List Bits :=
  [(false, false, 0), (false, false, 1), (false, false, 2),
   (true, false, 0), (true, false, 1), (true, false, 2)]

/-- **The FAN toward `bay` at parity `p` as a level.** -/
def fanLevel (p : Bool) (bay : Fin 3) : LevelData where
  dom := fanDom
  S := fun d => pts (Tile.Construction.Passes.Fan.Station.stationPiece p (repState d.2.2) d.1)
  Lst := pts (Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset 0 p 1)
  NL := pts (Tile.Construction.Passes.Fan.Route.segmentPiece p false 1)
  Fst := pts ((Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead 0 p).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1)) ++
          [(-1, 18, Tile.Construction.Passes.Fan.Core.bayZ bay)]

end Tile.Construction.Passes.Fan.Level

namespace Tile.Construction.Passes.Fan.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Checker.SegmentBoxes (Box Cover inBoxB segBox cornerBoxes segsOf apartAllB)

/-- The head corners of the FAN at column `-1`. -/
def headCs : List Pt :=
  Tile.Construction.Passes.Fan.Route.headFirstCorners (-1) ++
    Tile.Construction.Passes.Fan.Route.headBayCorners (-1) (-1) (-21) ++
    Tile.Construction.Passes.Fan.Route.headBayCorners (-1) (-22) (-42)

def gate (bay : Fin 3) : Pt := (-1, 18, Tile.Construction.Passes.Fan.Core.bayZ bay)

def segsFst (bay : Fin 3) : List Box := cornerBoxes headCs ++ [segBox (gate bay) (gate bay)]

/-- The boxes of route segment `1` (`first` selects the first segment's lower corners). -/
def segsSeg (first : Bool) : List Box :=
  cornerBoxes (Tile.Construction.Passes.Fan.Route.lowerCorners first 31) ++
    [segBox (31 - 2, 8, 5) (31 - 31, 8, 5), segBox (31 - 32, 8, 5) (31 - 32, 8, 5)]

/-- The corners of the reset tail at column `31`. -/
def tailCs : List Pt := [(31, 2, 0), (31, 2, 5), (32, 2, 5), (32, 8, 5), (31, 8, 5)]

def segsLst : List Box := cornerBoxes tailCs ++ [segBox (31, 8, 5) (31, 8, 5)] ++ segsSeg true

/-- The guide corners (`Tile.Construction.Passes.Fan.StructuralGuide.guidePoints` is their
polyline). -/
def guideCs : List Pt :=
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

/-- The boxes of a station with read bit `b` and written bits `w`. -/
def segsStation (p b : Bool) (w : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List Box :=
  segsOf ((Tile.Construction.Passes.Fan.Positions.readerPositions b).map toPt) ++
  segsOf ((Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b w.1).map toPt) ++
  cornerBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners w) ++
  segsOf ((Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p w.1).map toPt) ++
  cornerBoxes guideCs ++ [segBox (31, 1, 0) (31, 1, 0)]

def segsS (p : Bool) (d : Bits) : List Box :=
  segsStation p d.1 (Tile.Construction.Passes.Fan.StructuralMachine.output (repState d.2.2) d.1)

/-- Normalized station boxes of the FUP generator. -/
def fupSegsS (p : Bool) (d : Bits) : List Box :=
  (Tile.Geometry.Shear.shearBoxes
    (Tile.Construction.Passes.Lift.Lift1StationShear.stBoxes (if p then .odd else .even) d.1
        d.1)).map
    fun ab => segBox ab.1 ab.2

def fupSegsLst : List Box :=
  (Tile.Construction.Passes.Lift.Lift1RouteJ.boxT ++
      (Tile.Construction.Passes.Lift.Lift1RouteJ.boxLo true ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.boxW)).map
    fun ab => segBox ab.1 ab.2

def fupSegsNL : List Box :=
  (Tile.Construction.Passes.Lift.Lift1RouteJ.boxLo false ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.boxW).map fun ab => segBox ab.1 ab.2

def fupSegsFst : List Box := Tile.Construction.Passes.Lift.Lift1RouteJ.boxH.map fun ab =>
    segBox ab.1 ab.2

end Tile.Construction.Passes.Fan.Level.Boxes

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Boxes

end Tile.Construction.Passes.Fan.Level


