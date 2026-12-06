-- Prove2me | Definitions.hex_8c.hex_1a.Def_Tile_Construction_Passes_Delay_RouteForcing_grp
-- name    : Tile_Construction_Passes_Delay_RouteForcing_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:21:33.283721+00:00
-- url     : https://prove2.me/theorems/8c1a87d1-0d4c-409a-8473-27fa182fc19a
-- title:
--   Passes.Delay.RouteForcing and 56 more modules
-- statement:
--   Definition layer of 57 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Fan.MiddleWestJoint`, `Tile.Construction.Passes.Fan.LowerWestJoint`, `Tile.Construction.Passes.Fan.MiddleForkLowerFibre`, `Tile.Construction.Passes.Fan.MiddlePolyline`, `Tile.Construction.Passes.Fan.WestForkJoint`, `Tile.Construction.Passes.Fan.MiddleSegmentIdentity`, `Tile.Construction.Passes.Fan.HeadPolyline`, `Tile.Construction.Passes.Fan.LowerPolyline`, `Tile.Construction.Passes.Fan.MiddleWestForkJoint`, `Tile.Construction.Passes.Delay.GuideRoute`, `Tile.Construction.Passes.Fan.ReturnGuide`, `Tile.Construction.Passes.Delay.PrefixIndexed`, `Tile.Construction.Passes.Delay.RouteFacts`, `Tile.Construction.Passes.Delay.PrefixGeometry`, `Tile.Construction.Passes.Delay.SegmentGeometry`, `Tile.Construction.Passes.Delay.Cube`, `Tile.Construction.Passes.Out.OutgoingLegs`, `Tile.Construction.Passes.Fan.TerminalFirst`, `Tile.Construction.Passes.Fan.MiddleForkLowerStep`, `Tile.Construction.Passes.Out.WholeReceiver`, `Tile.Construction.Passes.Fan.HeadForkSteps`, `Tile.Construction.Passes.Fan.HeadLocal`, `Tile.Construction.Passes.Fan.HeadRanges`, `Tile.Construction.Passes.Fan.ReleaseForkJoint`, `Tile.Construction.Passes.Fan.MiddleSteps`, `Tile.Construction.Passes.Fan.MiddleWestRoute`, `Tile.Construction.Passes.Fan.LowerSteps`, `Tile.Construction.Passes.Fan.WestRoute`, `Tile.Construction.Passes.Delay.SegmentRoute`, `Tile.Construction.Passes.Delay.SegmentStarts`, `Tile.Construction.Passes.Delay.SegmentIndexedGeometry`, `Tile.Construction.Passes.Delay.GuideEntrance`, `Tile.Construction.Passes.Delay.Driver`, `Tile.Construction.Passes.Delay.StoreBridge0`, `Tile.Construction.Passes.Delay.ReturnIndexed`, `Tile.Construction.Passes.Delay.StoreRunRoute`, `Tile.Construction.Passes.Delay.GuideFork`, `Tile.Construction.Passes.Delay.StoreRun`, `Tile.Construction.Passes.Delay.Positions`, `Tile.Construction.Passes.Delay.StoreBridge`, `Tile.Construction.Passes.Fan.TerminalSecond`, `Tile.Construction.Passes.Fan.ReleaseTailFork`, `Tile.Construction.Passes.Fan.ReleaseLowerHandoff`, `Tile.Construction.Passes.Fan.MiddleWestFullRoute`, `Tile.Construction.Passes.Fan.LowerWestRoute`, `Tile.Construction.Passes.Tdm.RouteOrder`, `Tile.Construction.Passes.Delay.ContinuingIndexed`, `Tile.Construction.Passes.Delay.SegmentIndexed`, `Tile.Construction.Passes.Delay.ReturnRoute`, `Tile.Construction.Passes.Delay.Delay`, `Tile.Construction.Passes.Delay.StoreCorner`, `Tile.Construction.Passes.Fan.LowerWestConsumer`, `Tile.Construction.Passes.Delay.SegmentConsumer`, `Tile.Construction.Passes.Delay.RouteDriver`, `Tile.Construction.Passes.Delay.PassRouteRun`, `Tile.Construction.Passes.Delay.PassRouteNorth`, `Tile.Construction.Passes.Delay.RouteForcing`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/MiddleWestJoint.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/LowerWestJoint.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/MiddleForkLowerFibre.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/MiddlePolyline.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/WestForkJoint.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/MiddleSegmentIdentity.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/HeadPolyline.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/LowerPolyline.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/MiddleWestForkJoint.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/GuideRoute.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ReturnGuide.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/PrefixIndexed.lean and 45 more modules

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Definitions.hex_e7.hex_39.Def_Tile_Construction_Chain_Footprint
import Definitions.hex_c1.hex_4a.Def_Tile_Construction_Passes_Delay_IndexedRoute
import Definitions.hex_ff.hex_ef.Def_Tile_Construction_Passes_Fan_String
import Definitions.hex_fd.hex_eb.Def_Tile_Construction_Passes_Fan_HeadSegments
import Definitions.hex_e0.hex_96.Def_Tile_Construction_Passes_Fan_ReleaseTailPrefix
import Definitions.hex_fb.hex_ad.Def_Tile_Construction_Passes_Delay_LoRoute
import Definitions.hex_09.hex_8e.Def_Tile_Construction_Passes_Fan_NorthRunRoute
import Definitions.hex_d0.hex_72.Def_Tile_Construction_Passes_Fan_ReturnLo
import Definitions.hex_8e.hex_46.Def_Tile_Construction_Passes_Fan_HeadBays
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.List.Chain
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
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
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.Data.Sum.Basic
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
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat

-- source: Tile.Construction.Passes.Fan.MiddleWestJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

def middleLast : Fin (lowerPoints false 31).length :=
  ⟨(lowerPoints false 31).length - 1,by decide +kernel⟩

end Tile.Construction.Passes.Fan.MiddleWestJoint



end

-- source: Tile.Construction.Passes.Fan.LowerWestJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

def lowerLast : Fin (lowerPoints true 31).length :=
  ⟨(lowerPoints true 31).length - 1,by decide +kernel⟩

def westMove (p : Parity) (i : Fin 30) : PhysicalMove 3 Label :=
  (pos (31 - 2 - (i.val : Int)) 8 5,westTile p i)

end Tile.Construction.Passes.Fan.LowerWestJoint



end

-- source: Tile.Construction.Passes.Fan.MiddleForkLowerFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkLowerFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.ReleaseExclusion

def middleFirstIndex : Fin (lowerPoints false 31).length := ⟨0,by decide +kernel⟩

end Tile.Construction.Passes.Fan.MiddleForkLowerFibre



end

-- source: Tile.Construction.Passes.Fan.MiddlePolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

def middleNext (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) :
    Fin (lowerPoints false 31).length := ⟨i.val + 1,hi⟩

def middleDirection (i : Fin (lowerPoints false 31).length)
    (hi : i.val + 1 < (lowerPoints false 31).length) : Direction 3 :=
  toward (point (lowerPoints false 31) i)
    (point (lowerPoints false 31) (middleNext i hi))

def middlePosition (i : Fin (lowerPoints false 31).length) : Position 3 :=
  let q := point (lowerPoints false 31) i
  pos q.1 q.2.1 q.2.2

def middlePositionNat (k : Nat) : Position 3 :=
  if h : k < (lowerPoints false 31).length then middlePosition ⟨k,h⟩
  else pos 0 0 0

def middleOccupied (i : Fin (lowerPoints false 31).length) : Finset (Position 3) :=
  insert (pos 31 8 5) ((Finset.range i.val).image middlePositionNat)

def middleSegments : List (Pt × Pt) :=
  (lowerCorners false 31).zip (lowerCorners false 31).tail

def middlePriorPosition (i : Fin (lowerPoints false 31).length) : Position 3 :=
  if h : i.val = 0 then pos 31 8 5
  else middlePosition ⟨i.val - 1, by omega⟩

end Tile.Construction.Passes.Fan.MiddlePolyline



end

-- source: Tile.Construction.Passes.Fan.WestForkJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.WestForkJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.LowerWestJoint

def middleMove (p : Parity) : PhysicalMove 3 Label :=
  (pos (-1) 8 5,middleForkTile p)

end Tile.Construction.Passes.Fan.WestForkJoint



end

-- source: Tile.Construction.Passes.Fan.MiddleSegmentIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSegmentIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.StructuralTranslate

/-- The verbatim statement below proves its `Fin` index bound with `by decide`, which evaluated the
137-point polyline in the elaborator (beyond the default recursion depth). This local instance
decides that bound from a kernel-checked closed fact instead; the statement text is unchanged. -/
local instance middleIndexZeroBound : Decidable (0 < (lowerPoints false 31).length) :=
  isTrue (by decide +kernel)

end Tile.Construction.Passes.Fan.MiddleSegmentIdentity



end

-- source: Tile.Construction.Passes.Fan.HeadPolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadPolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

def headCorners : List Pt :=
  headFirstCorners (-1) ++ headBayCorners (-1) (-1) (-21) ++
    headBayCorners (-1) (-22) (-42)

def headSegments : List (Pt × Pt) := headCorners.zip headCorners.tail

end Tile.Construction.Passes.Fan.HeadPolyline



end

-- source: Tile.Construction.Passes.Fan.LowerPolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerPolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.HeadPolyline

def lowerNext (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) :
    Fin (lowerPoints true 31).length := ⟨i.val + 1,hi⟩

def lowerDirection (i : Fin (lowerPoints true 31).length)
    (hi : i.val + 1 < (lowerPoints true 31).length) : Direction 3 :=
  toward (point (lowerPoints true 31) i)
    (point (lowerPoints true 31) (lowerNext i hi))

def lowerPosition (i : Fin (lowerPoints true 31).length) : Position 3 :=
  let q := point (lowerPoints true 31) i
  pos q.1 q.2.1 q.2.2

def lowerPositionNat (k : Nat) : Position 3 :=
  if h : k < (lowerPoints true 31).length then lowerPosition ⟨k,h⟩
  else pos 0 0 0

def lowerOccupied (i : Fin (lowerPoints true 31).length) : Finset (Position 3) :=
  insert (pos 31 8 5) ((Finset.range i.val).image lowerPositionNat)

def lowerSegments : List (Pt × Pt) :=
  (lowerCorners true 31).zip (lowerCorners true 31).tail

def lowerPriorPosition (i : Fin (lowerPoints true 31).length) : Position 3 :=
  if h : i.val = 0 then pos 31 8 5
  else lowerPosition ⟨i.val - 1, by omega⟩

end Tile.Construction.Passes.Fan.LowerPolyline



end

-- source: Tile.Construction.Passes.Fan.MiddleWestForkJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestForkJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

def middleMove (p : Parity) : PhysicalMove 3 Label :=
  (pos (-1) 8 5,middleForkTile p)

end Tile.Construction.Passes.Fan.MiddleWestForkJoint



end

-- source: Tile.Construction.Passes.Delay.GuideRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Guide

def portCode : GuidePort → Nat
  | .entrance => 0
  | .edge i => i.val + 1
  | .fork => 63

end Tile.Construction.Passes.Delay.StructuralGuideReceivers

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralGuideExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

/-- Only interior guide wires; source entrance/fork sharing is preserved. -/
def isGuideEdge : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .guide _ _ _ (.edge _) => true
  | _ => false

def NoGuideEdge (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isGuideEdge g = true → t e ≠ some g

end Tile.Construction.Passes.Delay.StructuralGuideExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GuideRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralGuideExclusion

open Tile.Construction.Passes.Fan.StructuralGuide

def guideIndex (i : Nat) : Fin 63 := ⟨i % 63, Nat.mod_lt _ (by decide)⟩

def guidePos (i : Nat) : Position 3 :=
  let q := thisPoint (guideIndex i)
  pos q.1 q.2.1 q.2.2

def guideMove (μ : Mode) (p : Parity) (s : DState) (i : Nat) :
    PhysicalMove 3 Label :=
  (guidePos i, Tile.Construction.Passes.Delay.Guide.guideTile μ p s (guideIndex i))

def guideOccupied (i : Nat) : Finset (Position 3) :=
  insert (pos 7 1 0) ((Finset.range i).image guidePos)

end Tile.Construction.Passes.Delay.GuideRoute



end

-- source: Tile.Construction.Passes.Fan.ReturnGuide
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unreachableTactic false

namespace Tile.Construction.Passes.Fan.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.ReturnLo

/-- A tile does not receive the initial guide port on its west face. -/
def NoGuideEntranceXm (t : PhysicalTile 3 Label) : Prop :=
  ∀ p s, t xm ≠ some (.guide p s .entrance)

/-- The final Lo occurrence is the same source row for both parity branches. -/
def lastLoMove (p : Parity) (s : State) (b : Bool) : PhysicalMove 3 Label :=
  loMove p (nextState s b) (if p then 0 else 2)

end Tile.Construction.Passes.Fan.StationRoute



end

-- source: Tile.Construction.Passes.Delay.PrefixIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Delay.IndexedRoute

abbrev count (s : DState) := (prefixPoints 31 0 (keyOf s)).length

def sourceMove (μ : Mode) (p : Parity) (s : DState) (n : Nat) : PhysicalMove 3 Label :=
  ((prefixPiece μ p (keyOf s) 31 0)[n]?).getD (pos 31 1 0, fun _ => none)

def prefixOccupied (μ : Mode) (p : Parity) (s : DState) (n : Nat) : Finset (Position 3) :=
  rangeOccupied {pos 31 1 0} (sourceMove μ p s) n

end Tile.Construction.Passes.Delay.PrefixIndexed



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

def shiftX (d : Int) (q : Pt) : Pt := (q.1 + d, q.2)

theorem axisSegment_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.axisSegment (shiftX d a) (shiftX d b) =
      (Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b).map (shiftX d) := by
  have hx : b.1 + d - (a.1 + d) = b.1 - a.1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment, shiftX, hx]
  split_ifs <;> simp_all [List.map_map, Function.comp_def, shiftX,
    add_assoc, add_comm]

theorem polyline_shiftX (d : Int) (xs : List Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.polyline (xs.map (shiftX d)) =
      (Tile.Construction.Passes.Fan.StructuralGuide.polyline xs).map (shiftX d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [List.map_cons, Tile.Construction.Passes.Fan.StructuralGuide.polyline,
        axisSegment_shiftX, List.map_append, List.map_cons]
      simp only [List.map_cons] at ih
      rw [ih, List.map_drop]

theorem lowerCorners_shiftX (first : Bool) (x d : Int) :
    lowerCorners (x + d) 0 first =
      (lowerCorners x 0 first).map (shiftX d) := by
  cases first <;>
    simp [lowerCorners, shiftX, add_assoc, add_sub_assoc] <;> omega

theorem lowerPoints_shiftX (first : Bool) (x d : Int) :
    lowerPoints (x + d) 0 first =
      (lowerPoints x 0 first).map (shiftX d) := by
  unfold lowerPoints
  rw [lowerCorners_shiftX, polyline_shiftX]

theorem lowerPoints_length (first : Bool) (x : Int) :
    (lowerPoints x 0 first).length = (lowerPoints 31 0 first).length := by
  have h := congrArg List.length (lowerPoints_shiftX first 31 (x - 31))
  simpa using h

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

theorem polyline_head (a : Pt) (xs : List Pt) :
    (Tile.Construction.Passes.Fan.StructuralGuide.polyline (a :: xs)).head? = some a := by
  cases xs <;> rfl

theorem tailPoints_head (x y : Int) (fromZ1 : Bool) :
    (tailPoints x y fromZ1).head? =
      some (x,y+2,if fromZ1 then 1 else 0) := by
  exact polyline_head _ _

theorem excursionCorners_cons (x y : Int) (phase : Nat)
    (bit first final : Bool) :
    ∃ rest, excursionCorners x y (depositOffset phase) bit first final =
      (x,y+2,0) :: rest := by
  cases bit <;> cases first <;> cases final <;>
    exact ⟨_, rfl⟩

theorem excursionPoints_head (x y : Int) (phase : Nat)
    (bit first final : Bool) :
    (excursionPoints x y phase bit first final).head? = some (x,y+2,0) := by
  obtain ⟨rest, hr⟩ := excursionCorners_cons x y phase bit first final
  simp only [excursionPoints, hr, cleanCorners]
  exact polyline_head _ _

theorem prefixPoints_head (x y : Int) (k : DKey)
    (hlive : k.live = true) :
    (prefixPoints x y k).head? = some (x,y+2,0) := by
  cases k with
  | idle phase => simpa [prefixPoints] using tailPoints_head x y false
  | deposit phase bit first final =>
      cases final with
      | true => simpa [prefixPoints] using
          excursionPoints_head x y phase bit first true
      | false =>
          have h := excursionPoints_head x y phase bit first false
          cases he : excursionPoints x y phase bit first false with
          | nil => simp [he] at h
          | cons q rest =>
              have hq : q = (x,y+2,0) := by simpa [he] using h
              subst q
              simp [prefixPoints, he]
  | dormant => simp [DKey.live] at hlive

theorem prefixPoints_pos (x y : Int) (k : DKey)
    (hlive : k.live = true) : 0 < (prefixPoints x y k).length := by
  have h := prefixPoints_head x y k hlive
  cases he : prefixPoints x y k with
  | nil => simp [he] at h
  | cons q rest => simp [he]

def firstIndex (x y : Int) (k : DKey) (hlive : k.live = true) :
    Fin (prefixPoints x y k).length :=
  ⟨0, prefixPoints_pos x y k hlive⟩

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (cleanAfter cleanCorners)

/-- Repeated consecutive corners contribute no interpolation points. -/
theorem axisSegment_self (a : Pt) : axisSegment a a = [] := by
  simp [axisSegment]

/-- An oriented interval includes the destination and excludes its source. -/
def InSegment (a b q : Int) : Prop :=
  (a < q ∧ q ≤ b) ∨ (b ≤ q ∧ q < a)

/-- Corner cleanup changes neither the source interpolation nor its order.
This lets downstream geometry reason about the symbolic source corners. -/
theorem polyline_cleanAfter (a : Pt) (xs : List Pt) :
    polyline (a :: cleanAfter a xs) = polyline (a :: xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih =>
    by_cases he : b = a
    · subst b
      simp only [cleanAfter, ite_true]
      rw [ih]
      cases rest <;> simp [polyline, axisSegment_self]
    · simp only [cleanAfter, if_neg he, polyline]
      rw [ih]

theorem polyline_cleanCorners (xs : List Pt) :
    polyline (cleanCorners xs) = polyline xs := by
  cases xs with
  | nil => rfl
  | cons a rest => exact polyline_cleanAfter a rest

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (prefixPoints tailPoints excursionPoints depositOffset)

end Tile.Construction.Passes.Delay.PrefixGeometry



end

-- source: Tile.Construction.Passes.Delay.SegmentGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

/-- The actual lower source cell at an index, at the segment's canonical origin. -/
def lowerPosition (first : Bool) (i : Fin (lowerPoints 31 0 first).length) : Position 3 :=
  let q := point (lowerPoints 31 0 first) i
  pos q.1 q.2.1 q.2.2

def lowerIncoming (first : Bool) (i : Fin (lowerPoints 31 0 first).length) : Direction 3 :=
  Tile.Construction.Passes.Fan.StructuralGuide.toward (point (lowerPoints 31 0 first) i)
    (prior (lowerPoints 31 0 first) (31,8,5) i)

def lowerOutgoing (first : Bool) (i : Fin (lowerPoints 31 0 first).length) : Direction 3 :=
  if h : i.val + 1 < (lowerPoints 31 0 first).length then
    Tile.Construction.Passes.Fan.StructuralGuide.toward (point (lowerPoints 31 0 first) i)
      (point (lowerPoints 31 0 first) ⟨i.val+1,h⟩)
  else xm

/-- Both source polylines have 47 placements, although their marker detours differ. -/
theorem lower_length (first : Bool) : (lowerPoints 31 0 first).length = 47 := by
  cases first <;> decide

/-- Position list extracted from the source lower, west, and fork constructors. -/
def segmentPositions (first : Bool) : List (Position 3) :=
  (List.finRange (lowerPoints 31 0 first).length).map (lowerPosition first) ++
    (List.finRange 30).map (fun i => pos (29-(i.val : Int)) 8 5) ++ [pos (-1) 8 5]

end Tile.Construction.Passes.Delay.SegmentGeometry



end

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

/-- The repaired DELAY pass box (in the pass frame of the current generation). -/
def dlyBoxR (n : ℕ) (u : Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n + 20 ∧ -15 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 18

/-- The four DELAY legs of `Tile.Construction.Chain.Footprint.chain1/chain3`. -/
def delayLegs (n : ℕ) : List Leg :=
  [⟨Tile.Construction.Model.Scale.px (Lz n), 29, 63, 0, (0, 0, 0), 0, 0,
      Tile.Construction.Chain.Footprint.dlyLast n⟩,
   ⟨Tile.Construction.Model.Scale.px (Lz n), 63, 42, 0, (0, 0, 0), 0, 0,
       Tile.Construction.Chain.Footprint.dlyLast n⟩,
   ⟨0, 119, 21, 1, Tile.Construction.Chain.Footprint.T31 n, 0, 0,
       Tile.Construction.Chain.Footprint.dlyLast n⟩,
   ⟨0, 68, 21, 2, Tile.Construction.Chain.Footprint.T32 n, 0, 0,
       Tile.Construction.Chain.Footprint.dlyLast n⟩]

/-- A three-dimensional box. -/
def InBox (xlo xhi ylo yhi zlo zhi : ℤ) (q : Pt) : Prop :=
  xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

/-- The source pieces running on one leg of an outgoing chain. -/
inductive Seg
  | out
  | lift
  | trv (j : ℕ)
  | dly (j : ℕ)
  | tdm (j : ℕ)
  | tdn
  deriving DecidableEq

/-- The legs of the chain of bay `bay`. -/
def chainOf (n : ℕ) : Fin 3 → List ChainLeg
  | 0 => chain0 n
  | 1 => chain1 n
  | 2 => chain3 n

/-- The segments of the chain of bay `bay`, one per leg. -/
def segs : Fin 3 → List Seg
  | 0 => [.out, .lift, .trv 0, .trv 1, .tdn]
  | 1 => [.out, .lift, .trv 0, .dly 1, .trv 1, .trv 2, .tdn]
  | 2 => [.out, .lift, .trv 0, .dly 1, .trv 1, .tdm 2, .dly 2, .trv 2, .dly 3, .trv 3, .trv 4, .tdn]

/-- A placeholder leg (never read inside the range). -/
def noLeg : ChainLeg := ⟨⟨0, 0, 0, 0, (0, 0, 0), 0, 0, 0⟩, .std⟩

/-- The chain leg of index `idx`. -/
def chainLegAt (n : ℕ) (bay : Fin 3) (idx : ℕ) : ChainLeg := (chainOf n bay).getD idx noLeg

/-- The leg of index `idx`. -/
def legAt (n : ℕ) (bay : Fin 3) (idx : ℕ) : Leg := (chainLegAt n bay idx).leg

/-- The segment of index `idx`. -/
def segAt (bay : Fin 3) (idx : ℕ) : Seg := (segs bay).getD idx .tdn

/-- The number of legs. -/
def len (bay : Fin 3) : ℕ := (segs bay).length

/-- The TDN pass offset of bay `bay` (`Tile.Construction.Travel.TrvKey.receiver tdn0/tdn1/tdn3`). -/
def tdnOff (bay : Fin 3) : ℕ := if bay.val = 0 then 0 else if bay.val = 1 then 3 else 9

theorem seg_zero (bay : Fin 3) : segAt bay 0 = .out := by fin_cases bay <;> rfl

theorem len_ge (bay : Fin 3) : 5 ≤ len bay := by fin_cases bay <;> decide

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Passes.Fan.TerminalFirst
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalFirst

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.TerminalFirstReceivers

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers

/-- Direction of the first source terminal edge. -/
def out (p : Parity) : Direction 3 := if p then zm else xp

/-- Earlier store prefix after the bridge has been placed, before the first
terminal row is consumed as the current tile. -/
def occupied (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  insert (storeBridge p s b).1
    (Tile.Construction.Passes.Fan.NorthRunRoute.occupied p b (northRunCount b (output s b).1))

end Tile.Construction.Passes.Fan.TerminalFirst



end

-- source: Tile.Construction.Passes.Fan.MiddleForkLowerStep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkLowerStep

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.MiddleForkLowerFibre

def middleForkBlockers : Finset (Position 3) :=
  {pos 32 8 5,pos 31 8 6}

def nextMiddleFirst (p : Parity) : PhysicalMove 3 Label :=
  (pos 31 8 4,roleTile p (.lowerMiddle middleFirstIndex))

end Tile.Construction.Passes.Fan.MiddleForkLowerStep



end

-- source: Tile.Construction.Passes.Out.WholeReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.FanOutGateWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Labels.StringReplaceCertificate

def readerText (q : Bool) : String :=
  if q then "c43-r1-BF0:north[north17[base,ln[o,o:kH.out,0]]]"
  else "c43-r1-BF0:north[north17[base,ln[e,e:kH.out,0]]]"

def readerTemplate (q : Bool) : String :=
  if q then "c43-r1-BF0:north[north17[base,ln[o,o:k{0},0]]]"
  else "c43-r1-BF0:north[north17[base,ln[e,e:k{0},0]]]"

attribute [local irreducible] Tile.Construction.Family.SelectSpelling.evenTemplates
  Tile.Construction.Family.SelectSpelling.oddTemplates
      Tile.Construction.Family.SelectSpelling.stationNames
  Tile.Construction.Family.SelectSpelling.keyNames
      Tile.Construction.Family.SelectSpelling.evenPrivate
  Tile.Construction.Family.SelectSpelling.oddPrivate

end Tile.Construction.Passes.Out.FanOutGateWhole

namespace Tile.Construction.Passes.Out.FanOutOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

def launchLabel (side : Fin 4) (q : Bool) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame side)
    (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch q))

end Tile.Construction.Passes.Out.FanOutOwner

namespace Tile.Construction.Passes.Out.FanOutEven

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

end Tile.Construction.Passes.Out.FanOutEven

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Passes.Out.FanOutOddInverse

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

namespace Tile.Construction.Passes.Out.FanOutOddKeyed

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

end Tile.Construction.Passes.Out.FanOutOddKeyed

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

end Tile.Construction.Passes.Out.FanOutOddInverse

namespace Tile.Construction.Passes.Out.FanOutWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)

end Tile.Construction.Passes.Out.FanOutWhole



end

-- source: Tile.Construction.Passes.Fan.HeadForkSteps
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadForkSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadSegments

open Tile.Construction.Passes.Fan.HeadPolyline

def gatePosition (k : Bay) : Position 3 :=
  nbr (headPosition (bayForkIndex k)) zp

def gatePoint (k : Bay) : Pt := (-1,18,-(21 * (k.val : Int)))

end Tile.Construction.Passes.Fan.HeadForkSteps



end

-- source: Tile.Construction.Passes.Fan.HeadLocal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadLocal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadSegments

def headPriorPosition (i : Fin (headPoints (-1)).length) : Position 3 :=
  if h : i.val = 0 then pos (-1) 8 5
  else headPosition ⟨i.val - 1, by omega⟩

end Tile.Construction.Passes.Fan.HeadLocal



end

-- source: Tile.Construction.Passes.Fan.HeadRanges
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadRanges

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.HeadSegments

def headMoveNat (p : Parity) (k : Nat) : PhysicalMove 3 Label :=
  if h : k < (headPoints (-1)).length then headMove p ⟨k,h⟩
  else headMove p ⟨0,by decide +kernel⟩

def headOccupiedNat (k : Nat) : Finset (Position 3) :=
  insert (pos (-1) 8 5) ((Finset.range k).image headPositionNat)

end Tile.Construction.Passes.Fan.HeadRanges



end

-- source: Tile.Construction.Passes.Fan.ReleaseForkJoint
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseForkJoint

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseTailPrefix

def tailLastIndex : Fin (tailPoints 31).length :=
  ⟨(tailPoints 31).length - 1,by decide⟩

/-- The actual tail prefix and the station's upper guide cell are the two
nonforward occupied neighbors of the first release fork. -/
def forkOccupied : Finset (Position 3) :=
  insert (pos 31 8 6) (insert (tailPosition tailLastIndex)
    (tailOccupied tailLastIndex))

end Tile.Construction.Passes.Fan.ReleaseForkJoint



end

-- source: Tile.Construction.Passes.Fan.MiddleSteps
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.MiddlePolyline

def middleLowerMove (p : Parity) (i : Fin (lowerPoints false 31).length) :
    PhysicalMove 3 Label := (middlePosition i,roleTile p (.lowerMiddle i))

def middleLowerMoveNat (p : Parity) (k : Nat) : PhysicalMove 3 Label :=
  if h : k < (lowerPoints false 31).length then middleLowerMove p ⟨k,h⟩
  else middleLowerMove p ⟨0,by decide +kernel⟩

end Tile.Construction.Passes.Fan.MiddleSteps



end

-- source: Tile.Construction.Passes.Fan.MiddleWestRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleWestJoint

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

def westPosition (i : Fin 30) : Position 3 := (westMove false i).1

def westPositionNat (k : Nat) : Position 3 :=
  if h : k < 30 then westPosition ⟨k,h⟩ else pos 0 0 0

def middleAllOccupied : Finset (Position 3) :=
  insert (middlePosition middleLast) (middleOccupied middleLast)

def westOccupied (i : Fin 30) : Finset (Position 3) :=
  middleAllOccupied ∪ (Finset.range i.val).image westPositionNat

end Tile.Construction.Passes.Fan.MiddleWestRoute



end

-- source: Tile.Construction.Passes.Fan.LowerSteps
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.LowerPolyline

def lowerMove (p : Parity) (i : Fin (lowerPoints true 31).length) :
    PhysicalMove 3 Label := (lowerPosition i,roleTile p (.lowerFirst i))

def lowerMoveNat (p : Parity) (k : Nat) : PhysicalMove 3 Label :=
  if h : k < (lowerPoints true 31).length then lowerMove p ⟨k,h⟩
  else lowerMove p ⟨0,by decide +kernel⟩

end Tile.Construction.Passes.Fan.LowerSteps



end

-- source: Tile.Construction.Passes.Fan.WestRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.WestRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.LowerWestJoint

def westPosition (i : Fin 30) : Position 3 := (westMove false i).1

def westPositionNat (k : Nat) : Position 3 :=
  if h : k < 30 then westPosition ⟨k,h⟩ else pos 0 0 0

def lowerAllOccupied : Finset (Position 3) :=
  insert (lowerPosition lowerLast) (lowerOccupied lowerLast)

def westOccupied (i : Fin 30) : Finset (Position 3) :=
  lowerAllOccupied ∪ (Finset.range i.val).image westPositionNat

end Tile.Construction.Passes.Fan.WestRoute



end

-- source: Tile.Construction.Passes.Delay.SegmentRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Inventory

def lowerMove (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) : PhysicalMove 3 Label :=
  (lowerPosition first i,lowerTile μ p k first 31 0 i)

end Tile.Construction.Passes.Delay.SegmentRoute



end

-- source: Tile.Construction.Passes.Delay.SegmentStarts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentStarts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.Station

def lowerZero (first : Bool) : Fin (lowerPoints 31 0 first).length :=
  ⟨0,by rw [lower_length]; decide⟩

def headZero : Fin (headPoints (-1) 0).length := ⟨0,by decide⟩

end Tile.Construction.Passes.Delay.SegmentStarts



end

-- source: Tile.Construction.Passes.Delay.SegmentIndexedGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentIndexedGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

/-- Direct coordinate lookup, equivalent to the source position list. -/
def indexedPosition (first final : Bool) (n : Nat) : Position 3 :=
  if h : n < (lowerPoints 31 0 first).length then lowerPosition first ⟨n,h⟩
  else if n < 77 then pos (29-((n-47 : Nat) : Int)) 8 5
  else if n = 77 then pos (-1) 8 5
  else if final then pos (-1) 8 6 else pos (-1) 8 4

end Tile.Construction.Passes.Delay.SegmentIndexedGeometry



end

-- source: Tile.Construction.Passes.Delay.GuideEntrance
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GuideEntrance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.LoRoute

open Tile.Construction.Passes.Delay.StructuralGuideReceivers

/-- The guide entrance wire, shared with the outgoing face of patched LO3. -/
def isGuideEntrance : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .guide _ _ _ .entrance => true
  | _ => false

def NoGuideEntrance (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isGuideEntrance g = true → t e ≠ some g

/-- The source guide's first move is the east neighbor of LO3. -/
def firstGuideMove (μ : Mode) (p : Parity) (next : DState) : PhysicalMove 3 Label :=
  (pos 8 1 0,guideTile μ p next 0)

/-- Source LO3 after patching, for either length of the LO tail. -/
def lastLoMove (μ : Mode) (p : Parity) (next : DState) : PhysicalMove 3 Label :=
  loMove μ p next ⟨loCount p - 1,by cases p <;> decide⟩

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

end Tile.Construction.Passes.Delay.GuideEntrance



end

-- source: Tile.Construction.Passes.Delay.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.Core

def localMoves (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label) :=
  stationPiece μ p s b

def luTile (μ : Mode) (p : Parity) (s : DState) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  readerTile μ p s false .lu

/-- The first keyed reset route row, with a total fallback for dormant keys.
A dormant key is never a live final exit of the pass driver. -/
def headTile (μ : Mode) (p : Parity) (t : DState) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  ((prefixPiece μ p (keyOf t) 31 0).head?).map Prod.snd |>.getD (luTile μ p t)

def exitGuard (final : Bool) : Position 3 :=
  if final then pos 31 1 1 else pos 31 2 0

def readGuard (b : Bool) : Position 3 :=
  if b then pos 2 0 0 else pos 2 2 0

def driver (μ : Mode) (p : Parity) : Driver 3 Tile.Construction.Passes.Delay.Core.Label where
  State := DState
  step := fun s b => (delta s b).2
  shift := pos (-32) 0 0
  template := localMoves μ p
  first := fun s _ => (pos (-1) 1 1, luTile μ p s)
  exit := fun s b final =>
    if final then (pos 31 2 0, headTile μ p (delta s b).2)
    else (pos 31 1 1, luTile μ p (delta s b).2)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => (keyOf (delta s b).2).live

end Tile.Construction.Passes.Delay.Driver



end

-- source: Tile.Construction.Passes.Delay.StoreBridge0
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreBridge0

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

def firstTerminalRaw (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Label :=
  let tr := transitionOf p s b
  let k := northRunCount b (delta s b).1
  match p with
  | .even => tile2 ym (.north μ (.northPath tr k)) xp (.north μ (.evenJog tr 0))
  | .odd => tile2 ym (.north μ (.northPath tr k)) zm (.north μ (.oddRepair tr 0))

def firstTerminalNative (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Position 3 × PhysicalTile 3 Label :=
  let y := sourceStoreY (delta s b).1
  (pos (storeX p) (y + 1) 2,
    changedStoreTile μ p s b (pos (storeX p) y 2)
      (firstTerminalRaw μ p s b))

theorem northRunCount_gt_one (b w : Bool) :
    1 < northRunCount b w := by
  cases b <;> cases w <;> decide

def lastNorthRunIndex (b w : Bool) : Fin (northRunCount b w) :=
  ⟨northRunCount b w - 1, by have h := northRunCount_gt_one b w; omega⟩

def patchedLastNorthRunTile (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) : PhysicalTile 3 Label :=
  changedStoreTile μ p s b
    (pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2)
    (northRunTile μ p s b (lastNorthRunIndex b (delta s b).1))

end Tile.Construction.Passes.Delay.StoreBridge0



end

-- source: Tile.Construction.Passes.Delay.ReturnIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

def returnMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    PhysicalMove 3 Label :=
  let w := (delta s b).1
  let q := returnPoint p w i
  (northShift (sourceStoreY w) (pos q.1 q.2.1 q.2.2),
    changedReturnTile μ p s b i)

def returnChunk (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    List (PhysicalMove 3 Label) :=
  if crossesDown p (delta s b).1 i then
    [returnMove μ p s b i, returnBridge μ p s b]
  else [returnMove μ p s b i]

/-- First source return cell for either station parity. -/
def firstReturn (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalMove 3 Label :=
  returnMove μ p s b ⟨0, by
    cases p <;> cases hw : (delta s b).1 <;>
      simp [returnPoints,oddReturnPoints,evenReturnPoints,hw]⟩

end Tile.Construction.Passes.Delay.ReturnIndexed



end

-- source: Tile.Construction.Passes.Delay.StoreRunRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRunRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreBridge0

def runPos (p : Parity) (b : Bool) (i : Nat) : Position 3 :=
  pos (storeX p) (sourceStartY b + 1 + (i : Int)) 2

def move (μ : Mode) (p : Parity) (s : DState) (b : Bool) (i : Nat) :
    PhysicalMove 3 Label :=
  (runPos p b i,
    changedStoreTile μ p s b (runPos p b i)
      (tile2 ym (.north μ (.northPath (transitionOf p s b) i))
        yp (.north μ (.northPath (transitionOf p s b) (i+1)))))

def occupied (p : Parity) (b : Bool) (k : Nat) : Finset (Position 3) :=
  insert (pos (storeX p) (sourceStartY b) 2)
    ((Finset.range k).image (runPos p b))

end Tile.Construction.Passes.Delay.StoreRunRoute



end

-- source: Tile.Construction.Passes.Delay.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.LoRoute

open Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Construction.Passes.Delay.GuideEntrance

/-- The guide-to-fork wire shared by the final guide emitter and fork receiver. -/
def isGuideFork : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .guide _ _ _ .fork => true
  | _ => false

def NoGuideFork (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isGuideFork g = true → t e ≠ some g

/-- Final guide and fork moves in the driver frame. -/
def lastGuideMove (μ : Mode) (p : Parity) (next : DState) : PhysicalMove 3 Label :=
  (pos 30 1 0,guideTile μ p next 62)

def forkMove (μ : Mode) (p : Parity) (s : DState) (b : Bool) : PhysicalMove 3 Label :=
  (pos 31 1 0,forkTile μ p s b)

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

end Tile.Construction.Passes.Delay.GuideFork



end

-- source: Tile.Construction.Passes.Delay.StoreRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

def runMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) : PhysicalMove 3 Label :=
  let q := pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2
  (northShift (sourceStoreY (delta s b).1) q,
    changedStoreTile μ p s b q (northRunTile μ p s b i))

end Tile.Construction.Passes.Delay.StoreRun



end

-- source: Tile.Construction.Passes.Delay.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Driver

def rawStorePositions (p : Parity) (b w : Bool) : List (Position 3) :=
  let ys := sourceStartY b
  let y := sourceStoreY w
  let x := storeX p
  [pos 0 ys 0] ++
    (if p == .odd then [pos (-1) ys 0] else []) ++
    [pos x ys 1, pos x ys 2] ++
    (List.finRange (northRunCount b w)).map (fun i =>
      pos x (ys + 1 + (i.val : Int)) 2) ++
    (if p == .odd then
      [pos (-1) y 2, pos (-1) y 1, pos 0 y 1, pos 1 y 1,
        pos 2 y 1, pos 2 y 0]
    else
      [pos 0 y 2, pos 1 y 2, pos 2 y 2, pos 2 y 1, pos 2 y 0])

def nativeStorePositions (p : Parity) (b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (rawStorePositions p b w).flatMap fun q =>
    if q = pos (storeX p) y 2 then
      [pos (storeX p) y 2, northShift y q]
    else [northShift y q]

def returnPathPositions (p : Parity) (w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated := northShift y (pos q.1 q.2.1 q.2.2)
    if crossesDown p w i then
      [translated, pos (if p == .odd then 5 else 3) y 3]
    else [translated]

def nativeReturnPositions (p : Parity) (w : Bool) : List (Position 3) :=
  returnPathPositions p w ++
    (if p == .odd then [pos 7 1 0]
    else [pos 5 1 0, pos 6 1 0, pos 7 1 0])

def readerPositions (b : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
    List Tile.Construction.Passes.Delay.Reader.Role).map (readerPos b)

def guidePositions : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
    pos q.1 q.2.1 q.2.2

def stationPositions (p : Parity) (b w : Bool) : List (Position 3) :=
  readerPositions b ++ nativeStorePositions p b w ++
    nativeReturnPositions p w ++ guidePositions ++ [pos 31 1 0]

end Tile.Construction.Passes.Delay.Positions



end

-- source: Tile.Construction.Passes.Delay.StoreBridge
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreBridge

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreReceivers

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

/-- Source reader/start prefix extended to SB for either parity. -/
def readerBridgePrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  readerRisePrefix μ p s b ++
    [(pos (storeX p) (sourceStartY b) 1,bridgeStartTile μ p s b)]

end Tile.Construction.Passes.Delay.StoreBridge



end

-- source: Tile.Construction.Passes.Fan.TerminalSecond
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.TerminalSecond

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.TerminalSecondReceivers

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StoreTerminalEntryReceivers

/-- Direction of the second source terminal edge. -/
def out (_p : Parity) : Direction 3 := xp

/-- Incoming direction of the current second tile. -/
def back (p : Parity) : Direction 3 := if p then zp else xm

/-- The source current move is the already verified second terminal row. -/
def currentMove := Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove

/-- Prefix before consuming the second terminal tile: the first terminal tile
has joined the store bridge and complete run prefix. -/
def occupied (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  insert (terminalMove p s b).1 (Tile.Construction.Passes.Fan.TerminalFirst.occupied p s b)

end Tile.Construction.Passes.Fan.TerminalSecond



end

-- source: Tile.Construction.Passes.Fan.ReleaseTailFork
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseTailFork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseTailPrefix

open Tile.Construction.Passes.Fan.ReleaseForkJoint

def tailLastOccupied : Finset (Position 3) :=
  insert (pos 31 8 6) (tailOccupied tailLastIndex)

def tailOccupiedWithGuide (i : Fin (tailPoints 31).length) :
    Finset (Position 3) := insert (pos 31 8 6) (tailOccupied i)

end Tile.Construction.Passes.Fan.ReleaseTailFork



end

-- source: Tile.Construction.Passes.Fan.ReleaseLowerHandoff
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseLowerHandoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.ReleaseTailPrefix

open Tile.Construction.Passes.Driver

def lowerIndex0 : Fin (lowerPoints true 31).length :=
  ⟨0, by decide +kernel⟩

def lowerIndex1 : Fin (lowerPoints true 31).length :=
  ⟨1, by decide +kernel⟩

def lowerSecond (p : Parity) : PhysicalMove 3 Label :=
  (pos 31 9 4,roleTile p (.lowerFirst lowerIndex1))

def lowerStartOccupied : Finset (Position 3) :=
  insert (pos 31 8 5) Tile.Construction.Passes.Fan.ReleaseForkJoint.forkOccupied

end Tile.Construction.Passes.Fan.ReleaseLowerHandoff



end

-- source: Tile.Construction.Passes.Fan.MiddleWestFullRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleWestFullRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleWestJoint

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.MiddleWestRoute

open Tile.Construction.Passes.Fan.MiddleWestForkJoint

def westMoveNat (p : Parity) (k : Nat) : PhysicalMove 3 Label :=
  if h : k < 30 then westMove p ⟨k,h⟩ else westMove p 0

def middleWestRoute (p : Parity) : List (PhysicalMove 3 Label) :=
  (List.range' 0 (lowerPoints false 31).length).map (middleLowerMoveNat p) ++
    (List.range' 0 30).map (westMoveNat p) ++ [middleMove p]

end Tile.Construction.Passes.Fan.MiddleWestFullRoute



end

-- source: Tile.Construction.Passes.Fan.LowerWestRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerWestRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.WestRoute

open Tile.Construction.Passes.Fan.WestForkJoint

def westMoveNat (p : Parity) (k : Nat) : PhysicalMove 3 Label :=
  if h : k < 30 then westMove p ⟨k,h⟩ else westMove p 0

def lowerWestRoute (p : Parity) : List (PhysicalMove 3 Label) :=
  (List.range' 1 ((lowerPoints true 31).length-1)).map (lowerMoveNat p) ++
    (List.range' 0 30).map (westMoveNat p) ++ [middleMove p]

end Tile.Construction.Passes.Fan.LowerWestRoute



end

-- source: Tile.Construction.Passes.Tdm.RouteOrder
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteOrder

open Tile.ATAM Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Passes.Tdm.RouteFamily

open Tile.Construction.Passes.Tdm.RouteShear

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

def tailRoles : List Role :=
  (List.finRange (tailPoints 31 0 false).length).map Role.tail

def lowerFirstRoles : List Role :=
  (List.finRange (lowerPoints 31 0 true).length).map Role.lowerFirst

def lowerMiddleRoles : List Role :=
  (List.finRange (lowerPoints 31 0 false).length).map Role.lowerMiddle

def westRoles : List Role :=
  (List.finRange 30).map Role.west

def headRoles : List Role :=
  (List.finRange (headPoints (-1) 0).length).map Role.head

def firstBlock : List Role :=
  lowerFirstRoles ++ westRoles ++ [.middleFork]

def middleBlock : List Role :=
  lowerMiddleRoles ++ westRoles ++ [.middleFork]

/-- Exact pre-shear source order for `n0 + 1` stations. -/
def routeRoleOrder (n0 : Nat) : List Role :=
  tailRoles ++ [.tailFork] ++ firstBlock ++
    (List.replicate n0 middleBlock).flatten ++ headRoles

def bridgeRoles (c : Crossing) : List ShearedRole :=
  (List.finRange 7).map (ShearedRole.bridge c)

/-- Insert one bridge chain immediately before each shifted endpoint role. -/
def expandRole : Role → List ShearedRole
  | r@(.lowerFirst i) =>
      if i.val = 11 then bridgeRoles .lowerFirstUp ++ [.base r]
      else if i.val = 36 then bridgeRoles .lowerFirstDown ++ [.base r]
      else [.base r]
  | r@(.lowerMiddle i) =>
      if i.val = 11 then bridgeRoles .lowerMiddleUp ++ [.base r]
      else if i.val = 36 then bridgeRoles .lowerMiddleDown ++ [.base r]
      else [.base r]
  | r@(.head i) =>
      if i.val = 12 then bridgeRoles .headUp ++ [.base r]
      else [.base r]
  | r => [.base r]

def shearedRoleOrder (n0 : Nat) : List ShearedRole :=
  (routeRoleOrder n0).flatMap expandRole

end Tile.Construction.Passes.Tdm.RouteOrder



end

-- source: Tile.Construction.Passes.Delay.ContinuingIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ContinuingIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.PrefixIndexed (count)

open Tile.Construction.Passes.Delay.IndexedRoute

def forkMove (μ : Mode) (p : Parity) (s : DState) : PhysicalMove 3 Label :=
  (pos 31 8 5,tailForkTile μ p (keyOf s))

def lowerMove (μ : Mode) (p : Parity) (s : DState) : PhysicalMove 3 Label :=
  Tile.Construction.Passes.Delay.SegmentRoute.lowerMove μ p (keyOf s) true
      (Tile.Construction.Passes.Delay.SegmentStarts.lowerZero true)

def sourceMoves (μ : Mode) (p : Parity) (s : DState) : List (PhysicalMove 3 Label) :=
  prefixPiece μ p (keyOf s) 31 0 ++ [forkMove μ p s,lowerMove μ p s]

def sourceMove (μ : Mode) (p : Parity) (s : DState) (n : Nat) : PhysicalMove 3 Label :=
  ((sourceMoves μ p s)[n]?).getD (lowerMove μ p s)

def occupied (μ : Mode) (p : Parity) (s : DState) (n : Nat) : Finset (Position 3) :=
  rangeOccupied {pos 31 1 0,pos 31 8 6} (sourceMove μ p s) n

end Tile.Construction.Passes.Delay.ContinuingIndexed



end

-- source: Tile.Construction.Passes.Delay.SegmentIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts

/-- Nonfinal enters the next middle lower path; final enters the head.
Translation invariance permits canonical lower tile labels at x = 31. -/
def segmentExitMove (μ : Mode) (p : Parity) (s : DState) (final : Bool) : PhysicalMove 3 Label :=
  if final then
    (pos (-1) 8 6,headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 headZero)
  else
    (pos (-1) 8 4,lowerTile μ p (keyOf s) false 31 0 (lowerZero false))

def segmentInitial (final : Bool) : Finset (Position 3) :=
  {pos 31 8 5,if final then pos (-1) 8 4 else pos (-1) 8 6}

def sourceMoves (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    List (PhysicalMove 3 Label) :=
  segmentPiece μ p (keyOf s) first 31 0 ++ [segmentExitMove μ p s final]

def sourceMove (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (n : Nat) : PhysicalMove 3 Label :=
  ((sourceMoves μ p s first final)[n]?).getD (segmentExitMove μ p s final)

def segmentPosition (first final : Bool) (n : Nat) : Position 3 :=
  ((segmentPositions first ++ [if final then pos (-1) 8 6 else pos (-1) 8 4])[n]?).getD
    (if final then pos (-1) 8 6 else pos (-1) 8 4)

def segmentOutput (first final : Bool) (n : Nat) : Direction 3 :=
  if h : n < (lowerPoints 31 0 first).length then lowerOutgoing first ⟨n,h⟩
  else if n < 77 then xm else if final then zp else zm

def segmentInput (first : Bool) (n : Nat) : Direction 3 :=
  if h : n < (lowerPoints 31 0 first).length then lowerIncoming first ⟨n,h⟩ else xp

end Tile.Construction.Passes.Delay.SegmentIndexed



end

-- source: Tile.Construction.Passes.Delay.ReturnRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

def outputDir (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Direction 3 :=
  Tile.Construction.Passes.Fan.StructuralGuide.toward
    (returnPoint p w i) (successor p w i)

def inputDir (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Direction 3 :=
  Tile.Construction.Passes.Fan.StructuralGuide.toward
    (returnPoint p w i) (predecessor p w i)

def shiftedReturnPos (w : Bool) (q : Pt) : Position 3 :=
  northShift (sourceStoreY w) (pos q.1 q.2.1 q.2.2)

def bridgePos (p : Parity) (w : Bool) : Position 3 :=
  pos (if p == .odd then 5 else 3) (sourceStoreY w) 3

/-- The exact source return positions, including the one inserted bridge.
This list projects physical positions only and does not evaluate any tile. -/
def sourceReturnPositions (p : Parity) (w : Bool) :
    List (Position 3) :=
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let first := shiftedReturnPos w q
    if crossesDown p w i then [first,bridgePos p w] else [first]

/-- The route induction may use a static entry cut: no return placement is
initially occupied. This is a position assertion, separate from stock. -/
def ReturnVacant (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) : Prop :=
  ∀ x ∈ nativeReturnPath μ p s b, x.1 ∉ B

def occupiedAfter (B : Finset (Position 3))
    (prior : List (PhysicalMove 3 Label)) : Finset (Position 3) :=
  prior.foldl (fun acc move => insert move.1 acc) B

/-- Drop source indices rather than a raw number of placements: the unique
crossing contributes two physical moves while consuming one source index. -/
def returnSuffix (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (k : Nat) : List (PhysicalMove 3 Label) :=
  ((List.finRange (returnPoints p (delta s b).1).length).drop k).flatMap
    (returnChunk μ p s b)

def firstReturnIndex (p : Parity) (w : Bool) :
    Fin (returnPoints p w).length :=
  ⟨0, by cases p <;> cases w <;> decide⟩

/-- The source entry blocker and all initially vacant native return sites.
No stock or global seed occupancy is inferred from this cut. -/
def ReturnPathCut (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) : Prop :=
  nbr (returnMove μ p s b
      (firstReturnIndex p (delta s b).1)).1
      (inputDir p (delta s b).1
        (firstReturnIndex p (delta s b).1)) ∈ B ∧
    ReturnVacant μ p s b B

end Tile.Construction.Passes.Delay.ReturnRoute



end

-- source: Tile.Construction.Passes.Delay.Delay
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Delay

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Inventory

abbrev geom := Tile.Construction.Passes.Delay.Positions.stationPositions

end Tile.Construction.Passes.Delay.Delay



end

-- source: Tile.Construction.Passes.Delay.StoreCorner
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreCorner

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreReceivers

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

/-- Source prefix through SC, including the parity-selected store starts. -/
def readerCornerPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  readerBridgePrefix μ p s b ++
    [(pos (storeX p) (sourceStartY b) 2,northCornerTile μ p s b)]

end Tile.Construction.Passes.Delay.StoreCorner



end

-- source: Tile.Construction.Passes.Fan.LowerWestConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.LowerWestConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.LowerPolyline

open Tile.Construction.Passes.Fan.LowerSteps

open Tile.Construction.Passes.Fan.LowerWestJoint

open Tile.Construction.Passes.Fan.WestForkJoint

open Tile.Construction.Passes.Fan.LowerWestRoute

open Tile.Construction.Passes.Fan.ReleaseLowerHandoff

def lowerWestPrefix (p : Parity) : List (PhysicalMove 3 Label) :=
  (List.range' 1 ((lowerPoints true 31).length-1)).map (lowerMoveNat p) ++
    (List.range' 0 30).map (westMoveNat p)

end Tile.Construction.Passes.Fan.LowerWestConsumer



end

-- source: Tile.Construction.Passes.Delay.SegmentConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts

open Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.Construction.Passes.Delay.SegmentIndexedGeometry

open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.Inventory

/-- Exact accumulated driver cut before the current indexed source cell. -/
def segmentOccupied (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (n : Nat) : Finset (Position 3) :=
  rangeOccupied (segmentInitial final) (sourceMove μ p s first final) n

end Tile.Construction.Passes.Delay.SegmentConsumer



end

-- source: Tile.Construction.Passes.Delay.RouteDriver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.RouteDriver

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.Construction.Passes.Delay.SegmentConsumer Tile.Construction.Passes.Delay.Inventory

def routeDriver (μ : Mode) (p : Parity) (s : DState) : Driver 3 Label where
  State := Bool
  step := fun _ _ => false
  shift := pos 32 0 0
  template := fun first _ => segmentPiece μ p (keyOf s) first 31 0
  first := fun first _ => lowerMove μ p (keyOf s) first (lowerZero first)
  exit := fun _ _ final => segmentExitMove μ p s final
  carried := fun _ _ final => {if final then pos (-1) 8 4 else pos (-1) 8 6}
  parent := fun _ _ _ => {pos 31 8 5}
  live := fun _ _ => true

end Tile.Construction.Passes.Delay.RouteDriver



end

-- source: Tile.Construction.Passes.Delay.PassRouteRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.StoreRunRoute

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StoreNorth

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Inventory

def occupiedAfter (A : Finset (Position 3))
    (moves : List (PhysicalMove 3 Label)) : Finset (Position 3) :=
  moves.foldl (fun acc m => insert m.1 acc) A

def startMoves (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  [(pos 0 (sourceStartY b) 0,startTile μ p s b)] ++
    (if p == .odd then
      [(pos (-1) (sourceStartY b) 0,startSecondTile μ p s b)] else []) ++
    [(pos (storeX p) (sourceStartY b) 1,bridgeStartTile μ p s b),
     (pos (storeX p) (sourceStartY b) 2,northCornerTile μ p s b)]

def patchMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) : PhysicalMove 3 Label :=
  (northShift (sourceStoreY (delta s b).1) m.1,
    changedStoreTile μ p s b m.1 m.2)

def expandMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) : List (PhysicalMove 3 Label) :=
  if m.1 = pos (storeX p) (sourceStoreY (delta s b).1) 2 then
    [storeBridge μ p s b,patchMove μ p s b m]
  else [patchMove μ p s b m]

def terminalMoves (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b).map
    (patchMove μ p s b)

/-- Actual source prefix through the first terminal cell, for both parities. -/
def runTerminalPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  readerCornerPrefix μ p s b ++
    ((List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b)) ++
    [storeBridge μ p s b,firstTerminalNative μ p s b]

end Tile.Construction.Passes.Delay.PassRouteRun



end

-- source: Tile.Construction.Passes.Delay.PassRouteNorth
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteNorth

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreNorth

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Inventory

/-- Actual source prefix through the first north-run cell for either parity. -/
def readerFirstRunPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  readerCornerPrefix μ p s b ++
    [(pos (storeX p) (sourceStartY b + 1) 2,firstNorthRunTile μ p s b)]

end Tile.Construction.Passes.Delay.PassRouteNorth



end

-- source: Tile.Construction.Passes.Delay.RouteForcing
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.RouteForcing

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Inventory

/-- Source reset driver, with an actual control state as key witness. -/
abbrev routeDriver := Tile.Construction.Passes.Delay.RouteDriver.routeDriver

end Tile.Construction.Passes.Delay.RouteForcing



end


