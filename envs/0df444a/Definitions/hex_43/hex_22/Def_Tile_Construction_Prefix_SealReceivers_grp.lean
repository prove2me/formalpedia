-- Prove2me | Definitions.hex_43.hex_22.Def_Tile_Construction_Prefix_SealReceivers_grp
-- name    : Tile_Construction_Prefix_SealReceivers_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:19:36.191684+00:00
-- url     : https://prove2.me/theorems/43226973-5ac5-455b-b4c1-1ec18e0b8e4a
-- title:
--   Prefix.SealReceivers and 14 more modules
-- statement:
--   Definition layer of 15 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Prefix.GeometrySegments`, `Tile.Construction.Prefix.ProbeTailRouteChainWire`, `Tile.Construction.Prefix.ProbeTailSealGeometry`, `Tile.Construction.Prefix.EvenReaderContact`, `Tile.Construction.Prefix.EvenReaderRoute`, `Tile.Construction.Prefix.EvenStoreReceivers`, `Tile.Construction.Prefix.PositiveParent`, `Tile.Construction.Prefix.ReturnPath`, `Tile.Construction.Prefix.StoreRoute`, `Tile.Construction.Prefix.EvenWire`, `Tile.Construction.Prefix.ProbeTailRouteChainTyped`, `Tile.Construction.Prefix.WorkingResetContact`, `Tile.Construction.Prefix.EvenLoMarkerReceivers`, `Tile.Construction.Prefix.ReturnFaces`, `Tile.Construction.Prefix.SealReceivers`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/GeometrySegments.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailRouteChainWire.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailSealGeometry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenReaderContact.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenReaderRoute.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStoreReceivers.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PositiveParent.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReturnPath.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StoreRoute.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenWire.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailRouteChainTyped.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/WorkingResetContact.lean and 3 more modules

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_5a.hex_b5.Def_Tile_Construction_Prefix_ResetReceivers
import Definitions.hex_f2.hex_2a.Def_Tile_Construction_Passes_Lift_ChainStock
import Definitions.hex_47.hex_a3.Def_Tile_Construction_Reset_WorkingResetBoundaryGeometry_grp
import Definitions.hex_ce.hex_34.Def_Tile_Construction_Passes_Delay_DepositCatalogSources_grp
import Definitions.hex_79.hex_a1.Def_Tile_ATAM_SingletonRoot
import Definitions.hex_12.hex_ea.Def_Tile_Construction_Prefix_EvenRoute
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Function
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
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
import Init.Data.Zero
import Init.GetElem
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Cast
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Sort.Basic
import Init.Data.List.Zip
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.Vector.Basic
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

-- source: Tile.Construction.Prefix.GeometrySegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

abbrev ProbePoint := ℤ × ℤ × ℤ

/-- Reader corners, native store/return corners, then the common guide corners.
The first waypoint is the incoming parent and is excluded from the station. -/
def probeCorners (p b w : Bool) : List ProbePoint :=
  let branchY := if b then 2 else 0
  let ys := Tile.Construction.Prefix.ProbeStore.sourceStartY b
  let x := Tile.Construction.Prefix.ProbeStore.storeX p
  let y := Tile.Construction.Prefix.ProbeStore.sourceStoreY w + 1
  [(-1,1,0), (-1,1,1), (1,1,1), (1,1,0), (2,1,0),
    (2,branchY,0), (1,branchY,0), (1,ys,0), (x,ys,0), (x,ys,2), (x,y,2)] ++
  (if p then
    [(x,y,1), (2,y,1), (2,y,0), (4,y,0), (4,y,3),
      (4,20,3), (5,20,3), (5,1,3), (5,1,0)]
   else
    [(2,y,2), (2,y,0), (3,y,0)] ++
      (if w then [(3,19,0)] else []) ++ [(3,19,3), (3,1,3), (3,1,0)]) ++
  [(12,1,0), (12,6,0), (12,6,7), (31,6,7), (31,9,7), (31,9,6),
    (31,7,6), (26,7,6), (26,7,0), (26,1,0), (31,1,0)]

/-- Successive pairs of source waypoints. -/
def probeSegments (p b w : Bool) : List (ProbePoint × ProbePoint) :=
  (probeCorners p b w).zip (probeCorners p b w).tail

def probePosition (q : ProbePoint) : Position 3 := pos q.1 q.2.1 q.2.2

/-- Exact data bridge: source segments interpolate to the unchanged eight lists. -/
theorem pgeom_shape_segments (p b w : Bool) :
    pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) =
      ((probeSegments p b w).flatMap fun ab => axisSegment ab.1 ab.2).map
        probePosition := by
  unfold probeSegments
  rw [← polyline_drop_one_eq_pairSegments]
  cases p <;> cases b <;> cases w <;> rfl

/-- The station slab: `x` from the LU column `-1` to the fork column `31`,
`y` from the south branch row `-1` to the store crest `20`, `z` from the floor
`0` to the guide ceiling `7`. -/
def InProbeSlab (q : ProbePoint) : Prop :=
  -1 ≤ q.1 ∧ q.1 ≤ 31 ∧ -1 ≤ q.2.1 ∧ q.2.1 ≤ 20 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 7

instance (q : ProbePoint) : Decidable (InProbeSlab q) := by
  unfold InProbeSlab
  infer_instance

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainWire
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.Stitch (ResetPhase)

/-- **The typed wires of the CHAIN union**, one constructor per distinct spelling. -/
inductive W where
  /-- Reset serial edge `k` of phase `p`. -/
  | rEdge (p : ResetPhase) (k : ℕ)
  /-- Reset lower entry, first or middle. -/
  | rLower (first : Bool)
  | rWestIn | rUpper | rTailFork | rArrive
  /-- The public reset entry (also the seal's `originalReset`). -/
  | resetEntry
  /-- Reset head to return entrance. -/
  | fromHead
  /-- Return terminal to retained cap (also the seal's `directReturn`). -/
  | toQ0
  | retE (i : ℕ) | retM (i : ℕ) | retT (i : ℕ)
  | retFork | retCont | retStop
  | sEdge (p : Tile.Construction.Prefix.SealLN.Phase) (i : ℕ)
  | sFork | sCont | sStop
  /-- The PROBE6 launch (`lo false head 3`). -/
  | launch
  deriving DecidableEq

/-- The PROBE6 launch spelling. -/
def launchS : String := Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo false .head 3))

/-- **The spelling of a wire.** -/
def spellW : W → String
  | .rEdge p k => Tile.Construction.Prefix.WorkingReset.edge p k
  | .rLower true => Tile.Construction.Prefix.WorkingReset.firstLabel .lowerFirst
  | .rLower false => Tile.Construction.Prefix.WorkingReset.firstLabel .lowerMiddle
  | .rWestIn => Tile.Construction.Prefix.WorkingReset.firstLabel .west
  | .rUpper => Tile.Construction.Prefix.WorkingReset.firstLabel .head
  | .rTailFork => Tile.Construction.Prefix.WorkingReset.finalLabel .tail
  | .rArrive => Tile.Construction.Prefix.WorkingReset.finalLabel .west
  | .resetEntry => Tile.Construction.Prefix.WorkingReset.resetEntry
  | .fromHead => Tile.Construction.Prefix.Return.spell .fromHead
  | .toQ0 => Tile.Construction.Prefix.Return.spell .toQ0
  | .retE i => Tile.Construction.Prefix.Return.spell (.entrance i)
  | .retM i => Tile.Construction.Prefix.Return.spell (.middle i)
  | .retT i => Tile.Construction.Prefix.Return.spell (.terminal i)
  | .retFork => Tile.Construction.Prefix.Return.spell .forkIn
  | .retCont => Tile.Construction.Prefix.Return.spell .continuePort
  | .retStop => Tile.Construction.Prefix.Return.spell .stopPort
  | .sEdge p i => Tile.Construction.Prefix.SealLN.spell (.edge p i)
  | .sFork => Tile.Construction.Prefix.SealLN.spell .forkIn
  | .sCont => Tile.Construction.Prefix.SealLN.spell .continuePort
  | .sStop => Tile.Construction.Prefix.SealLN.spell .stopPort
  | .launch => launchS

/-- The tag of a wire: its constructor and its closed parameters. -/
inductive Tag where
  | rEdge (p : ResetPhase) | rLower (first : Bool)
  | rWestIn | rUpper | rTailFork | rArrive | resetEntry | fromHead | toQ0
  | retE | retM | retT | retFork | retCont | retStop
  | sEdge (p : Tile.Construction.Prefix.SealLN.Phase) | sFork | sCont | sStop | launch
  deriving DecidableEq, Fintype

/-- The tag of a wire. -/
def tag : W → Tag
  | .rEdge p _ => .rEdge p
  | .rLower b => .rLower b
  | .rWestIn => .rWestIn
  | .rUpper => .rUpper
  | .rTailFork => .rTailFork
  | .rArrive => .rArrive
  | .resetEntry => .resetEntry
  | .fromHead => .fromHead
  | .toQ0 => .toQ0
  | .retE _ => .retE
  | .retM _ => .retM
  | .retT _ => .retT
  | .retFork => .retFork
  | .retCont => .retCont
  | .retStop => .retStop
  | .sEdge p _ => .sEdge p
  | .sFork => .sFork
  | .sCont => .sCont
  | .sStop => .sStop
  | .launch => .launch

/-- The closed prefix of a tag. -/
def preT : Tag → String
  | .rEdge p => "c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[" ++
      Tile.Construction.Prefix.WorkingReset.edgeStem p ++ ","
  | .rLower true => spellW (.rLower true)
  | .rLower false => spellW (.rLower false)
  | .rWestIn => spellW .rWestIn
  | .rUpper => spellW .rUpper
  | .rTailFork => spellW .rTailFork
  | .rArrive => spellW .rArrive
  | .resetEntry => spellW .resetEntry
  | .fromHead => spellW .fromHead
  | .toQ0 => spellW .toQ0
  | .retE => "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ","
  | .retM => "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ","
  | .retT => "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ","
  | .retFork => spellW .retFork
  | .retCont => spellW .retCont
  | .retStop => spellW .retStop
  | .sEdge p => "c43-r1-Q6SEAL-odd[" ++ "c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName p ++ ","
  | .sFork => spellW .sFork
  | .sCont => spellW .sCont
  | .sStop => spellW .sStop
  | .launch => launchS

/-- The rest of a spelling after its closed prefix. -/
def restW : W → String
  | .rEdge _ k => toString k ++ "]" ++ "]"
  | .retE i | .retM i | .retT i => toString i ++ "]"
  | .sEdge _ i => toString i ++ "]" ++ "]"
  | _ => ""

/-- Two character lists are incomparable: neither is a prefix of the other. -/
def Incomparable (a b : List Char) : Prop := ¬ a <+: b ∧ ¬ b <+: a

instance (a b : List Char) : Decidable (Incomparable a b) := by
  unfold Incomparable; infer_instance

/-- The numeric parameter of a wire (`0` if none). -/
def num : W → ℕ
  | .rEdge _ k | .retE k | .retM k | .retT k | .sEdge _ k => k
  | _ => 0

/-- A wire is determined by its tag and its numeric parameter. -/
def ofTag : Tag → ℕ → W
  | .rEdge p, k => .rEdge p k
  | .rLower b, _ => .rLower b
  | .rWestIn, _ => .rWestIn
  | .rUpper, _ => .rUpper
  | .rTailFork, _ => .rTailFork
  | .rArrive, _ => .rArrive
  | .resetEntry, _ => .resetEntry
  | .fromHead, _ => .fromHead
  | .toQ0, _ => .toQ0
  | .retE, k => .retE k
  | .retM, k => .retM k
  | .retT, k => .retT k
  | .retFork, _ => .retFork
  | .retCont, _ => .retCont
  | .retStop, _ => .retStop
  | .sEdge p, k => .sEdge p k
  | .sFork, _ => .sFork
  | .sCont, _ => .sCont
  | .sStop, _ => .sStop
  | .launch, _ => .launch

/-- The rest of a spelling, from the tag and the numeric parameter. -/
def restT : Tag → ℕ → String
  | .rEdge _, k | .sEdge _, k => toString k ++ ("]" ++ "]")
  | .retE, k | .retM, k | .retT, k => toString k ++ "]"
  | _, _ => ""

/-- The LN label of the PROBE6 launch LU. -/
def lnS : String := Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.ln false .head 0))

end Tile.Construction.Prefix.ProbeTailRouteChainWire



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

/-- The final outward neighbour is exactly one `zp` step from the last source corner. -/
def exitPoint : Phase → Pt
  | .cap => (-2,1,-2)
  | .west => (-34,1,-2)
  | .head => (-1,1,1)

/-- Source waypoints with one pre-producer step and the final outward step.
The pre-producer waypoint makes the half-open expansion start at the producer. -/
def corners : Phase → List Pt
  | .cap => [(31,-17,14),(31,-16,14),(31,-15,14),(31,-15,-3),
      (32,-15,-3),(32,0,-3),(32,0,1),(32,1,1),(31,1,1),(31,0,1),
      (31,-1,1),(31,-1,-3),(-2,-1,-3),(-2,1,-3),(-2,1,-2)]
  | .west => [(-2,1,-3),(-2,1,-2),(-2,1,-1),(-2,2,-1),(-2,2,0),
      (-1,2,0),(-1,2,-2),(-3,2,-2),(-3,2,-3),(-34,2,-3),(-34,1,-3),(-34,1,-2)]
  | .head => [(-1,1,-2),(-2,1,-2),(-3,1,-2),(-3,0,-2),(-1,0,-2),
      (-1,0,0),(-1,1,0),(-1,1,1)]

end Tile.Construction.Prefix.ProbeTailSealGeometry



end

-- source: Tile.Construction.Prefix.EvenReaderContact
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

open Tile.Construction.Prefix.EvenReaderGeometry

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

/-- The actual original reader source in its installed frame. -/
def frameReader (turn : Fin 4) (s : State) (b : Bool) (r : Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (spellTile (reader s b r))

end Tile.Construction.Prefix.EvenReaderContact



end

-- source: Tile.Construction.Prefix.EvenReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole out)

noncomputable section

def readerPort (s : State) (b : Bool) : Edge → NorthPort
  | .lu => .ln false s 0
  | .ln => .ln false s 1
  | .pb => .bi false s
  | .bl => .cp false s
  | .en => .branch false s b
  | .branch => .q false s b
  | .back => .d false s b

def readerQuery (s : State) (b : Bool) (k : Edge) : Label :=
  if hasTail s then .downDown (.north (readerPort s b k))
  else .north (readerPort s b k)

def northKey : NorthPort → Option NorthPort
  | .ln p s i => some (.ln p s i)
  | .bi p s => some (.bi p s)
  | .cp p s => some (.cp p s)
  | .branch p s b => some (.branch p s b)
  | .q p s b => some (.q p s b)
  | .d p s b => some (.d p s b)
  | _ => none

def readerKey : Label → Option NorthPort
  | .north n => northKey n
  | .downDown l => readerKey l
  | _ => none

def NoReaderKey (t : PhysicalTile 3 Label) : Prop :=
  ∀ d, (t d).bind readerKey = none

def RejectsQueries (t : PhysicalTile 3 String) : Prop :=
  ∀ (s : State) (b : Bool) (k : Edge) (d : Direction 3),
    t d ≠ some (evenSpell (readerQuery s b k))

end

end Tile.Construction.Prefix.EvenReaderRoute



end

-- source: Tile.Construction.Prefix.EvenStoreReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile)

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

abbrev count (s : State) (b : Bool) : Nat := northRunCount b (step s b).1

abbrev height (s : State) (b : Bool) : Int := sourceStoreY (step s b).1

abbrev trans (s : State) (b : Bool) : Transition := transition false s b

def wrapped (s : State) (l : Label) : Label := if hasTail s then .downDown l else l

/-- The original three front roles, arbitrary north-run index, inserted
bridge, and five terminal roles. No semantic state is enumerated. -/
inductive StoreRole where
  | start | up | corner | run (j : Nat) | bridge | turn | jog | dropTop | drop | last
  deriving DecidableEq

def Valid (s : State) (b : Bool) : StoreRole → Prop
  | .run j => j < count s b
  | _ => True

def roles (s : State) (b : Bool) : List StoreRole :=
  [.start,.up,.corner] ++ (List.finRange (count s b)).map (fun j => StoreRole.run j.val) ++
    [.bridge,.turn,.jog,.dropTop,.drop,.last]

def ordinal (s : State) (b : Bool) : StoreRole → Nat
  | .start => 0 | .up => 1 | .corner => 2 | .run j => 3+j
  | .bridge => count s b+3 | .turn => count s b+4 | .jog => count s b+5
  | .dropTop => count s b+6 | .drop => count s b+7 | .last => count s b+8

def input : StoreRole → Direction 3
  | .start => xp | .up | .corner => zm
  | .run _ | .bridge | .turn => ym
  | .jog | .dropTop => xm | .drop | .last => zp

def output (s : State) : StoreRole → Direction 3
  | .start | .up => zp
  | .corner | .run _ | .bridge => yp
  | .turn | .jog => xp
  | .dropTop | .drop => zm
  | .last => if hasTail s then zm else xp

def inputPort (s : State) (b : Bool) : StoreRole → Label
  | .start => wrapped s (.north (.sa false s b))
  | .up => wrapped s (.north (.store (trans s b) .saSb))
  | .corner => wrapped s (.north (.store (trans s b) .sbSc))
  | .run j => wrapped s (.north (.northPath (trans s b) j))
  | .bridge => wrapped s (.north (.bridge (trans s b) 0 false))
  | .turn => wrapped s (.north (.bridge (trans s b) 0 true))
  | .jog => wrapped s (.north (.evenJog (trans s b) 0))
  | .dropTop => wrapped s (.north (.evenJog (trans s b) 1))
  | .drop => wrapped s (.north (.evenDrop (trans s b) 0))
  | .last => wrapped s (.north (.evenDrop (trans s b) 1))

def query (s : State) (b : Bool) : StoreRole → Label
  | .start => inputPort s b .up
  | .up => inputPort s b .corner
  | .corner => inputPort s b (.run 0)
  | .run j => if j+1 < count s b then inputPort s b (.run (j+1))
      else inputPort s b .bridge
  | .bridge => inputPort s b .turn
  | .turn => inputPort s b .jog
  | .jog => inputPort s b .dropTop
  | .dropTop => inputPort s b .drop
  | .drop => inputPort s b .last
  | .last => if hasTail s then .doubleIn false s b
      else .north (.returnPath (trans s b) 0)

def position (s : State) (b : Bool) : StoreRole → Position 3
  | .start => pos 0 (sourceStartY b) 0
  | .up => pos 0 (sourceStartY b) 1
  | .corner => pos 0 (sourceStartY b) 2
  | .run j => pos 0 (sourceStartY b + 1 + (j:Int)) 2
  | .bridge => pos 0 (height s b) 2
  | .turn => pos 0 (height s b+1) 2
  | .jog => pos 1 (height s b+1) 2
  | .dropTop => pos 2 (height s b+1) 2
  | .drop => pos 2 (height s b+1) 1
  | .last => pos 2 (height s b+1) 0

def tile (s : State) (b : Bool) (r : StoreRole) : PhysicalTile 3 Label :=
  tile2 (input r) (inputPort s b r) (output s r) (query s b r)

def move (s : State) (b : Bool) (r : StoreRole) : PhysicalMove 3 Label :=
  (position s b r,tile s b r)

def spelledMove (s : State) (b : Bool) (r : StoreRole) : PhysicalMove 3 String :=
  (position s b r,spellTile (tile s b r))

def liftRaw (s : State) (b : Bool) (m : PhysicalMove 3 Label) : List (PhysicalMove 3 Label) :=
  let q := northShift (height s b) m.1
  let t := shiftedStoreTile false s b m.1 m.2
  let normal := (q,nativeStoreTile false s b q t)
  if m.1 = pos 0 (height s b) 2 then
    [((storeBridge false s b).1,
      nativeStoreTile false s b (storeBridge false s b).1 (storeBridge false s b).2),normal]
  else [normal]

def nextRole (s : State) (b : Bool) : StoreRole → StoreRole
  | .start => .up | .up => .corner | .corner => .run 0
  | .run j => if j+1<count s b then .run (j+1) else .bridge
  | .bridge => .turn | .turn => .jog | .jog => .dropTop
  | .dropTop => .drop | .drop => .last | .last => .last

theorem return_count_pos (w : Bool) : 0<(returnPoints false w).length := by
  cases w <;> simp [returnPoints,evenReturnPoints]

/-- This is the actual original shifted/native return index zero, with the
written-bit-dependent second face retained in the source expression. -/
def returnFirst (s : State) (b : Bool) : PhysicalMove 3 Label :=
  let i : Fin (returnPoints false (step s b).1).length := ⟨0,return_count_pos _⟩
  let pt := returnPoint false (step s b).1 i
  let q := northShift (height s b) (pos pt.1 pt.2.1 pt.2.2)
  (q,nativeReturnTile false s b q (shiftedReturnTile false s b i))

def doubleFirst (s : State) (b : Bool) : PhysicalMove 3 Label :=
  let pt := Tile.Construction.Prefix.EvenStation.doublePoint (height s b+1) 0
  (pos pt.1 pt.2.1 pt.2.2,Tile.Construction.Prefix.EvenStation.doubleTile s b 0)

def exitMove (s : State) (b : Bool) : PhysicalMove 3 Label :=
  if hasTail s then doubleFirst s b else returnFirst s b

def spellMove (m : PhysicalMove 3 Label) : PhysicalMove 3 String := (m.1,spellTile m.2)

def nextMove (s : State) (b : Bool) (r : StoreRole) : PhysicalMove 3 Label :=
  if r=.last then exitMove s b else move s b (nextRole s b r)

end Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

inductive Tag where
  | sb | sc | north (j : Nat) | bridge (b : Bool) | jog (i : Fin 2) | drop (i : Fin 2)
  | ret | double
  deriving DecidableEq

def key : Label → Option (State × Bool × Tag)
  | .north (.store tr .saSb) => some (tr.current,tr.readBit,.sb)
  | .north (.store tr .sbSc) => some (tr.current,tr.readBit,.sc)
  | .north (.northPath tr j) => some (tr.current,tr.readBit,.north j)
  | .north (.bridge tr n b) => if n.val=0 then some (tr.current,tr.readBit,.bridge b) else none
  | .north (.evenJog tr i) => some (tr.current,tr.readBit,.jog i)
  | .north (.evenDrop tr i) => some (tr.current,tr.readBit,.drop i)
  | .north (.returnPath tr j) => if j=0 then some (tr.current,tr.readBit,.ret) else none
  | .doubleIn _ s b => some (s,b,.double)
  | .downDown l => key l
  | _ => none

def queryTag (s : State) (b : Bool) : StoreRole → Tag
  | .start => .sb | .up => .sc | .corner => .north 0
  | .run j => if j+1<count s b then .north (j+1) else .bridge false
  | .bridge => .bridge true | .turn => .jog 0 | .jog => .jog 1
  | .dropTop => .drop 0 | .drop => .drop 1
  | .last => if hasTail s then .double else .ret

def NoKey (t : PhysicalTile 3 Label) : Prop := ∀ d, (t d).bind key=none

/-- Small projections of the existing symbolic query tag, used only to
factor the receiving proof. They do not enumerate states or source tiles. -/
def tagRole : Tag → StoreRole
  | .sb => .up | .sc => .corner | .north j => .run j
  | .bridge b => if b then .turn else .bridge
  | .jog i => if i.val=0 then .jog else .dropTop
  | .drop i => if i.val=0 then .drop else .last
  | .ret | .double => .start

def tagDirection : Tag → Direction 3
  | .sb | .sc => zp
  | .north _ | .bridge _ => yp
  | .jog _ | .ret => xp
  | .drop _ | .double => zm

def returnMove (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) : PhysicalMove 3 Label :=
  let pt := returnPoint false (step s b).1 i
  let q := northShift (height s b) (pos pt.1 pt.2.1 pt.2.2)
  (q,nativeReturnTile false s b q (shiftedReturnTile false s b i))

def TypedCase (s : State) (b : Bool) (t : PhysicalTile 3 Label) : Prop :=
  (∃ r, Valid s b r ∧ t=tile s b r) ∨
  (∃ i : Fin 28, t=Tile.Construction.Prefix.EvenStation.doubleTile s b i) ∨
  (∃ i : Fin (returnPoints false (step s b).1).length, t=(returnMove s b i).2) ∨ NoKey t

end Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenStoreReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

end Tile.Construction.Prefix.EvenStoreReceivers



end

-- source: Tile.Construction.Prefix.PositiveParent
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PositiveParent

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station

/-- The preceding source occurrence is adjacent and shares a nonblank label
with its child. The direction points from child to parent. -/
def Parent (parent child : PhysicalMove 3 Label) : Prop :=
  ∃ e : Direction 3, Position.translate e.step child.1 = parent.1 ∧
    ∃ l : Label, child.2 e = some l ∧ parent.2 e.opposite = some l

def rootTile : PhysicalTile 3 Label := readerTile true .head false .lu

theorem root_mem : rootTile ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨.head, false, readerPos false .lu, ?_⟩
  simp [stationPiece, nativePiece, readerPiece, rootTile]

/-- Unit-strength source family used to project the already structural edge
certificates. Its seed has no role in the extracted parent relation. -/
noncomputable def sourceSystem : System 3 Label where
  glue := ⟨fun _ => 1⟩
  tileSet := Tile.Construction.Prefix.OddFamily.stationFamily.stock
  seed := System.SingletonRoot.raw 0 rootTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = 0
    · subst p
      rw [System.SingletonRoot.raw_root] at ht
      exact Option.some.inj ht ▸ root_mem
    · rw [System.SingletonRoot.raw_of_ne rootTile hp] at ht
      cases ht
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

end Tile.Construction.Prefix.PositiveParent



end

-- source: Tile.Construction.Prefix.ReturnPath
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnPath

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers

abbrev PathIndex (s : State) (b : Bool) := Fin (returnPoints true (step s b).1).length

/-- The existing semantic path role, retaining its source state and bit. -/
def pathRole (s : State) (b : Bool) (i : PathIndex s b) : ShiftedReturnRole :=
  .inl ⟨(s,b),i⟩

/-- The existing bridge subtype admits precisely the source crossing. -/
def bridgeRole (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown true (step s b).1 i=true) : ShiftedReturnRole :=
  .inr ⟨⟨(s,b),i⟩,hc⟩

/-- Original flatMap order; there is no unconditional extra bridge role. -/
def roles (s : State) (b : Bool) : List ShiftedReturnRole :=
  (List.finRange (returnPoints true (step s b).1).length).flatMap fun i =>
    if hc : crossesDown true (step s b).1 i=true then
      [pathRole s b i,bridgeRole s b i hc] else [pathRole s b i]

/-- The exact final native patch of an existing source role. -/
def roleCell (r : ShiftedReturnRole) : Position 3 × PhysicalTile 3 Label :=
  ((shiftedReturnRoleCell r).1,shiftedReturnRoleTile r)

/-- Original shifted-return source after its native patch. -/
def nativeSource (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  (shiftedReturnPiece true s b).map fun (q,t) => (q,nativeReturnTile true s b q t)

/-- The retained odd LO singleton with the original native patch. -/
def loCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  (northShift (sourceStoreY (step s b).1) (pos 7 1 0),oddLoRoleTile (s,b))

/-- Shared continuation expressed directly as the two original source lists. -/
def nativeSchedule (s : State) (b : Bool) : List (Position 3 × PhysicalTile 3 Label) :=
  nativeSource s b ++
    (shiftedLoTail true s b).map fun (q,t) => (q,nativeLoTile true s b q t)

/-- Four source edge forms distinguish the inserted shift bridge and LO seam.
The crossing changes adjacency, so it is never treated as an ordinary shift. -/
inductive Edge (s : State) (b : Bool) where
  | ordinary (i : PathIndex s b)
      (hn : i.val+1<(returnPoints true (step s b).1).length)
      (hc : crossesDown true (step s b).1 i=false)
  | intoBridge (i : PathIndex s b) (hc : crossesDown true (step s b).1 i=true)
  | outOfBridge (i : PathIndex s b) (hc : crossesDown true (step s b).1 i=true)
      (hn : i.val+1<(returnPoints true (step s b).1).length)
  | toLo (i : PathIndex s b) (hlast : i.val+1=(returnPoints true (step s b).1).length)

/-- The source cell emitting a semantic return edge. -/
def current (s : State) (b : Bool) : Edge s b → Position 3 × PhysicalTile 3 Label
  | .ordinary i _ _ => roleCell (pathRole s b i)
  | .intoBridge i _ => roleCell (pathRole s b i)
  | .outOfBridge i hc _ => roleCell (bridgeRole s b i hc)
  | .toLo i _ => roleCell (pathRole s b i)

/-- The next source cell, including the retained LO endpoint. -/
def next (s : State) (b : Bool) : Edge s b → Position 3 × PhysicalTile 3 Label
  | .ordinary i hn _ => roleCell (pathRole s b ⟨i.val+1,hn⟩)
  | .intoBridge i hc => roleCell (bridgeRole s b i hc)
  | .outOfBridge i _ hn => roleCell (pathRole s b ⟨i.val+1,hn⟩)
  | .toLo _ _ => loCell s b

/-- Original path direction, except that the inserted bridge points south. -/
def out (s : State) (b : Bool) : Edge s b → Direction 3
  | .ordinary i _ _ => toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)
  | .intoBridge i _ => toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)
  | .outOfBridge _ _ _ => ym
  | .toLo i _ => toward (returnPoint true (step s b).1 i) (successor true (step s b).1 i)

/-- Position of a translated return-path role, before any face patches. -/
def pathPos (w : Bool) (i : Fin (returnPoints true w).length) : Position 3 :=
  let q := returnPoint true w i
  northShift (sourceStoreY w) (pos q.1 q.2.1 q.2.2)

end Tile.Construction.Prefix.ReturnPath



end

-- source: Tile.Construction.Prefix.StoreRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers

/-- Store input tags recover the current semantic transition and the local role. -/
inductive StoreTag where
  | start | second | bridgeStart | northCorner
  | north (i : Nat) | repair (i : Nat) | shiftBridge (outgoing : Bool)
  deriving DecidableEq

def storeKey : Label → Option (Parity × State × Bool × StoreTag)
  | .north (.sa p s b) => some (p,s,b,.start)
  | .north (.store tr .saSa2) => some (tr.parity,tr.current,tr.readBit,.second)
  | .north (.store tr .saSb) => some (tr.parity,tr.current,tr.readBit,.bridgeStart)
  | .north (.store tr .sbSc) => some (tr.parity,tr.current,tr.readBit,.northCorner)
  | .north (.northPath tr i) => some (tr.parity,tr.current,tr.readBit,.north i)
  | .north (.oddRepair tr i) => some (tr.parity,tr.current,tr.readBit,.repair i)
  | .north (.bridge tr i outgoing) =>
      if i.val=0 then some (tr.parity,tr.current,tr.readBit,.shiftBridge outgoing) else none
  | .downDown l => storeKey l
  | _ => none

def NoStoreInput (t : PhysicalTile 3 Label) : Prop := ∀ e,(t e).bind storeKey=none

/-- A source store occurrence includes its final native patch. -/
def StoreOccurrence (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label) : Prop :=
  ∃ a ∈ shiftedStorePiece true s b,
    (a.1,nativeStoreTile true s b a.1 a.2) = (q,t)

def startPort (s : State) (b : Bool) : Label :=
  if hasTail s then .downDown (.north (.sa true s b)) else .north (.sa true s b)

def startCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  let q := pos 0 (sourceStartY b) 0
  let shifted := northShift (sourceStoreY (step s b).1) q
  (shifted,nativeStoreTile true s b shifted (shiftedStoreTile true s b q (startTile true s b)))

def initialTag : StoreInitialRole → StoreTag
  | .start => .start | .second => .second
  | .bridgeStart => .bridgeStart | .northCorner => .northCorner

def initialFace : StoreInitialRole → Direction 3
  | .start | .second => xp | .bridgeStart | .northCorner => zm

def initialRawPort (s : State) (b : Bool) : StoreInitialRole → Label
  | .start => .north (.sa true s b)
  | .second => .north (.store (transition true s b) .saSa2)
  | .bridgeStart => .north (.store (transition true s b) .saSb)
  | .northCorner => .north (.store (transition true s b) .sbSc)

def initialPort (s : State) (b : Bool) (k : StoreInitialRole) : Label :=
  if hasTail s then .downDown (initialRawPort s b k) else initialRawPort s b k

def initialCell (s : State) (b : Bool) (k : StoreInitialRole) : Position 3 × PhysicalTile 3 Label :=
  let raw := storeInitialCell (s,b) k
  let q := northShift (sourceStoreY (step s b).1) raw.1
  (q,nativeStoreTile true s b q (shiftedStoreTile true s b raw.1 raw.2))

/-- The actual shifted and native-patched source north-run cell. -/
def northCell (s : State) (b : Bool) (i : Fin (northRunCount b (step s b).1)) :
    Position 3 × PhysicalTile 3 Label :=
  let qt := rawStoreRoleCell ⟨(s,b),Sum.inr (Sum.inl i)⟩
  let q := northShift (sourceStoreY (step s b).1) qt.1
  (q,nativeStoreTile true s b q (shiftedStoreTile true s b qt.1 qt.2))

def northPort (s : State) (b : Bool) (i : Nat) : Label :=
  let l := Label.north (.northPath (transition true s b) i)
  if hasTail s then .downDown l else l

def bridgePort (s : State) (b outgoing : Bool) : Label :=
  let l := Label.north (.bridge (transition true s b) 0 outgoing)
  if hasTail s then .downDown l else l

def bridgeCell (s : State) (b : Bool) : Position 3 × PhysicalTile 3 Label :=
  let qt := storeBridge true s b
  (qt.1,nativeStoreTile true s b qt.1 qt.2)

/-- A native-patched source terminal role after the north shift. -/
def terminalCell (s : State) (b : Bool) (k : StoreTerminalRole) :
    Position 3 × PhysicalTile 3 Label :=
  let qt := storeTerminalCell (s,b) k
  let q := northShift (sourceStoreY (step s b).1) qt.1
  (q,nativeStoreTile true s b q (shiftedStoreTile true s b qt.1 qt.2))

/-- The five odd terminal receivers after topDrop, in their semantic source
order. Their incoming repair namespace is distinct from the crossing ports. -/
inductive TerminalBodyRole where
  | lowerTurn | eastZero | eastOne | eastDrop | returnPort
  deriving DecidableEq

def terminalBodyRole : TerminalBodyRole → StoreTerminalRole
  | .lowerTurn => .lowerTurn | .eastZero => .eastZero | .eastOne => .eastOne
  | .eastDrop => .eastDrop | .returnPort => .returnPort

def terminalBodyIndex : TerminalBodyRole → Nat
  | .lowerTurn => 0 | .eastZero => 1 | .eastOne => 2 | .eastDrop => 3 | .returnPort => 4

def terminalBodyFace : TerminalBodyRole → Direction 3
  | .lowerTurn | .returnPort => zp
  | .eastZero | .eastOne | .eastDrop => xm

def terminalBodyPort (s : State) (b : Bool) (k : TerminalBodyRole) : Label :=
  let l := Label.north (.oddRepair (transition true s b) (terminalBodyIndex k))
  if hasTail s then .downDown l else l

end Tile.Construction.Prefix.StoreRoute



end

-- source: Tile.Construction.Prefix.EvenWire
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenWire

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW Tag tag num ofTag Incomparable preT)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

/-- The even spelling of a wire.  The seal wires and the launch keep their odd spelling. -/
def spellE : W → String
  | .rEdge p k => Tile.Construction.Prefix.Stitch.edge p k
  | .rLower true => Tile.Construction.Prefix.Stitch.firstLabel .lowerFirst
  | .rLower false => Tile.Construction.Prefix.Stitch.firstLabel .lowerMiddle
  | .rWestIn => Tile.Construction.Prefix.Stitch.firstLabel .west
  | .rUpper => Tile.Construction.Prefix.Stitch.firstLabel .head
  | .rTailFork => Tile.Construction.Prefix.Stitch.finalLabel .tail
  | .rArrive => Tile.Construction.Prefix.Stitch.finalLabel .west
  | .resetEntry => Tile.Construction.Prefix.Stitch.resetEntry
  | .fromHead => Tile.Construction.Prefix.Stitch.returnEntry
  | .toQ0 => Tile.Construction.Prefix.Stitch.returnExit
  | .retE i => Tile.Construction.Prefix.Return.spellEven (.entrance i)
  | .retM i => Tile.Construction.Prefix.Return.spellEven (.middle i)
  | .retT i => Tile.Construction.Prefix.Return.spellEven (.terminal i)
  | .retFork => Tile.Construction.Prefix.Return.spellEven .forkIn
  | .retCont => Tile.Construction.Prefix.Return.spellEven .continuePort
  | .retStop => Tile.Construction.Prefix.Return.spellEven .stopPort
  | w => spellW w

/-- The closed prefix of a tag in the even spelling. -/
def preE : Tag → String
  | .rEdge p => "c43-r1-Q6SER-working-reset-even[" ++ "c43-r1-edge[" ++
      Tile.Construction.Prefix.Stitch.edgeStem p ++ ","
  | .rLower true => spellE (.rLower true)
  | .rLower false => spellE (.rLower false)
  | .rWestIn => spellE .rWestIn
  | .rUpper => spellE .rUpper
  | .rTailFork => spellE .rTailFork
  | .rArrive => spellE .rArrive
  | .resetEntry => spellE .resetEntry
  | .fromHead => spellE .fromHead
  | .toQ0 => spellE .toQ0
  | .retE => "c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ","
  | .retM => "c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ","
  | .retT => "c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ","
  | .retFork => spellE .retFork
  | .retCont => spellE .retCont
  | .retStop => spellE .retStop
  | t => preT t

/-- The rest of an even spelling after its closed prefix. -/
def restE : W → String
  | .rEdge _ k => toString k ++ "]" ++ "]"
  | .retE i | .retM i | .retT i => toString i ++ "]" ++ "]"
  | .sEdge _ i => toString i ++ "]" ++ "]"
  | _ => ""

/-- The rest of an even spelling, from the tag and the numeric parameter. -/
def restTE : Tag → ℕ → String
  | .rEdge _, k | .sEdge _, k | .retE, k | .retM, k | .retT, k => toString k ++ ("]" ++ "]")
  | _, _ => ""

/-- Even spelling of a typed tile. -/
def spellTileE (t : PhysicalTile 3 W) : PhysicalTile 3 String := fun e => (t e).map spellE

/-- The typed CHAIN role of a respelled stitch role (`none` for the cap re-entry). -/
def toChain : Tile.Construction.Prefix.Stitch.StitchRole →
    Option Tile.Construction.Passes.Lift.ChainStock.Role
  | .workingReset p i => some (.inl (.inl ⟨p, i⟩))
  | .resetFork b => some (.inl (.inr b))
  | .periodicReturn r => some (.inr (.inl r))
  | .capReentry => none

/-- The retained even seal edge received from the cap re-entry. -/
def cap14 : String := "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,cap,14]]"

end Tile.Construction.Prefix.EvenWire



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

/-- The roles of the CHAIN union. -/
abbrev Role := Tile.Construction.Passes.Lift.ChainStock.Role

/-- The outputs of a tile, read on a face. -/
def ioOut : List (Direction 3 × W) → Direction 3 → Option W
  | [], _ => none
  | (o, w) :: rest, e => if e = o then some w else ioOut rest e

/-- A tile with input `(a, wa)` and outputs `outs`. -/
def ioT (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) : PhysicalTile 3 W :=
  fun e => if e = a then some wa else ioOut outs e

/-- The point before index `i` of a reset phase (its producer at `0`). -/
def rPrev (p : ResetPhase) (i : Fin (points p).length) : Pt :=
  if h : i.val = 0 then Tile.Construction.Prefix.WorkingReset.producer p
  else (points p)[i.val - 1]'(by omega)

/-- The input wire of the first reset tile of a phase. -/
def firstW : ResetPhase → W
  | .tail => .resetEntry
  | .lowerFirst => .rLower true
  | .lowerMiddle => .rLower false
  | .west => .rWestIn
  | .head => .rUpper

/-- The final output wire of a reset phase. -/
def finalW : ResetPhase → W
  | .tail => .rTailFork
  | .lowerFirst | .lowerMiddle => .rWestIn
  | .west => .rArrive
  | .head => .fromHead

/-- Reset serial input face. -/
def rInF (p : ResetPhase) (i : Fin (points p).length) : Direction 3 :=
  toward (points p)[i.val] (rPrev p i)

/-- Reset serial output face. -/
def rOutF (p : ResetPhase) (i : Fin (points p).length) : Direction 3 :=
  if h : i.val + 1 < (points p).length then toward (points p)[i.val] (points p)[i.val + 1]
  else Tile.Construction.Prefix.WorkingReset.finalDirection p

/-- Reset serial input wire. -/
def rInW (p : ResetPhase) (i : Fin (points p).length) : W :=
  if i.val = 0 then firstW p else .rEdge p (i.val - 1)

/-- Reset serial output wire. -/
def rOutW (p : ResetPhase) (i : Fin (points p).length) : W :=
  if i.val + 1 < (points p).length then .rEdge p i.val else finalW p

/-- Typed return ports as wires. -/
def retW : Tile.Construction.Prefix.Return.Port → W
  | .entrance i => .retE i
  | .middle i => .retM i
  | .terminal i => .retT i
  | .forkIn => .retFork
  | .continuePort => .retCont
  | .stopPort => .retStop
  | .fromHead => .fromHead
  | .toQ0 => .toQ0

/-- Return input face. -/
def retInF : Tile.Construction.Prefix.Return.Role → Direction 3
  | .entrance i => if i.val = 0 then zp else if i.val = 33 then ym else xm
  | .middle i => if i.val = 0 then yp else if i.val = 1 then zp else if i.val = 33 then ym else xm
  | .terminal i => if i.val = 0 ∨ i.val = 35 then xp else if i.val = 1 then ym
      else if i.val = 2 ∨ 23 ≤ i.val then zp else if i.val ≤ 4 then xm else yp
  | .fork => zm

/-- Return input wire. -/
def retInW : Tile.Construction.Prefix.Return.Role → W
  | .entrance i => if i.val = 0 then .fromHead else .retE i.val
  | .middle i => if i.val = 0 then .retCont else .retM i.val
  | .terminal i => if i.val = 0 then .retStop else .retT i.val
  | .fork => .retFork

/-- Return outputs. -/
def retOuts : Tile.Construction.Prefix.Return.Role → List (Direction 3 × W)
  | .entrance i => [(if i.val = 32 then yp else if i.val = 34 then zp else xp,
      if i.val = 34 then .retFork else .retE (i.val + 1))]
  | .middle i => [(if i.val = 0 then zm else if i.val = 32 then yp else if i.val = 34 then zp
      else xp, if i.val = 34 then .retFork else .retM (i.val + 1))]
  | .terminal i => [(if i.val = 0 then yp else if i.val = 1 then zm else if i.val ≤ 3 then xp
      else if i.val ≤ 21 then ym else if i.val ≤ 33 then zm else xm,
      if i.val = 35 then .toQ0 else .retT (i.val + 1))]
  | .fork => [(ym, .retCont), (xm, .retStop)]

/-- Typed seal ports as wires. -/
def sealW : Tile.Construction.Prefix.SealLN.Port → W
  | .edge p i => .sEdge p i
  | .forkIn => .sFork
  | .continuePort => .sCont
  | .stopPort => .sStop
  | .originalReset => .resetEntry
  | .directReturn => .toQ0
  | .launch => .launch

open Tile.Construction.Prefix.SealLN (Phase) in
/-- The point before index `j` of a seal phase. -/
def sPrev (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) : Pt :=
  if h : j.val = 0 then Tile.Construction.Prefix.SealLN.producer p
  else (Tile.Construction.Prefix.SealLN.points p)[j.val - 1]'(by omega)

open Tile.Construction.Prefix.SealLN (Phase) in
/-- Seal serial input face. -/
def sInF (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) : Direction 3 :=
  toward (Tile.Construction.Prefix.SealLN.points p)[j.val] (sPrev p j)

open Tile.Construction.Prefix.SealLN (Phase) in
/-- Seal serial output face. -/
def sOutF (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) : Direction 3 :=
  if h : j.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length then
    toward (Tile.Construction.Prefix.SealLN.points p)[j.val]
        (Tile.Construction.Prefix.SealLN.points p)[j.val + 1]
  else Tile.Checker.TreeStock.zp

open Tile.Construction.Prefix.SealLN (Phase) in
/-- Seal serial input wire. -/
def sInW (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) : W :=
  if j.val = 0 then sealW (Tile.Construction.Prefix.SealLN.firstPort p) else .sEdge p (j.val - 1)

open Tile.Construction.Prefix.SealLN (Phase) in
/-- Seal serial output wire. -/
def sOutW (p : Phase) (j : Fin (Tile.Construction.Prefix.SealLN.points p).length) : W :=
  if j.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length then .sEdge p j.val
  else sealW (Tile.Construction.Prefix.SealLN.finalPort p)

/-- Seal input face. -/
def sealInF : Tile.Construction.Prefix.SealLN.Role → Direction 3
  | .cap i => if i.val = 0 then xp else sInF .cap (Tile.Construction.Prefix.SealLN.capIndex i)
  | .west i => sInF .west i
  | .head i => sInF .head i
  | .fork => zm

/-- Seal input wire. -/
def sealInW : Tile.Construction.Prefix.SealLN.Role → W
  | .cap i => if i.val = 0 then .toQ0 else sInW .cap (Tile.Construction.Prefix.SealLN.capIndex i)
  | .west i => sInW .west i
  | .head i => sInW .head i
  | .fork => .sFork

/-- Seal outputs. -/
def sealOuts : Tile.Construction.Prefix.SealLN.Role → List (Direction 3 × W)
  | .cap i => [(sOutF .cap (Tile.Construction.Prefix.SealLN.capIndex i),
      sOutW .cap (Tile.Construction.Prefix.SealLN.capIndex i))]
  | .west i => [(sOutF .west i, sOutW .west i)]
  | .head i => [(sOutF .head i, sOutW .head i)]
  | .fork => [(zp, .sCont), (xm, .sStop)]

/-- **Input face** of a role. -/
def inF : Role → Direction 3
  | .inl (.inl ⟨p, i⟩) => rInF p i
  | .inl (.inr _) => xp
  | .inr (.inl r) => retInF r
  | .inr (.inr r) => sealInF r

/-- **Input wire** of a role. -/
def inW : Role → W
  | .inl (.inl ⟨p, i⟩) => rInW p i
  | .inl (.inr b) => if b then .rTailFork else .rArrive
  | .inr (.inl r) => retInW r
  | .inr (.inr r) => sealInW r

/-- **Outputs** of a role. -/
def outs : Role → List (Direction 3 × W)
  | .inl (.inl ⟨p, i⟩) => [(rOutF p i, rOutW p i)]
  | .inl (.inr b) => [(zm, .rLower b), (zp, .rUpper)]
  | .inr (.inl r) => retOuts r
  | .inr (.inr r) => sealOuts r

/-- **The typed tile of a role.** -/
def TW (r : Role) : PhysicalTile 3 W := ioT (inF r) (inW r) (outs r)

/-- Spelling of a typed tile. -/
def spellTile (t : PhysicalTile 3 W) : PhysicalTile 3 String := fun e => (t e).map spellW

end Tile.Construction.Prefix.ProbeTailRouteChainTyped



end

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

/-- The framed working-reset role. -/
def frameRole (turn : Fin 4) (r : ResetRole) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (faces r)

/-- The last head tile of the working reset. -/
abbrev headLast :
    ResetRole := .inl ⟨.head, Tile.Construction.Reset.WorkingResetFibres.lastIndex .head⟩

/-- The periodic-return entrance tile receiving the direct-return head seam. -/
abbrev entranceTile : PhysicalTile 3 String :=
  Tile.Construction.Prefix.Return.faces (.entrance ⟨0, by decide⟩)

/-- The designated input face of a working-reset role. -/
def roleIn : ResetRole → Direction 3
  | .inl ⟨p, i⟩ => Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i
  | .inr _ => xp

/-- A framed working-reset role with its designated input direction. -/
def ResetChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r : ResetRole, x = frameRole turn r ∧ turnJ turn (roleIn r) = d

end Tile.Construction.Prefix.WorkingResetContact



end

-- source: Tile.Construction.Prefix.EvenLoMarkerReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.OutputLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

/-- An internal description of the actual output constructors. -/
inductive Good : Label → Prop
  | lo (q : State) (n : Nat) (hq : q ≠ .head) : Good (.north (.lo false q n))
  | wrappedLo (q : State) (n : Nat) : Good (.downDown (.north (.lo false q n)))
  | markIn (q : State) : Good (.markIn false q)
  | markEdge (q : State) (n : Nat) : Good (.markEdge false q n)
  | guide (q : State) : Good (.guide false q .entrance)
  | backwriteIn : Good .backwriteIn

end Tile.Construction.Prefix.EvenLoMarkerReceivers.OutputLabels

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

abbrev lo_wrapped := Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped

inductive LoRole where
  | first | middle | last
  deriving DecidableEq

def lo_ordinal : LoRole → Nat
  | .first => 0 | .middle => 1 | .last => 2

def lo_position : LoRole → Position 3
  | .first => pos 5 1 0 | .middle => pos 6 1 0 | .last => pos 7 1 0

def lo_inputPort (s : State) (b : Bool) (r : LoRole) : Label :=
  lo_wrapped s (.north (.lo false (step s b).2 (lo_ordinal r)))

def lo_output (s : State) (b : Bool) : LoRole → Direction 3
  | .first | .middle => xp
  | .last => if hasTail s || isTrigger s b then zm else xp

def lo_query (s : State) (b : Bool) : LoRole → Label
  | .first => lo_wrapped s (.north (.lo false (step s b).2 1))
  | .middle => lo_wrapped s (.north (.lo false (step s b).2 2))
  | .last => if hasTail s then .markIn false (step s b).2
      else if isTrigger s b then .backwriteIn
      else .guide false (step s b).2 .entrance

def lo_tile (s : State) (b : Bool) (r : LoRole) : PhysicalTile 3 Label :=
  tile2 xm (lo_inputPort s b r) (lo_output s b r) (lo_query s b r)

def lo_move (s : State) (b : Bool) (r : LoRole) : PhysicalMove 3 Label :=
  (lo_position r, lo_tile s b r)

def lo_spelledMove (s : State) (b : Bool) (r : LoRole) : PhysicalMove 3 String :=
  (lo_position r, spellTile (lo_tile s b r))

theorem lo_detour_head : Tile.Construction.Prefix.EvenStation.detour.head?=some (7,1,-1) := rfl

theorem lo_detour_pos : 0<Tile.Construction.Prefix.EvenStation.detour.length := by
  cases he : Tile.Construction.Prefix.EvenStation.detour with
  | nil =>
    have h := lo_detour_head
    rw [he] at h
    cases h
  | cons q rest => simp only [he,List.length_cons]; omega

def lo_markerFirst (next : State) : PhysicalMove 3 String :=
  (pos 7 1 (-1),spellTile (Tile.Construction.Prefix.Tail.markerTile false next 0))

def lo_detourFirst : PhysicalMove 3 String :=
  (let q := Tile.Construction.Prefix.EvenStation.detour[0]'lo_detour_pos
   pos q.1 q.2.1 q.2.2,
   Tile.Construction.Prefix.EvenStation.detourTile ⟨0,lo_detour_pos⟩)

def lo_guideFirst (s : State) (b : Bool) : PhysicalMove 3 String :=
  (pos 8 1 0,spellTile (firstGuideTile false s b (pos 8 1 0)
    (Tile.Construction.Prefix.Guide.guideTile false (step s b).2 0)))

def lo_exitMove (s : State) (b : Bool) : PhysicalMove 3 String :=
  if hasTail s then lo_markerFirst (step s b).2
  else if isTrigger s b then lo_detourFirst else lo_guideFirst s b

def lo_nextMove (s : State) (b : Bool) : LoRole → PhysicalMove 3 String
  | .first => lo_spelledMove s b .middle
  | .middle => lo_spelledMove s b .last
  | .last => lo_exitMove s b

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

def marker_input (i : Fin 90) : Direction 3 :=
  toward (markerPoint i) (markerPrev i)

def marker_output (i : Fin 90) : Direction 3 :=
  toward (markerPoint i) (markerNext i)

def marker_query (s : State) (b : Bool) (i : Fin 90) : Label :=
  markerOutgoing false (step s b).2 i

def marker_move (s : State) (b : Bool) (i : Fin 90) : PhysicalMove 3 Label :=
  let q := markerPoint i
  (pos q.1 q.2.1 q.2.2, markerTile false (step s b).2 i)

def marker_spelledMove (s : State) (b : Bool) (i : Fin 90) : PhysicalMove 3 String :=
  ((marker_move s b i).1, spellTile (marker_move s b i).2)

def marker_guideFirst (s : State) (b : Bool) : PhysicalMove 3 Label :=
  (pos 8 1 0, firstGuideTile false s b (pos 8 1 0)
    (Tile.Construction.Prefix.Guide.guideTile false (step s b).2 0))

def marker_nextMove (s : State) (b : Bool) (i : Fin 90) : PhysicalMove 3 Label :=
  if h : i.val + 1 < 90 then marker_move s b ⟨i.val + 1,h⟩
  else marker_guideFirst s b

def marker_spellMove (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (m.1, spellTile m.2)

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.StationShift

def PostKey : Label → Option Unit
  | .markIn false _ => some ()
  | .markEdge false _ _ => some ()
  | .guide false _ .entrance => some ()
  | _ => none

def NoPost (t : PhysicalTile 3 Label) : Prop :=
  ∀ d, (t d).bind PostKey = none

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

def postGuideTile (s : State) (b : Bool) (i : Fin 63) : PhysicalTile 3 Label :=
  let q := Tile.Construction.Prefix.Guide.thisPoint i
  firstGuideTile false s b (pos q.1 q.2.1 q.2.2)
    (Tile.Construction.Prefix.Guide.guideTile false (step s b).2 i)

def PostLabel (l : Label) : Prop :=
  (∃ q, l = .markIn false q) ∨
  (∃ q j, l = .markEdge false q j) ∨
  (∃ q, l = .guide false q .entrance)

inductive PostSource (t : PhysicalTile 3 Label) : Prop where
  | native (s : State) (b : Bool) (q : Position 3)
      (hm : (q,t) ∈ Tile.Construction.Prefix.EvenStation.native s b)
  | marker (next : State) (i : Fin 90) (he : t=markerTile false next i)
  | guide (s : State) (b : Bool) (i : Fin 63) (he : t=postGuideTile s b i)
  | fork (s : State) (b : Bool) (he : t=forkTile false s b)

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (reader native evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

inductive LoKey where
  | one (next : State) | two (next : State) | detour
  deriving DecidableEq

def lo_key : Label → Option LoKey
  | .north (.lo false next 1) => some (.one next)
  | .north (.lo false next 2) => some (.two next)
  | .downDown l => lo_key l
  | .backwriteIn => some .detour
  | _ => none

def LoFree (t : PhysicalTile 3 Label) : Prop :=
  ∀ d,(t d).bind lo_key=none

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

/-- This intermediate fact is produced from the original source constructors. -/
def OutputGood (s : State) (b : Bool) (k : Nat) : Prop :=
  ∃ l : Label, (cell s b k).2 (outDir s b k) = some (evenSpell l) ∧
    OutputLabels.Good l

end Tile.Construction.Prefix.EvenLoMarkerReceivers

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers



end

-- source: Tile.Construction.Prefix.ReturnFaces
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.ReturnPath

/-- The exact native label wrapper used on the return and LO pieces. -/
def wrapped (s : State) (l : Label) : Label := if hasTail s then .downDown l else l

/-- Canonical port for each source edge. The LO port carries the successor
state only; it must not be treated as an injective encoding of its predecessor. -/
def port (s : State) (b : Bool) : Edge s b → Label
  | .ordinary i _ _ => internalLabel s b (.path i.val)
  | .intoBridge _ _ => internalLabel s b (.bridge false)
  | .outOfBridge _ _ _ => internalLabel s b (.bridge true)
  | .toLo _ _ => wrapped s (.north (.lo true (step s b).2 0))

/-- Native first-cell entrance is downward for tail stations and otherwise
the original predecessor direction. Other path roles keep their input face. -/
def pathIn (s : State) (b : Bool) (i : PathIndex s b) : Direction 3 :=
  if hasTail s && i.val=0 then zm
  else toward (returnPoint true (step s b).1 i) (predecessor true (step s b).1 i)

end Tile.Construction.Prefix.ReturnFaces



end

-- source: Tile.Construction.Prefix.SealReceivers
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.SealReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (ioT spellTile TW inF inW outs sealInF sealInW sealOuts sOutW sInW)

open Tile.Construction.Prefix.SealLN (Role Phase)

/-- The CHAIN roles: working reset, periodic return, retained seal. -/
abbrev CRole := Tile.Construction.Passes.Lift.ChainStock.Role

/-- A seal role as a CHAIN role. -/
abbrev cr (r : Role) : CRole := .inr (.inr r)

/-- The framed retained seal role. -/
def frameRole (turn : Fin 4) (r : Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Prefix.SealLN.faces r)

/-- A framed CHAIN role whose designated input is the given face. -/
def ChainChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r : CRole, x = Tile.Construction.Frames.Frozen.tile turn
      (Tile.Construction.Passes.Lift.ChainStock.faces r) ∧
    turnJ turn (inF r) = d

end Tile.Construction.Prefix.SealReceivers



end


