-- Prove2me | Definitions.hex_c8.hex_a6.Def_Tile_Construction_Passes_Tdn_StructJ
-- name    : Tile_Construction_Passes_Tdn_StructJ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:10:24.800734+00:00
-- url     : https://prove2.me/theorems/c8a697f0-ece6-4316-aded-3a15e6cfb714
-- title:
--   Tile.Construction.Passes.Tdn.StructJ
-- statement:
--   The R5 TDN stations in a joint system, over structural tiles.
--
--   Definition layer of module `Tile.Construction.Passes.Tdn.StructJ` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/StructJ.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_67.hex_aa.Def_Tile_Construction_Passes_Lift_Lift1J
import Definitions.hex_31.hex_2f.Def_Tile_Construction_Travel_J
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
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
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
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
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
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
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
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

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

/-- The LIFT parity of a TDN parity (`true` is odd). -/
def par (p : Bool) : Tile.Construction.Passes.Lift.Lift1J.Parity := if p then .odd else .even

section Mirror

def tile3L (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3) (g₂ : LL)
    (d₃ : Direction 3) (g₃ : LL) : PhysicalTile 3 LL := fun d =>
  if d = d₁ then some g₁ else if d = d₂ then some g₂ else if d = d₃ then some g₃ else none

/-- Mirror of `Tile.Construction.Passes.Tdn.Station.reader`. -/
def readerN (b : Bool) : List MoveL :=
  [(pos (-1) 1 1, tile2L zm (.lo false 3) xp (.ln 0)),
   (pos 0 1 1, tile2L xm (.ln 0) xp (.ln 1)),
   (pos 1 1 1, tile2L xm (.ln 1) zm .bi),
   (pos 1 1 0, tile2L zp .bi xp .cp),
   (pos 2 1 0, tile3L xm .cp ym (.branch false) yp (.branch true))] ++
  if b then
    [(pos 2 2 0, tile2L ym (.branch true) xm (.q true)),
     (pos 1 2 0, tile2L xp (.q true) yp (.d true)),
     (pos 1 3 0, tile2L ym (.d true) xm (.sa b))]
  else
    [(pos 2 0 0, tile2L yp (.branch false) xm (.q false)),
     (pos 1 0 0, tile2L xp (.q false) ym (.d false)),
     (pos 1 (-1) 0, tile2L yp (.d false) xm (.sa b))]

/-- Mirror of `Tile.Construction.Passes.Tdn.Station.store`. -/
def storeN (p b : Bool) : List MoveL :=
  let ys := sourceStartY b
  let y := sourceStoreY b
  let x := storeX p
  let start : List MoveL := if p then
    [(pos 0 ys 0, tile2L xp (.sa b) xm (.store .saSa2)),
     (pos (-1) ys 0, tile2L xp (.store .saSa2) zp (.store .saSb))]
    else [(pos 0 ys 0, tile2L xp (.sa b) zp (.store .saSb))]
  let middle : List MoveL :=
    [(pos x ys 1, tile2L zm (.store .saSb) zp (.store .sbSc)),
     (pos x ys 2, tile2L zm (.store .sbSc) yp (.northPath 0))] ++
    (List.range (northRunCount b)).map (fun (k : Nat) =>
      (pos x (ys + 1 + (k : Int)) 2, tile2L ym (.northPath k) yp (.northPath (k + 1))))
  let k := northRunCount b
  let finish : List MoveL := if p then
    [(pos (-1) y 2, tile2L ym (.northPath k) zm (.oddRepair 0)),
     (pos (-1) y 1, tile2L zp (.oddRepair 0) xp (.oddRepair 1)),
     (pos 0 y 1, tile2L xm (.oddRepair 1) xp (.oddRepair 2)),
     (pos 1 y 1, tile2L xm (.oddRepair 2) xp (.oddRepair 3)),
     (pos 2 y 1, tile2L xm (.oddRepair 3) zm (.oddRepair 4)),
     (pos 2 y 0, tile2L zp (.oddRepair 4) xp (.returnPath 0))]
    else
    [(pos 0 y 2, tile2L ym (.northPath k) xp (.evenJog 0)),
     (pos 1 y 2, tile2L xm (.evenJog 0) xp (.evenJog 1)),
     (pos 2 y 2, tile2L xm (.evenJog 1) zm (.evenDrop 0)),
     (pos 2 y 1, tile2L zp (.evenDrop 0) zm (.evenDrop 1)),
     (pos 2 y 0, tile2L zp (.evenDrop 1) xp (.returnPath 0))]
  start ++ middle ++ finish

/-- Mirror of `Tile.Construction.Passes.Tdm.North.returnTile`. -/
def returnTileN (p b : Bool) (i : Fin (returnPoints p b).length) : PhysicalTile 3 LL :=
  let points := returnPoints p b
  let here := points[i.val]'i.isLt
  let prev := if i.val = 0 then (2, sourceStoreY b, 0)
    else (returnPoints p b)[i.val - 1]'(by omega)
  let next := if h : i.val + 1 < points.length then
      points[i.val + 1]'h
    else if p then (7,1,0) else (5,1,0)
  let output : LL := if i.val + 1 < points.length then .returnPath (i.val + 1) else .lo true 0
  tile2L (toward here prev) (.returnPath i.val) (toward here next) output

/-- Mirror of `Tile.Construction.Passes.Tdm.North.returning`. -/
def returningN (p b : Bool) : List MoveL :=
  (List.finRange (returnPoints p b).length).map fun i =>
    (point ((returnPoints p b)[i.val]'i.isLt), returnTileN p b i)

/-- Mirror of `Tile.Construction.Passes.Tdn.Station.loTail`. -/
def loTailN (p : Bool) : List MoveL :=
  if p then
    [(pos 7 1 0, tile2L xm (.lo true 0) zp (.lo true 3))]
  else
    [(pos 5 1 0, tile2L xm (.lo true 0) xp (.lo true 1)),
     (pos 6 1 0, tile2L xm (.lo true 1) xp (.lo true 2)),
     (pos 7 1 0, tile2L xm (.lo true 2) zp (.lo true 3))]

def rawNativeN (p b : Bool) : List MoveL :=
  readerN b ++ storeN p b ++ returningN p b ++ loTailN p

/-- Mirror of `Tile.Construction.Passes.Tdn.Station.patchLo3`. -/
def patchLo3N (q : Position 3) (t : PhysicalTile 3 LL) : PhysicalTile 3 LL :=
  if q = pos 7 1 0 then setFaceL (setFaceL t zp none) xp (some (.guide .entrance)) else t

def bridge0N (p b : Bool) : MoveL :=
  (pos (storeX p) (sourceStoreY b) 2, tile2L ym (.bridge 0 false) yp (.bridge 0 true))

def bridge1N (p b : Bool) : MoveL :=
  (pos (if p then 5 else 3) (sourceStoreY b) 3, tile2L yp (.bridge 1 false) ym (.bridge 1 true))

/-- Mirror of `Tile.Construction.Passes.Tdn.Station.nativeStation` (north17 bridges, LO3 patch). -/
def nativeStationN (p b : Bool) : List MoveL :=
  let y := sourceStoreY b
  let x₀ := storeX p
  let x₁ : Int := if p then 5 else 3
  (rawNativeN p b).flatMap fun (q, t) =>
    let patched :=
      if q = pos x₀ (y - 1) 2 then setFaceL t yp (some (.bridge 0 false))
      else if q = pos x₀ y 2 then setFaceL t ym (some (.bridge 0 true))
      else if q = pos x₁ y 3 then setFaceL t ym (some (.bridge 1 false))
      else if q = pos x₁ (y - 1) 3 then setFaceL t yp (some (.bridge 1 true))
      else t
    let translated : MoveL := (northShift y q, patchLo3N q patched)
    if q = pos x₀ y 2 then [bridge0N p b, translated]
    else if q = pos x₁ y 3 then [translated, bridge1N p b]
    else [translated]

/-- The north crossing's old label. -/
def northCrossedN (b : Bool) : LL := .northPath (if b then 9 else 13)

/-- The return crossing's old label. -/
def returnCrossedN (p b : Bool) : LL :=
  .returnPath (9 + (if p then 4 else 0) + (if b then 2 else 0))

/-- Mirror of `Tile.Construction.Passes.Tdn.Station.outerBaseMove`. -/
def outerBaseMoveN (p b : Bool) (m : MoveL) : MoveL :=
  let q := m.1
  let t := m.2
  let changed :=
    if q = northBefore p then setFaceL t yp (some (.shear (northCrossedN b) 0))
    else if q = northAfter p then
      setFaceL (setFaceL t ym none) zp (some (.shear (northCrossedN b) 7))
    else if q = returnBefore p then setFaceL t ym (some (.shear (returnCrossedN p b) 0))
    else if q = returnAfter p then
      setFaceL (setFaceL t yp none) zm (some (.shear (returnCrossedN p b) 7))
    else t
  (outerShift q, changed)

/-- Mirror of `Tile.Construction.Passes.Tdn.Station.shearBridgeTile`. -/
def shearBridgeTileN (crossed : LL) (k : ℕ) (incoming outgoing : Direction 3) :
    PhysicalTile 3 LL :=
  tile2L incoming (.shear crossed k) outgoing (.shear crossed (k + 1))

/-- Mirror of `Tile.Construction.Passes.Tdn.Station.bridgeTile`. -/
def bridgeTileN (p b : Bool) : Tile.Construction.Passes.Tdn.Station.Crossing → Fin 7 →
    PhysicalTile 3 LL
  | .north, k =>
      if k.val = 0 then shearBridgeTileN (northCrossedN b) 0 ym zm
      else shearBridgeTileN (northCrossedN b) k.val zp zm
  | .returning, k =>
      if k.val = 0 then shearBridgeTileN (returnCrossedN p b) 0 yp zp
      else shearBridgeTileN (returnCrossedN p b) k.val zm zp

/-- The descending north bridge chain, at `(storeX p, 13, 2 - k)`. -/
def northBridgeMovesN (p b : Bool) : List MoveL :=
  List.ofFn fun k : Fin 7 => (pos (storeX p) 13 (2 - (k.val : Int)), bridgeTileN p b .north k)

/-- The ascending return bridge chain, at `(returnX p, 12, -4 + k)`. -/
def returnBridgeMovesN (p b : Bool) : List MoveL :=
  List.ofFn fun k : Fin 7 =>
    (pos (returnX p) 12 (-4 + (k.val : Int)), bridgeTileN p b .returning k)

/-- The outer-sheared native station, each bridge chain immediately before the
shifted upper endpoint (the `TdmStructuralStationOrder.orderedStation` order). -/
def orderedStationN (p b : Bool) : List MoveL :=
  (nativeStationN p b).flatMap fun m =>
    let moved := outerBaseMoveN p b m
    if m.1 = northAfter p then northBridgeMovesN p b ++ [moved]
    else if m.1 = returnAfter p then returnBridgeMovesN p b ++ [moved]
    else [moved]

/-- **The TDN station with local labels**, shape `(p, b)`: the sheared native
station, the 63-tile guide, the fork at `(31, 1, 0)`. -/
def stationN (p b : Bool) : List MoveL :=
  orderedStationN p b ++ guidePieceL ++ [(pos 31 1 0, forkTileL)]

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

/-- The TDN source spelling of the non-shear local labels of pass `j`,
parity `p`, bit `b`. -/
def spellBase (j : Pass) (p b : Bool) : LL → String
  | .lo _ n => Tile.Construction.Passes.Tdn.Core.lo j p n
  | .ln e => localLab j p "ln" [toString e.val]
  | .bi => localLab j p "bi" []
  | .cp => localLab j p "cp" []
  | .branch v => localLab j p "branch" [Tile.Construction.Passes.Tdn.Core.bitName v]
  | .q v => localLab j p "q" [Tile.Construction.Passes.Tdn.Core.bitName v]
  | .d v => localLab j p "d" [Tile.Construction.Passes.Tdn.Core.bitName v]
  | .sa v => Tile.Construction.Passes.Tdn.Station.sa j p v
  | .store e =>
      transitionLab j p b "store" [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e]
  | .northPath k => transitionLab j p b "np" [toString k]
  | .evenJog e => transitionLab j p b "even-jog" [toString e.val]
  | .evenDrop e => transitionLab j p b "even-drop" [toString e.val]
  | .oddRepair k => transitionLab j p b "odd-repair" [toString k]
  | .returnPath k => transitionLab j p b "return" [toString k]
  | .bridge k o => bridgeLab j p b k o
  | .guide .entrance => Tile.Construction.Passes.Tdn.Core.guideIn j p
  | .guide (.edge i) => Tile.Construction.Passes.Tdn.Core.guideEdge j p i
  | .guide .fork => Tile.Construction.Passes.Tdn.Core.guideFork j p
  | .reset => Tile.Construction.Passes.Tdn.Core.resetStart j p
  | .shear _ _ => ""
  | .missing => ""

/-- **The TDN source spelling of a local label**, with the TDN shear labels
(`shearSpelling`, `fam_tag = "tdn"`). -/
def spellN (j : Pass) (p b : Bool) : LL → String
  | .shear l k => Tile.Construction.Passes.Tdn.Core.shearSpelling (spellN j p b l) k
  | .missing => "<missing-crossing>"
  | l => spellBase j p b l

/-- The positioned north bridge chain of the TDN source (TDM order and cells). -/
def srcNorthBridgeMoves (j : Pass) (p b : Bool) : List Tile.Construction.Passes.Tdm.North.Move :=
  List.ofFn fun k : Fin 7 =>
    (pos (storeX p) 13 (2 - (k.val : Int)), Tile.Construction.Passes.Tdn.Station.bridgeTile j p
        b .north k)

/-- The positioned return bridge chain of the TDN source. -/
def srcReturnBridgeMoves (j : Pass) (p b : Bool) : List Tile.Construction.Passes.Tdm.North.Move :=
  List.ofFn fun k : Fin 7 =>
    (pos (returnX p) 12 (-4 + (k.val : Int)), Tile.Construction.Passes.Tdn.Station.bridgeTile j p
        b .returning k)

/-- **The positioned outer-sheared TDN source station**: `outerBaseMove` of the
source-native station, each bridge chain before the shifted upper endpoint. -/
def srcOrderedStation (j : Pass) (p b : Bool) : List Tile.Construction.Passes.Tdm.North.Move :=
  (Tile.Construction.Passes.Tdn.Station.nativeStation j p b).flatMap fun m =>
    let moved := Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b m
    if m.1 = northAfter p then srcNorthBridgeMoves j p b ++ [moved]
    else if m.1 = returnAfter p then srcReturnBridgeMoves j p b ++ [moved]
    else [moved]

/-- The positioned source guide of pass `j`, parity `p`. -/
def srcGuide (j : Pass) (p : Bool) : List Tile.Construction.Passes.Tdm.North.Move :=
  (List.finRange 63).map fun i =>
    (point (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i),
      GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel (j, p))
        (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i))

/-- **The positioned TDN source station** of pass `j`, parity `p`, bit `b`. -/
def srcStation (j : Pass) (p b : Bool) : List Tile.Construction.Passes.Tdm.North.Move :=
  srcOrderedStation j p b ++ srcGuide j p ++ [(pos 31 1 0,
      Tile.Construction.Passes.Tdn.GuideFork.forkTile j p)]

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- The annotated sheared TDN station of shape `(p, b)`. -/
def entsN (p b : Bool) : List Ent := annotate parentC (stationN p b)

/-- First and last entries: the LU at `(-1,1,1)` and the fork at `(31,1,0)`. -/
def endsOKN (p b : Bool) : Bool :=
  (match (entsN p b).head? with
    | some en => en.c == (-1, 1, 1) && tileEqB en.t (readerTileL false .lu)
    | none => false) &&
  (match (entsN p b).getLast? with
    | some en => en.c == (31, 1, 0)
    | none => false)

/-- Slab bounds for the separation of consecutive stations (as
`Tile.Construction.Passes.Lift.Lift1J`). -/
def slabOKN (p b : Bool) : Bool :=
  (entsN p b).all fun en =>
    decide (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) &&
    (en.c.1 != -1 || (decide (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) && en.c != parentC)) &&
    (en.c.1 != 31 || (en.c == (31, 1, 0) || decide (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9)))

/-- Distinct cells, off the guards and the parent cell. -/
def cellsOKN (p b : Bool) : Bool :=
  decide ((entsN p b).map Ent.c).Nodup &&
    ((entsN p b).all fun en =>
      en.c != readGuardC b && en.c != (31, 1, 1) && en.c != (31, 2, 0) && en.c != parentC)

/-- Global semantic labels of the TDN stations. -/
inductive GLab
  | rdr (j : Pass) (p : Bool) (l : LL)
  | prv (j : Pass) (p b : Bool) (l : LL)
  deriving DecidableEq

/-- Tag a local label in the context `(j, p, b)`. -/
def tag (j : Pass) (p b : Bool) : LL → GLab
  | .lo _ n => .rdr j p (.lo false n)
  | .ln e => .rdr j p (.ln e)
  | .bi => .rdr j p .bi
  | .cp => .rdr j p .cp
  | .branch b' => .rdr j p (.branch b')
  | .q b' => .rdr j p (.q b')
  | .d b' => .rdr j p (.d b')
  | .sa b' => .rdr j p (.sa b')
  | .guide g => .rdr j p (.guide g)
  | .reset => .rdr j p .reset
  | l => .prv j p b l

/-- The tag used for the receiver of a scoped label. -/
def tagFor (j : Pass) (p : Bool) : LL → LL → GLab
  | .branch b0 => tag j p b0
  | .q b0 => tag j p b0
  | .d b0 => tag j p b0
  | .sa b0 => tag j p b0
  | _ => tag j p false

/-- The stand-in for the keyed route's first tile (the reset tail), with only
its receiving face. -/
def t0Tile (j : Pass) (p : Bool) : PhysicalTile 3 GLab :=
  fun e => if e = ym then some (.rdr j p .reset) else none

/-- The entry of a station receiving a label. -/
def searchEnt (p b : Bool) (l : LL) : Option Ent :=
  (entsN p b).find? fun en => inLab en == l

/-- The receiving face of a private label, by search. -/
def searchDir (p b : Bool) (l : LL) : Direction 3 :=
  ((searchEnt p b l).map Ent.ind).getD xp

/-- **The receiver of a global label**: for a private label the entry of the
transition's station receiving it, for a scoped label its formula tile, for
the reset label the route stand-in. -/
def recvTile : GLab → Option (PhysicalTile 3 GLab)
  | .rdr j p .reset => some (t0Tile j p)
  | .rdr j p l => (recvF (par p) l).map (relabel (tagFor j p l))
  | .prv j p b l => (searchEnt p b l).map fun en => relabel (tag j p b) en.t

/-- The receiving face of a global label. -/
def dirG : GLab → Direction 3
  | .rdr _ _ l => dirF l
  | .prv _ p b l => searchDir p b l

/-- The tiles of the station of context `c = (j, p, b)`. -/
def ctxTiles (c : Pass × Bool × Bool) : List (PhysicalTile 3 GLab) :=
  (entsN c.2.1 c.2.2).map fun en => relabel (tag c.1 c.2.1 c.2.2) en.t

/-- **The reference stock**: every station tile of every context, and the
route stand-in of every pass and parity. -/
def stockG : Finset (PhysicalTile 3 GLab) :=
  (Finset.univ : Finset (Pass × Bool × Bool)).biUnion (fun c => (ctxTiles c).toFinset) ∪
    (Finset.univ : Finset (Pass × Bool)).image fun jp => t0Tile jp.1 jp.2

theorem mem_stockG_t0 (j : Pass) (p : Bool) : t0Tile j p ∈ stockG :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, p), Finset.mem_univ _, rfl⟩)

/-- Unit-strength glue on the global labels. -/
def refPhG : GluePhysics GLab := ⟨fun _ => 1⟩

/-- **The global reference system** (one-tile seed; only its receivers are used). -/
def globSys : System 3 GLab :=
  Tile.Construction.Travel.TdnJ.oneTileSystem refPhG stockG (t0Tile 0 false) (mem_stockG_t0 _ _)

/-- **The facts of one shape**, read from the per-shape checks. -/
structure ShapeFacts (p b : Bool) : Prop where
  ck : ∀ final, stationCk (par p) b final parentC (entsN p b) = true
  nodup : (privLabs (entsN p b)).Nodup
  cells : ((entsN p b).map Ent.c).Nodup
  off : ∀ en ∈ entsN p b,
    en.c ≠ readGuardC b ∧ en.c ≠ (31, 1, 1) ∧ en.c ≠ (31, 2, 0) ∧ en.c ≠ parentC
  head : ∃ en, (entsN p b).head? = some en ∧ en.c = (-1, 1, 1) ∧ en.t = readerTileL false .lu
  last : ∃ en, (entsN p b).getLast? = some en ∧ en.c = (31, 1, 0)
  slab : ∀ en ∈ entsN p b, (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) ∧
    (en.c.1 = -1 → (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) ∧ en.c ≠ parentC) ∧
    (en.c.1 = 31 → en.c = (31, 1, 0) ∨ (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9))

/-- All four shapes checked. -/
def AllShapes : Prop := ∀ p b : Bool, ShapeFacts p b

/-- The exit tile of the station `(j, p, b)`: the next station's LU
(non-final), or the keyed route's stand-in (final). -/
def exitTile (j : Pass) (p b final : Bool) : PhysicalTile 3 GLab :=
  if final then t0Tile j p else relabel (tag j p false) (readerTileL false .lu)

/-- **The station route of context `(j, p, b)`** in the reference system. -/
def routeG (j : Pass) (p b final : Bool) : List (PhysicalMove 3 GLab) :=
  (entsN p b).map (fun en => (P en.c, relabel (tag j p b) en.t)) ++
    [(P (exitCell final), exitTile j p b final)]

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

/-- **The structural TDN pass driver** of pass `j`, parity `p`, offset `v`,
tiles renamed by `F`. -/
def tdnDriverS (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (j : Pass) (p : Bool)
    (v : Position 3) : Driver 3 L' where
  State := Unit
  step _ _ := ()
  shift := P (-32, 0, 0)
  template _ b := ((entsN p b).map fun en =>
    (P en.c, F (relabel (tag j p b) en.t))).map (translateMove v)
  first _ b := translateMove v (P (-1, 1, 1), F (relabel (tag j p b) (readerTileL false .lu)))
  exit _ b final := translateMove v (P (exitCell final), F (exitTile j p b final))
  carried _ b final := (guardSet b final).image (Position.translate v)
  parent _ _ _ := {Position.translate v (P parentC)}
  live _ _ := true

end Driver

/-- **The TDN source spelling of the global labels.** -/
def spellG : GLab → String
  | .rdr j p l => spellN j p false l
  | .prv j p b l => spellN j p b l

/-- The local key tile: `zp` reads `odd-repair[4]` / `even-drop[1]`, `xp` writes
`return[0]`. -/
def keyL (p : Bool) : PhysicalTile 3 LL :=
  tile2L zp (if p then .oddRepair 4 else .evenDrop 1) xp (.returnPath 0)

/-- The key entry check of one shape. -/
def keyEntB (p β : Bool) : Bool :=
  (entsN p β).any fun en => en.c == (2, if β then 17 else 19, -7) && tileEqB en.t (keyL p)

/-- The TDN parity of a TRAVEL parity. -/
def parB (q : Tile.Construction.Travel.J.Parity) : Bool := decide (q = .odd)

end Tile.Construction.Passes.Tdn.StructJ


