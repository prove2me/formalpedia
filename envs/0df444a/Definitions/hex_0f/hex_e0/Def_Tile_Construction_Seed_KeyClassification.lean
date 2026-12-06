-- Prove2me | Definitions.hex_0f.hex_e0.Def_Tile_Construction_Seed_KeyClassification
-- name    : Tile_Construction_Seed_KeyClassification
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:23:16.684297+00:00
-- url     : https://prove2.me/theorems/0fe082c2-2087-4e10-9e35-761e7c9befaa
-- title:
--   Tile.Construction.Seed.KeyClassification
-- statement:
--   Source-family classification of the concrete R5 macroseed keys.
--
--   Definition layer of module `Tile.Construction.Seed.KeyClassification` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/KeyClassification.lean

import Definitions.hex_59.hex_41.Def_Tile_Construction_Seed_MacroSeedValid
import Definitions.hex_c5.hex_ea.Def_Tile_Construction_Seed_Inventory
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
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
import Init.Data.String.Lemmas.Pattern.Split.Basic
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
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Mathlib.Data.Multiset.Range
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
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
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

namespace Tile.Construction.Seed.KeyClassification

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Family.SeedTdn12Runtime (SourceRole sourceTile stationCount)

/-- The five non-parent face slots, in the bit order of `Tile.Construction.Family.Seed.node`. -/
def childSlot (parent : Fin 6) (i : Fin 5) : Fin 6 :=
  if h : i.val < parent.val then ⟨i.val, by omega⟩
  else ⟨i.val + 1, by omega⟩

def childIndex (parent j : Fin 6) (_h : j ≠ parent) : Fin 5 :=
  if hj : j.val < parent.val then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by omega⟩

/-- Read the source node mask directly from the five child faces. -/
def nodeMask (parent : Fin 6) (t : PhysicalTile 3 String) : Fin 32 :=
  Fin.ofBits (fun i : Fin 5 =>
    decide (t (Tile.Construction.Family.Seed.direction (childSlot parent i)) =
      Tile.Construction.Family.Seed.bond (childSlot parent i).val))

/-- A tile has one source parent bond and only blank or correctly named
source child bonds on its other five faces. -/
def NodeFaces (parent : Fin 6) (t : PhysicalTile 3 String) : Prop :=
  ∀ j : Fin 6,
    if j = parent then
      t (Tile.Construction.Family.Seed.direction j) = Tile.Construction.Family.Seed.bond
          (Tile.Construction.Family.Seed.oppositeCode parent.val)
    else
      t (Tile.Construction.Family.Seed.direction j) = none ∨
        t (Tile.Construction.Family.Seed.direction j) = Tile.Construction.Family.Seed.bond j.val

/-- A numeric key has at least one source-private SEED glue. -/
def PrivateFace (t : Tile.Construction.Seed.Columns.PTile) : Prop :=
  ∃ j : Fin 6, ∃ a : Fin 6, t (Tile.Construction.Family.Seed.direction j) = some a.val

instance (t : Tile.Construction.Seed.Columns.PTile) : Decidable (PrivateFace t) := by
  unfold PrivateFace
  infer_instance

instance (parent : Fin 6) (t : PhysicalTile 3 String) :
    Decidable (NodeFaces parent t) := by
  unfold NodeFaces
  infer_instance

def moved (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile) : PhysicalTile 3 String :=
  mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)

def SameFaces (u v : PhysicalTile 3 String) : Prop :=
  ∀ j : Fin 6, u (Tile.Construction.Family.Seed.direction j) =
      v (Tile.Construction.Family.Seed.direction j)

instance (u v : PhysicalTile 3 String) : Decidable (SameFaces u v) := by
  unfold SameFaces
  infer_instance

def PrivateShape (k : Fin 4) (e : Tile.Construction.Seed.Columns.Entry) : Prop :=
  (∃ p : Fin 6, NodeFaces p (moved k e.tile)) ∨
    SameFaces (moved k e.tile) (Tile.Construction.Family.SeedFrozenRoots.tdnRoot 0) ∨
    SameFaces (moved k e.tile) (Tile.Construction.Family.SeedFrozenRoots.tdnRoot 1)

instance (k : Fin 4) (e : Tile.Construction.Seed.Columns.Entry) :
    Decidable (PrivateShape k e) := by
  unfold PrivateShape
  infer_instance

def OddPrivateShape (k : Fin 4) (e : Tile.Construction.Seed.Columns.Entry) : Prop :=
  (∃ p : Fin 6, NodeFaces p (moved k e.tile)) ∨
    SameFaces (moved k e.tile) (Tile.Construction.Family.SeedFrozenRoots.oddRoot 0) ∨
    SameFaces (moved k e.tile) (Tile.Construction.Family.SeedFrozenRoots.oddRoot 1)

instance (k : Fin 4) (e : Tile.Construction.Seed.Columns.Entry) :
    Decidable (OddPrivateShape k e) := by
  unfold OddPrivateShape
  infer_instance

abbrev PRow := (Int × Int × Int) × (Fin 6 → Option String)

def faceRow (t : PhysicalTile 3 String) : Fin 6 → Option String :=
  fun j => t (Tile.Construction.Family.Seed.direction j)

def atRow (q : Position 3) (t : PhysicalTile 3 String) : PRow :=
  ((q 0, q 1, q 2 + 7), faceRow t)

def stationBaseRows (b : Bool) : List PRow :=
  (Tile.Construction.Passes.Tdn.Station.outerBaseMoves ⟨11, by decide⟩ false b).map
    (fun m => atRow m.1 m.2)

def stationNorthBridgeRows (b : Bool) : List PRow :=
  let j : Tile.Construction.Passes.Tdn.Core.Pass := ⟨11, by decide⟩
  let p : Tile.Construction.Passes.Tdn.Core.Parity := false
  (List.finRange 7).map fun k : Fin 7 =>
    (((Tile.Construction.Passes.Tdm.North.storeX p), 13, 9 - (k.val : Int)),
      faceRow (Tile.Construction.Passes.Tdn.Station.bridgeTile j p b .north k))

def stationReturnBridgeRows (b : Bool) : List PRow :=
  let j : Tile.Construction.Passes.Tdn.Core.Pass := ⟨11, by decide⟩
  let p : Tile.Construction.Passes.Tdn.Core.Parity := false
  (List.finRange 7).map fun k : Fin 7 =>
    (((Tile.Construction.Passes.Tdn.Station.returnX p), 12, 3 + (k.val : Int)),
      faceRow (Tile.Construction.Passes.Tdn.Station.bridgeTile j p b .returning k))

def stationBridgeRows (b : Bool) : List PRow :=
  stationNorthBridgeRows b ++ stationReturnBridgeRows b

def stationShearedRows (b : Bool) : List PRow :=
  let j : Tile.Construction.Passes.Tdn.Core.Pass := ⟨11, by decide⟩
  let p : Tile.Construction.Passes.Tdn.Core.Parity := false
  (Tile.Construction.Passes.Tdn.Station.outerBaseMoves j p b).flatMap fun m =>
    (if m.1 = Tile.Construction.Passes.Tdn.Station.outerShift
        (Tile.Construction.Passes.Tdn.Station.northAfter p) then
      stationNorthBridgeRows b
    else if m.1 = Tile.Construction.Passes.Tdn.Station.outerShift
            (Tile.Construction.Passes.Tdn.Station.returnAfter p) then
      stationReturnBridgeRows b
    else []) ++ [atRow m.1 m.2]

def guideRows : List PRow :=
  ((List.finRange 63).map fun i : Fin 63 =>
    let q := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
    ((q.1, q.2.1, q.2.2 + 7),
      faceRow (Tile.ATAM.GlueLift.liftTile
        (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel (⟨11, by decide⟩, false))
        (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i))))

def forkRows : List PRow :=
  [((31, 1, 7), faceRow
    (Tile.Construction.Passes.Tdn.GuideFork.forkTile ⟨11, by decide⟩ false))]

def classASourceRows (b : Bool) : List PRow :=
  stationShearedRows b ++ guideRows ++ forkRows

def classASource (b : Bool) : Finset PRow :=
  (classASourceRows b).toFinset

def classAGeneratedRows (b f l : Bool) : List PRow :=
  ((Tile.Construction.Seed.MacroSeedBranch.branchTemplates b f l).filter (fun e =>
    !e.route && !(decide (PrivateFace e.tile)))).map (fun e =>
      ((e.x, e.y, e.z), faceRow (mapTile labelName e.tile)))

def classAGenerated (b f l : Bool) : Finset PRow :=
  (classAGeneratedRows b f l).toFinset

abbrev RoutePt := Tile.Construction.Passes.Delay.StructuralRouteGeometry.Pt

abbrev RouteRole := Tile.Construction.Passes.Tdn.Route.ShearedRole

def routeRow (q : RoutePt) (r : RouteRole) : PRow :=
  let z := if 13 ≤ q.2.1 then q.2.2 else q.2.2 + 7
  ((q.1, q.2.1, z),
    faceRow (Tile.Construction.Passes.Tdn.Route.shearedRoleTile ⟨11, by decide⟩ false r))

def routePathRows (pts : List RoutePt)
    (mk : Fin pts.length → RouteRole) : List PRow :=
  (List.finRange pts.length).map fun i => routeRow pts[i] (mk i)

def routeBridgeRows (c : Tile.Construction.Passes.Tdn.Route.Crossing)
    (before after : RoutePt) : List PRow :=
  let z0 := if 13 ≤ before.2.1 then before.2.2 else before.2.2 + 7
  let z1 := if 13 ≤ after.2.1 then after.2.2 else after.2.2 + 7
  (List.finRange 7).map fun k : Fin 7 =>
    ((after.1, after.2.1,
      z0 + (if z0 < z1 then (k.val : Int) else -(k.val : Int))),
      faceRow (Tile.Construction.Passes.Tdn.Route.shearedRoleTile ⟨11, by decide⟩ false
        (.bridge c k)))

def routeHeadBridgeRows : List PRow :=
  let pts := Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0
  routeBridgeRows .headUp (pts.get ⟨11, by decide⟩) (pts.get ⟨12, by decide⟩)

def routeLowerShearedRows : Bool → List PRow
  | true =>
      let pts := Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints 31 0 true
      (List.finRange pts.length).flatMap fun i =>
        (if i.val = 11 then
            routeBridgeRows .lowerFirstUp (pts.get ⟨10, by decide⟩) (pts.get ⟨11, by decide⟩)
          else if i.val = 36 then
            routeBridgeRows .lowerFirstDown (pts.get ⟨35, by decide⟩) (pts.get ⟨36, by decide⟩)
          else []) ++ [routeRow (pts.get i) (.base (.lowerFirst i))]
  | false =>
      let pts := Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints 31 0 false
      (List.finRange pts.length).flatMap fun i =>
        (if i.val = 11 then
            routeBridgeRows .lowerMiddleUp (pts.get ⟨10, by decide⟩) (pts.get ⟨11, by decide⟩)
          else if i.val = 36 then
            routeBridgeRows .lowerMiddleDown (pts.get ⟨35, by decide⟩) (pts.get ⟨36, by decide⟩)
          else []) ++ [routeRow (pts.get i) (.base (.lowerMiddle i))]

def routeHeadShearedRows : List PRow :=
  let pts := Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0
  (List.finRange pts.length).flatMap fun i =>
    (if i.val = 12 then routeHeadBridgeRows else []) ++
      [routeRow (pts.get i) (.base (.head i))]

/-- Formulaic positioned route rows from the source tail, lower reset, west
chain, middle fork, head, and the three applicable shear crossings. -/
def classBSourceRows (first last : Bool) : List PRow :=
  let tail : List PRow :=
    if last then
      routePathRows
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints 31 0 false)
        (fun i => .base (.tail i)) ++
      [routeRow (31, 8, 5) (.base .tailFork)]
    else []
  let west : List PRow :=
    (List.finRange 30).map fun i : Fin 30 =>
      routeRow (29 - (i.val : Int), 8, 5) (.base (.west i))
  let head : List PRow := if first then routeHeadShearedRows else []
  (tail ++ routeLowerShearedRows last ++ west ++
    [routeRow (-1, 8, 5) (.base .middleFork)] ++ head).reverse

def classBSource (first last : Bool) : Finset PRow :=
  (classBSourceRows first last).toFinset

def classBGeneratedRows (b first last : Bool) : List PRow :=
  ((Tile.Construction.Seed.MacroSeedBranch.branchTemplates b first last).filter
      (fun e => e.route)).map
    (fun e => ((e.x, e.y, e.z), faceRow (mapTile labelName e.tile)))

def classBGenerated (b first last : Bool) : Finset PRow :=
  (classBGeneratedRows b first last).toFinset

def RouteWitness (r : PRow) : Prop :=
  ∃ role : RouteRole,
    faceRow (Tile.Construction.Passes.Tdn.Route.shearedRoleTile ⟨11, by decide⟩ false role) = r.2

end Tile.Construction.Seed.KeyClassification


