-- Prove2me | Definitions.hex_cb.hex_33.Def_Tile_Construction_Passes_Tdn_RouteJ
-- name    : Tile_Construction_Passes_Tdn_RouteJ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:02:47.971098+00:00
-- url     : https://prove2.me/theorems/cb33d9a9-a4fe-4466-ac06-08cf0e08a704
-- title:
--   Tile.Construction.Passes.Tdn.RouteJ
-- statement:
--   The TDN keyed return route, the whole TDN pass, and the native receipt (every side).
--
--   Definition layer of module `Tile.Construction.Passes.Tdn.RouteJ` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/RouteJ.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c8.hex_a6.Def_Tile_Construction_Passes_Tdn_StructJ
import Definitions.hex_8c.hex_1a.Def_Tile_Construction_Passes_Delay_RouteForcing_grp
import Definitions.hex_53.hex_4c.Def_Tile_Construction_Native_KeyParams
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

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

/-- The TDN source spelling of a route label of pass `j`, parity `p`. -/
def spellT (j : Pass) (p : Bool) : LR → String
  | .resetStart => Tile.Construction.Passes.Tdn.Core.resetStart j p
  | .tailEdge i => Tile.Construction.Passes.Tdn.Route.tailEdge j p i
  | .tailFork => Tile.Construction.Passes.Tdn.Route.tailFork j p
  | .lowerStart f => Tile.Construction.Passes.Tdn.Route.lowerStart j p f
  | .lowerEdge f i => Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i
  | .westIn => Tile.Construction.Passes.Tdn.Route.westIn j p
  | .westEdge i => Tile.Construction.Passes.Tdn.Route.westEdge j p i
  | .westArrive => Tile.Construction.Passes.Tdn.Route.westArrive j p
  | .upperStart => Tile.Construction.Passes.Tdn.Route.upperStart j p
  | .headEdge i => Tile.Construction.Passes.Tdn.Route.headEdge j p i
  | .launch => Tile.Construction.Passes.Tdn.Core.nextLaunch j p
  | .shear l k => Tile.Construction.Passes.Tdn.Core.shearSpelling (spellT j p l) k
  | .missing => "<missing-crossing>"

section Shear

def shiftedT (m : MoveR) : MoveR :=
  (pos (m.1 0) (m.1 1) (m.1 2 + if 13 ≤ m.1 1 then -7 else 0), m.2)

def crossesUpT (a b : MoveR) : Bool := decide (a.1 1 < 13 ∧ 13 ≤ b.1 1)

def crossesDownT (a b : MoveR) : Bool := decide (13 ≤ a.1 1 ∧ b.1 1 < 13)

def crossedGlueT (a : MoveR) (up : Bool) : LR := (a.2 (if up then yp else ym)).getD .missing

/-- One of the seven `-7` bridge tiles (`Tile.Construction.Passes.Tdn.Route.bridgeTile`). -/
def bridgeTileT (crossed : LR) (up : Bool) (k : Fin 7) : PhysicalTile 3 LR :=
  let incoming := if up then (if k.val = 0 then ym else zp)
                  else (if k.val = 0 then yp else zm)
  let outgoing := if up then zm else zp
  fun d =>
    if d = incoming then some (.shear crossed k.val)
    else if d = outgoing then some (.shear crossed (k.val + 1))
    else none

/-- The bridge cells: at the shifted endpoint's `(x, y)`, from the previous
(placed) cell's `z` downward (upward crossing) or upward (downward crossing). -/
def bridgeMovesT (a b : MoveR) (crossed : LR) (up : Bool) : List MoveR :=
  (List.finRange 7).map fun k =>
    (pos (b.1 0) (b.1 1) (a.1 2 + if up then -(k.val : Int) else (k.val : Int)),
      bridgeTileT crossed up k)

def beforeBridgeT (a : MoveR) (crossed : LR) (up : Bool) : MoveR :=
  (a.1, setFaceR a.2 (if up then yp else ym) (some (.shear crossed 0)))

def afterBridgeT (b : MoveR) (crossed : LR) (up : Bool) : MoveR :=
  (b.1, setFaceR (setFaceR b.2 (if up then ym else yp) none) (if up then zp else zm)
    (some (.shear crossed 7)))

/-- The `-7` twin of `Tile.Construction.Passes.Lift.Lft1Shear.shearGo`. -/
def shearGoT (oldPrev shiftedPrev : MoveR) : List MoveR → List MoveR
  | [] => [shiftedPrev]
  | cur :: rest =>
      let next := shiftedT cur
      if crossesUpT oldPrev cur then
        let g := crossedGlueT oldPrev true
        beforeBridgeT shiftedPrev g true ::
          bridgeMovesT shiftedPrev next g true ++
          shearGoT cur (afterBridgeT next g true) rest
      else if crossesDownT oldPrev cur then
        let g := crossedGlueT oldPrev false
        beforeBridgeT shiftedPrev g false ::
          bridgeMovesT shiftedPrev next g false ++
          shearGoT cur (afterBridgeT next g false) rest
      else
        shiftedPrev :: shearGoT cur next rest

/-- The `-7` shear of a positioned serial block. -/
def shearMovesT : List MoveR → List MoveR
  | [] => []
  | first :: rest => shearGoT first (shiftedT first) rest

end Shear

def TR : List MoveR := shearMovesT (tailPieceR 31 ++ [(pos 31 8 5, tailForkTileR)])

def LoR (first : Bool) : List MoveR := shearMovesT (lowerPieceR first 31)

def WR : List MoveR := westPieceR 31 ++ [(pos (-1) 8 5, middleForkTileR)]

def HR : List MoveR := shearMovesT headPieceR

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

/-- An annotated route entry: cell, local tile, receiving face. -/
structure EntR where
  c : Pt
  t : PhysicalTile 3 LR
  ind : Direction 3

/-- Annotate a local move list behind the cell `pr`. -/
def annotateR : Pt → List MoveR → List EntR
  | _, [] => []
  | pr, m :: rest => ⟨P3 m.1, m.2, dirTo (P3 m.1) pr⟩ :: annotateR (P3 m.1) rest

def eT : List EntR := annotateR (31, 1, 0) TR

def eLo (first : Bool) : List EntR := annotateR (31, 8, 5) (LoR first)

def eW : List EntR := annotateR (30, 8, 5) WR

def eH : List EntR := annotateR (-1, 8, 5) HR

/-- The stand-in for LIFT_2's first LU: its `zm` face is the launch. -/
def luTileR : PhysicalTile 3 LR := fun e => if e = zm then some .launch else none

def luE : EntR := ⟨(-1, 18, -6), luTileR, zm⟩

/-- Every entry of the route reference stock. -/
def allE : List EntR := eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]

/-- The label an entry receives. -/
def inLabR (en : EntR) : LR := (en.t en.ind).getD .missing

def headE (L : List EntR) : EntR := L.headD luE

/-- Every face: blank, receiving, or producing the label of one of the
successors `nx` against that successor's receiving face. -/
def faceOKR (en : EntR) (nx : List EntR) (e : Direction 3) : Bool :=
  match en.t e with
  | none => true
  | some l => e == en.ind || nx.any fun n => e == n.ind.opposite && l == inLabR n

/-- The face grammar of a block whose last entry has the successors `last`. -/
def facesCk (last : List EntR) : List EntR → Bool
  | [] => true
  | [en] => (en.t en.ind).isSome && dirs.all (faceOKR en last)
  | en :: en' :: rest =>
      (en.t en.ind).isSome && dirs.all (faceOKR en [en']) && facesCk last (en' :: rest)

/-- **The face grammar of all route blocks**: the tail fork produces the
first lower path and the head; a lower path the west chain; a middle fork the
next lower path and the head; the head LIFT_2's LU. -/
def facesOK : Bool :=
  facesCk [headE (eLo true), headE eH] eT && facesCk [headE eW] (eLo true) &&
    facesCk [headE eW] (eLo false) && facesCk [headE (eLo false), headE eH] eW &&
    facesCk [luE] eH && facesCk [] [luE] &&
    decide ((allE.map inLabR).Nodup)

/-- One route step (as `Tile.Construction.Passes.Lift.Lift1J.stepOK`, for route entries). -/
def stepR (Bl : List Pt) (pred : Pt) (en : EntR) (out : Direction 3) (nextC : Pt)
    (lab : LR) : Bool :=
  mv en.c out == nextC && en.t out == some lab && out != en.ind &&
    dirs.all fun e => e == out || (e == en.ind && mv en.c e == pred) ||
      (e != en.ind && (en.t e).isNone) || Bl.contains (mv en.c e)

/-- The route check of a block against blockers `Bl`, ending with the step
into the entry `nx`. -/
def blockCk (Bl : List Pt) (nx : EntR) : Pt → List EntR → Bool
  | _, [] => true
  | pred, [en] => stepR Bl pred en nx.ind.opposite nx.c (inLabR nx)
  | pred, en :: en' :: rest =>
      stepR Bl pred en en'.ind.opposite en'.c (inLabR en') && blockCk Bl nx en.c (en' :: rest)

/-- Shift an entry along `x`. -/
def shE (d : ℤ) (en : EntR) : EntR := ⟨(en.c.1 + d, en.c.2.1, en.c.2.2), en.t, en.ind⟩

/-- **The route checks of the blocks**: the tail fork's upper face is blocked
by the last station's guide cell `(31,8,6)`; a continuing middle fork's upper
face by the guide cell `(-1,8,6)` of the station before, the last middle
fork's lower face by the head guard `(-1,8,4)`. -/
def routeOK : Bool :=
  blockCk [(31, 8, 6)] (headE (eLo true)) (31, 1, 0) eT &&
  blockCk [] (headE eW) (31, 8, 5) (eLo true) &&
  blockCk [] (headE eW) (31, 8, 5) (eLo false) &&
  blockCk [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (30, 8, 5) eW &&
  blockCk [(-1, 8, 4)] (headE eH) (30, 8, 5) eW &&
  blockCk [] luE (-1, 8, 5) eH

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

/-- Global route labels: the context `(j, p)` and a local label. -/
abbrev GR := Pass × Bool × LR

/-- Tag a local route label with its context. -/
def tagR (j : Pass) (p : Bool) (l : LR) : GR := (j, p, l)

def searchR (l : LR) : Option EntR := allE.find? fun en => inLabR en == l

/-- The receiver of a route label: the (tagged) entry receiving it. -/
def recvR : GR → Option (PhysicalTile 3 GR)
  | (j, p, l) => (searchR l).map fun en => relabel (tagR j p) en.t

/-- The receiving face of a route label. -/
def dirR : GR → Direction 3
  | (_, _, l) => ((searchR l).map EntR.ind).getD xp

/-- **The route reference stock**: every entry of every block in every
context `(j, p)`, and the next pass's LU stand-in. -/
def stockR : Finset (PhysicalTile 3 GR) :=
  (Finset.univ : Finset (Pass × Bool)).biUnion fun pk =>
    (allE.map fun en => relabel (tagR pk.1 pk.2) en.t).toFinset

theorem luE_mem : luE ∈ allE := by simp [allE]

theorem mem_stockR (j : Pass) (p : Bool) (en : EntR) (h : en ∈ allE) :
    relabel (tagR j p) en.t ∈ stockR :=
  Finset.mem_biUnion.mpr ⟨(j, p), Finset.mem_univ _,
    List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩

/-- Unit-strength glue on the route labels. -/
def refPhR : GluePhysics GR := ⟨fun _ => 1⟩

/-- **The route reference system** (one-tile seed; only its receivers are used). -/
def routeSys : System 3 GR :=
  Tile.Construction.Travel.TdnJ.oneTileSystem refPhR stockR
    (relabel (tagR 0 false) luE.t) (mem_stockR _ _ _ luE_mem)

/-- The face grammar of a route entry, as a proposition. -/
def FaceR (en : EntR) (e : Direction 3) : Prop :=
  en.t e = none ∨ e = en.ind ∨ ∃ n ∈ allE, e = n.ind.opposite ∧ en.t e = some (inLabR n)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

/-- A move of a route entry at shift `s`, its tile renamed by `M`. -/
def mvS (M : PhysicalTile 3 LR → PhysicalTile 3 L') (s : Pt) (en : EntR) : PhysicalMove 3 L' :=
  (P (en.c + s), M en.t)

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

/-- The shift of station/segment `i` along `x`. -/
def sh32 (i : ℤ) : Pt := (32 * i, 0, 0)

/-- Segments `m - 1, …, 0` of a route over `n` stations (segment `n - 1` is the
first), for blocks `lo` (lower paths) and `w` (west chain and middle fork). -/
def segG (lo : Bool → List EntR) (w : List EntR) (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n m : ℕ) : List (PhysicalMove 3 L') :=
  (List.range m).reverse.flatMap fun i =>
    (lo (decide (i + 1 = n)) ++ w).map (mvS M (sh32 (i : ℤ)))

/-- The guide cell `(31,8,6)` of station `i`. -/
def guideC (i : ℕ) : Pt := (32 * (i : ℤ) + 31, 8, 6)

/-- The blockers of the route: the guide cells of the stations, and the head guard. -/
def blockersR (n : ℕ) : List Pt := (List.range n).map guideC ++ [(-1, 8, 4)]

def BR (n : ℕ) : Finset (Position 3) := ((blockersR n).map P).toFinset

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

/-- The head path and LIFT_2's LU, for the actual blocks. -/
def headM (M : PhysicalTile 3 LR → PhysicalTile 3 L') : List (PhysicalMove 3 L') :=
  (eH ++ [luE]).map (mvS M (sh32 0))

/-- **The keyed route over `n` stations, ending with LIFT_2's LU** (source
frame: station `i` at `x = 32 i`). -/
def routeM (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) : List (PhysicalMove 3 L') :=
  eT.map (mvS M (sh32 ((n : ℤ) - 1))) ++ (segG eLo eW M n n ++ headM M)

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

/-- Cells of the tail block, of segment blocks, of the head and LU. -/
def cT : List Pt := eT.map EntR.c

def cS (f : Bool) : List Pt := (eLo f ++ eW).map EntR.c

def cH : List Pt := (eH ++ [luE]).map EntR.c

/-- All cells of the route over `n` stations (source frame). -/
def cellsR (n : ℕ) : List Pt :=
  cT.map (· + sh32 ((n : ℤ) - 1)) ++
    ((List.range n).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ))) ++
      cH.map (· + sh32 0))

/-- Bounded facts about the five fixed blocks. -/
structure Geo : Prop where
  nT : cT.Nodup
  nS : ∀ f, (cS f).Nodup
  nH : cH.Nodup
  T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6)
  S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6)
  H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧ c ≠ (-1, 8, 4)

attribute [local irreducible] cT cS cH

/-- The predecessor of the route: the last station's fork cell. -/
def predR (n : ℕ) : Pt := (31, 1, 0) + sh32 ((n : ℤ) - 1)

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

/-- The occupied cells the route reads: the guide cells, the head guard, and
the last station's fork. -/
def occR (n : ℕ) : Finset (Position 3) := BR n ∪ {P (predR n)}

/-- **The receiver law of the keyed route in a joint system `U`**: temperature
one, and every non-receiving face of every renamed route tile (every context
`(j, p)`) has, in `U`, exactly the renamed reference receivers. -/
structure RouteLaw (F : PhysicalTile 3 GR → PhysicalTile 3 L') (U : System 3 L') : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law on the non-receiving faces of the route tiles. -/
  recv : ∀ (j : Pass) (p : Bool), ∀ en ∈ allE, ∀ e, e ≠ en.ind →
    incomingTiles U (F (relabel (tagR j p) en.t)) e =
      (incomingTiles routeSys (relabel (tagR j p) en.t) e).image F

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

/-- The crossed edge label of a crossing (`Tile.Construction.Passes.Tdn.Route.crossed`). -/
def crossedL : Crossing → LR
  | .lowerFirstUp => .lowerEdge true 10
  | .lowerFirstDown => .lowerEdge true 35
  | .lowerMiddleUp => .lowerEdge false 10
  | .lowerMiddleDown => .lowerEdge false 35
  | .headUp => .headEdge 11

def tailTileL (i : Fin (tailPoints 31 0 false).length) : PhysicalTile 3 LR :=
  serialTileR (tailPoints 31 0 false) (31, 1, 0) .resetStart .tailEdge (some (xm, .tailFork)) i

def lowerTileL (first : Bool) (i : Fin (lowerPoints 31 0 first).length) : PhysicalTile 3 LR :=
  serialTileR (lowerPoints 31 0 first) (31, 8, 5) (.lowerStart first) (.lowerEdge first)
    (some (xm, .westIn)) i

def headTileL (i : Fin (headPoints (-1) 0).length) : PhysicalTile 3 LR :=
  serialTileR (headPoints (-1) 0) (-1, 8, 5) .upperStart .headEdge (some (zp, .launch)) i

/-- Mirror of `Tile.Construction.Passes.Tdn.Route.roleTile`. -/
def roleTileU : Role → PhysicalTile 3 LR
  | .tail i => tailTileL i
  | .tailFork => tailForkTileR
  | .lowerFirst i => lowerTileL true i
  | .lowerMiddle i => lowerTileL false i
  | .west i => westTileR i
  | .middleFork => middleForkTileR
  | .head i => headTileL i

def clearAndSetL (t : PhysicalTile 3 LR) (old bridge : Direction 3) (g : LR) : PhysicalTile 3 LR :=
  setFaceR (setFaceR t old none) bridge (some g)

/-- Mirror of `Tile.Construction.Passes.Tdn.Route.baseTile` (the five pairs of cut endpoints
edited). -/
def baseTileL : Role → PhysicalTile 3 LR
  | .lowerFirst i =>
      if i.val = 10 then setFaceR (lowerTileL true i) yp (some (.shear (crossedL .lowerFirstUp) 0))
      else if i.val = 11 then
        clearAndSetL (lowerTileL true i) ym zp (.shear (crossedL .lowerFirstUp) 7)
      else if i.val = 35 then
        setFaceR (lowerTileL true i) ym (some (.shear (crossedL .lowerFirstDown) 0))
      else if i.val = 36 then
        clearAndSetL (lowerTileL true i) yp zm (.shear (crossedL .lowerFirstDown) 7)
      else lowerTileL true i
  | .lowerMiddle i =>
      if i.val = 10 then
        setFaceR (lowerTileL false i) yp (some (.shear (crossedL .lowerMiddleUp) 0))
      else if i.val = 11 then
        clearAndSetL (lowerTileL false i) ym zp (.shear (crossedL .lowerMiddleUp) 7)
      else if i.val = 35 then
        setFaceR (lowerTileL false i) ym (some (.shear (crossedL .lowerMiddleDown) 0))
      else if i.val = 36 then
        clearAndSetL (lowerTileL false i) yp zm (.shear (crossedL .lowerMiddleDown) 7)
      else lowerTileL false i
  | .head i =>
      if i.val = 11 then setFaceR (headTileL i) yp (some (.shear (crossedL .headUp) 0))
      else if i.val = 12 then clearAndSetL (headTileL i) ym zp (.shear (crossedL .headUp) 7)
      else headTileL i
  | r => roleTileU r

def tile2R (d₁ : Direction 3) (g₁ : LR) (d₂ : Direction 3) (g₂ : LR) : PhysicalTile 3 LR :=
  fun d => if d = d₁ then some g₁ else if d = d₂ then some g₂ else none

/-- Mirror of `Tile.Construction.Passes.Tdn.Route.bridgeTile`. -/
def bridgeRoleL (c : Crossing) (k : Fin 7) : PhysicalTile 3 LR :=
  match c with
  | .lowerFirstUp | .lowerMiddleUp | .headUp =>
      if k.val = 0 then tile2R ym (.shear (crossedL c) 0) zm (.shear (crossedL c) 1)
      else tile2R zp (.shear (crossedL c) k.val) zm (.shear (crossedL c) (k.val + 1))
  | .lowerFirstDown | .lowerMiddleDown =>
      if k.val = 0 then tile2R yp (.shear (crossedL c) 0) zp (.shear (crossedL c) 1)
      else tile2R zm (.shear (crossedL c) k.val) zp (.shear (crossedL c) (k.val + 1))

/-- **Mirror of `Tile.Construction.Passes.Tdn.Route.shearedRoleTile`** with local labels. -/
def roleTileL : ShearedRole → PhysicalTile 3 LR
  | .base r => baseTileL r
  | .bridge c k => bridgeRoleL c k

def tileEqR (t t' : PhysicalTile 3 LR) : Bool := dirs.all fun e => t e == t' e

def tilesEqR : List (PhysicalTile 3 LR) → List (PhysicalTile 3 LR) → Bool
  | [], [] => true
  | a :: A, b :: B => tileEqR a b && tilesEqR A B
  | _, _ => false

/-- The role blocks. -/
def rT : List ShearedRole := (tailRoles ++ ([.tailFork] : List Role)).flatMap expandRole

def rLo (first : Bool) : List ShearedRole :=
  (if first then lowerFirstRoles else lowerMiddleRoles).flatMap expandRole

def rW : List ShearedRole := (westRoles ++ ([.middleFork] : List Role)).flatMap expandRole

def rH : List ShearedRole := headRoles.flatMap expandRole

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

def markerB : Bool :=
  eH.any fun en => en.c == (-1, 25, -3) && tileEqR en.t (roleTileL (.base (.head markerIdx)))

def gateB : Bool :=
  match eH.getLast? with
  | some en => en.c == (-1, 18, -7) && tileEqR en.t (roleTileL (.base (.head gateIdx)))
  | none => false

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

/-- The route without its exit (the next pass's LU stand-in). -/
def routeBody (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) : List (PhysicalMove 3 L') :=
  eT.map (mvS M (sh32 ((n : ℤ) - 1))) ++ (segG eLo eW M n n ++ eH.map (mvS M (sh32 0)))

end RouteRoles

section Frame

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

/-- Every cell of the route blocks, in the frame of a station, and the segment
blocks one pitch to either side. -/
def cRoute : List Pt :=
  (eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]).map EntR.c ++
  (eLo true ++ eLo false ++ eW).map (fun en => (en.c.1 - 32, en.c.2)) ++
  (eLo true ++ eLo false ++ eW).map (fun en => (en.c.1 + 32, en.c.2))

/-- Station cells avoid the route-block cells, and each station has its guide
cell `(31,8,6)`. -/
def offN (p b : Bool) : Bool :=
  ((entsN p b).all fun en => !(cRoute.contains en.c)) && (entsN p b).any fun en => en.c ==
      (31, 8, 6)

end Frame

end Tile.Construction.Passes.Tdn.RouteJ


