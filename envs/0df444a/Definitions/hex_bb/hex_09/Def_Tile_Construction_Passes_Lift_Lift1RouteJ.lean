-- Prove2me | Definitions.hex_bb.hex_09.Def_Tile_Construction_Passes_Lift_Lift1RouteJ
-- name    : Tile_Construction_Passes_Lift_Lift1RouteJ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:10:23.819394+00:00
-- url     : https://prove2.me/theorems/bb094d59-5f35-4836-98e9-ff38705cc9c0
-- title:
--   Tile.Construction.Passes.Lift.Lift1RouteJ
-- statement:
--   The LIFT_1 keyed return route, and one whole LIFT_1 run, in a joint system.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.Lift1RouteJ` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lift1RouteJ.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d5.hex_cc.Def_Tile_Construction_Passes_Out_BtermLiftJ
import Definitions.hex_16.hex_bf.Def_Tile_Construction_Passes_Lift_Lift1RouteShear
import Definitions.hex_67.hex_aa.Def_Tile_Construction_Passes_Lift_Lift1J
import Aesop.Search.Queue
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
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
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
import Mathlib.Algebra.Star.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Mathlib.Data.List.Monad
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove tx lastOf)

section Translate

open Tile.Construction.Passes.Fan.StructuralGuide (toward axisSegment polyline)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints lowerCorners)

/-- Translate a point along `x`. -/
def sx (d : ℤ) (q : Pt) : Pt := (q.1 + d, q.2.1, q.2.2)

end Translate

section Blocks

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown)

/-- A move list whose first and last cells lie below the cut. -/
def Low (X : List SMove) : Prop :=
  (∀ b B, X = b :: B → b.1 1 < 13) ∧ (∀ a A, X = a :: A → (lastOf a A).1 1 < 13)

variable (p : Parity) (k : RouteKey)

/-- The tail block (frame of a one-station pass). -/
def TB : List SMove :=
  Tile.Construction.Passes.Lift.Lft1Route.tailPiece p k 31 ++
    [(pos 31 8 5, Tile.Construction.Passes.Lift.Lft1Route.tailForkTile p k)]

/-- The lower reset path of the segment of frame `x = 31`. -/
def LoB (first : Bool) : List SMove := Tile.Construction.Passes.Lift.Lft1Route.lowerPiece p k first
    31

/-- The west chain and the middle fork of the segment of frame `x = 31`. -/
def WB : List SMove :=
  Tile.Construction.Passes.Lift.Lft1Route.westPiece p k 31 ++
    [(pos (-1) 8 5, Tile.Construction.Passes.Lift.Lft1Route.middleForkTile p k)]

/-- The head path. -/
def HB : List SMove := Tile.Construction.Passes.Lift.Lft1Route.headPiece p k

end Blocks

section LocalRoute

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves)

/-- Translation along `x` of a local move. -/
def txR (d : ℤ) (m : MoveR) : MoveR := (pos (m.1 0 + d) (m.1 1) (m.1 2), m.2)

/-- **The sheared LIFT_1 keyed route with local labels**, over `n` stations. -/
def routeR (n : ℕ) : List MoveR :=
  TR.map (txR (32 * (n : ℤ) - 32)) ++
    (List.range n).reverse.flatMap (fun i => (LoR (decide (i + 1 = n)) ++ WR).map
        (txR (32 * (i : ℤ)))) ++
    HR

/-- The first cell of a local block lies below the cut. -/
def headLowR (X : List MoveR) : Bool := X.head?.all fun m => decide (m.1 1 < 13)

/-- The first and last cells of a local block lie below the cut. -/
def lowR (X : List MoveR) : Bool :=
  headLowR X && (X.getLast?.all fun m => decide (m.1 1 < 13))

end LocalRoute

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

/-- Every cell of the route blocks, in the frame of a station: the blocks
themselves and the segment blocks one pitch to either side. -/
def cRoute : List Pt :=
  (eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]).map EntR.c ++
  (eLo true ++ eLo false ++ eW).map (fun en => (en.c.1 - 32, en.c.2)) ++
  (eLo true ++ eLo false ++ eW).map (fun en => (en.c.1 + 32, en.c.2))

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

/-- All cells of the route over `n` stations (source frame). -/
def cellsR (n : ℕ) : List Pt :=
  cT.map (· + sh32 ((n : ℤ) - 1)) ++
    ((List.range n).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ))) ++
      cH.map (· + sh32 0))

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Source

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (P3)

/-- The source spelling of the global route labels. -/
def spellGR : GR → String
  | (p, k, l) => spellR p k l

end Source

section Run

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (ents Ent liftDriver t0Tile exitTile exitCell GLab tag)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Geometry.Segments (pieceBoxes Covers ClipApart InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

/-- The boxes of the route blocks and LIFT_2's LU. -/
def box0 : List (Pt × Pt) :=
  boxT ++ boxLo true ++ boxLo false ++ boxW ++ boxH ++ [(luE.c, luE.c)]

/-- The boxes of the segment blocks (lower paths and west chain). -/
def box1 : List (Pt × Pt) := boxLo true ++ boxLo false ++ boxW

variable {L' : Type} [DecidableEq L']

end Run

end Tile.Construction.Passes.Lift.Lift1RouteJ


