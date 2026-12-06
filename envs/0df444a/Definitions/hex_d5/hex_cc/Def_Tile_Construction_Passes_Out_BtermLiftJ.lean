-- Prove2me | Definitions.hex_d5.hex_cc.Def_Tile_Construction_Passes_Out_BtermLiftJ
-- name    : Tile_Construction_Passes_Out_BtermLiftJ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:53:42.437833+00:00
-- url     : https://prove2.me/theorems/d5cc7ee4-8feb-4662-85cb-8572ec6b94f4
-- title:
--   Tile.Construction.Passes.Out.BtermLiftJ
-- statement:
--   OUT's `bterm` return in a joint system, and its handoff to LIFT_1.
--
--   Definition layer of module `Tile.Construction.Passes.Out.BtermLiftJ` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/BtermLiftJ.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b0.hex_15.Def_Tile_Construction_Travel_Word_grp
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

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- The receiving stand-in for LIFT_1's first LU: its `zm` face is the
`launch` port, nothing else. -/
def luTile : PhysicalTile 3 Port := fun d => if d = zm then some .launch else none

/-- A tile of the reference stock: a source role of the keyed return, or the
LU stand-in. -/
inductive RT
  | role (r : Role)
  | lu
  | stand
  deriving DecidableEq, Fintype

/-- The stand-in for the last OUT station's `bterm` head (the first tail cell,
exported with the BF station extras, not with this family): its `zp` face
carries the tail's edge `0`. -/
def standTile : PhysicalTile 3 Port := fun d => if d = zp then some (.tailEdge 0) else none

/-- The tile of a reference-stock entry. -/
def tileOf : RT → PhysicalTile 3 Port
  | .role r => sourceFaces r
  | .lu => luTile
  | .stand => standTile

/-- The unique receiver of a port: the role whose incoming face carries it. -/
def recvR : Port → RT
  | .tailEdge i => .role (.tailRest i)
  | .tailFork => .role .tailFork
  | .resetLower ph => .role (.lower ph 0)
  | .lowerEdge ph i => .role (.lower ph i.succ)
  | .resetWestIn => .role (.west 0)
  | .westEdge i => .role (.west i.succ)
  | .resetArrive => .role .middleFork
  | .resetUpper => .role (.head 0)
  | .headEdge i => .role (.head i.succ)
  | .launch => .lu

/-- The face on which the receiver of a port carries it. -/
def inDir : Port → Direction 3
  | .tailEdge i => (tailStep i).opposite
  | .tailFork => xp
  | .resetLower _ => zp
  | .lowerEdge ph i => (lowerStep ph i).opposite
  | .resetWestIn => xp
  | .westEdge _ => xp
  | .resetArrive => xp
  | .resetUpper => zm
  | .headEdge i => (headStep i).opposite
  | .launch => zm

/-- The receiver of a port carries it on its receiving face. -/
theorem recv_face (p : Port) : tileOf (recvR p) (inDir p) = some p := by
  cases p with
  | tailEdge i => simp [recvR, inDir, tileOf, sourceFaces, serial]
  | tailFork => rfl
  | resetLower ph => simp [recvR, inDir, tileOf, sourceFaces, serial, incoming]
  | lowerEdge ph i =>
    simp only [recvR, inDir, tileOf, sourceFaces, serial, incoming]
    simp
  | resetWestIn => simp [recvR, inDir, tileOf, sourceFaces, serial, incoming]
  | westEdge i =>
    simp only [recvR, inDir, tileOf, sourceFaces, serial, incoming]
    simp [Direction.opposite, AxisSign.opposite]
  | resetArrive => rfl
  | resetUpper => simp [recvR, inDir, tileOf, sourceFaces, serial, incoming]
  | headEdge i =>
    simp only [recvR, inDir, tileOf, sourceFaces, serial, incoming]
    simp
  | launch => rfl

/-- Unit-strength glue on the source ports. -/
def refPh : GluePhysics Port := ⟨fun _ => 1⟩

/-- The reference stock: every source role of the keyed return (both lower
phases), the LU stand-in and the `bterm`-head stand-in. -/
def refStock : Finset (PhysicalTile 3 Port) := (Finset.univ : Finset RT).image tileOf

theorem tileOf_mem (t : RT) : tileOf t ∈ refStock :=
  Finset.mem_image_of_mem _ (Finset.mem_univ t)

/-- **The reference system of the keyed return** (one-tile seed; only its
receivers are used). -/
def refSys : System 3 Port :=
  Tile.Construction.Travel.TdnJ.oneTileSystem refPh refStock luTile (tileOf_mem .lu)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

/-- **A good step** `a → b` behind the predecessor cell `pred`, against the
blockers `B`: `a`'s face toward `b` admits exactly `b`, and every other face of
`a` either looks at `pred`, looks at a blocker, or admits nothing. -/
def GoodStep (B : Finset (Position 3)) (pred : Position 3)
    (a b : PhysicalMove 3 L) : Prop :=
  ∃ out, nbr a.1 out = b.1 ∧ incomingTiles S a.2 out = {b.2} ∧
    ∀ e, e ≠ out → nbr a.1 e = pred ∨ nbr a.1 e ∈ B ∨ incomingTiles S a.2 e = ∅

/-- **A good route**: every step good behind the cell placed just before. -/
def GoodRoute (B : Finset (Position 3)) : Position 3 → List (PhysicalMove 3 L) → Prop
  | _, [] => True
  | _, [_] => True
  | pred, a :: b :: rest => GoodStep S B pred a b ∧ GoodRoute B a.1 (b :: rest)

variable {S}

end Good

/-- An entry `(cell, tile)` placed at shift `s`. -/
def toMove (s : Pt) (x : Pt × RT) : PhysicalMove 3 Port := (P (x.1 + s), tileOf x.2)

/-- The checked step grammar: some face of `a` carries a port producing
toward `b`'s cell, whose receiver is `b`'s tile; every other non-blank face of
`a` looks at `pred` or at a blocker in `Bl`. -/
def stepB (Bl : List Pt) (pred : Pt) (a b : Pt × RT) : Bool :=
  dirs.any fun d =>
    match tileOf a.2 d with
    | some p => decide (d = (inDir p).opposite) && decide (recvR p = b.2) &&
        decide (mv a.1 d = b.1) &&
        dirs.all fun e => decide (e = d) || (tileOf a.2 e).isNone ||
          decide (mv a.1 e = pred) || decide (mv a.1 e ∈ Bl)
    | none => false

/-- The checked route grammar. -/
def routeB (Bl : List Pt) : Pt → List (Pt × RT) → Bool
  | _, [] => true
  | _, [_] => true
  | pred, a :: b :: rest => stepB Bl pred a b && routeB Bl a.1 (b :: rest)

/-- The global blocker set of a list of local blockers at shift `s`. -/
def blk (s : Pt) (Bl : List Pt) : Finset (Position 3) := (Bl.map fun c => P (c + s)).toFinset

/-- The cells of an axis walk. -/
def walk (c : Pt) : List (Direction 3) → List Pt
  | [] => [c]
  | d :: ds => c :: walk (mv c d) ds

/-- Tail: the twelve `tailRest` cells after the station's handoff head `(0,2,0)`,
then the first reset fork `(0,8,5)`. -/
def tailPiece : List (Pt × RT) :=
  ((walk (0, 2, 0) (List.ofFn tailStep)).drop 1).zip
      (List.ofFn fun i : Fin 12 => RT.role (.tailRest i)) ++
    [((0, 8, 5), .role .tailFork)]

/-- A lower reset path from `(0,8,4)` (below the fork at `(0,8,5)`). -/
def lowerPiece (ph : Phase) : List (Pt × RT) :=
  (walk (0, 8, 4) (List.ofFn (lowerStep ph))).zip
    (List.ofFn fun i : Fin 47 => RT.role (.lower ph i))

/-- The west chain `(-2..-31, 8, 5)`. -/
def westPiece : List (Pt × RT) :=
  (walk (-2, 8, 5) (List.replicate 29 xm)).zip
    (List.ofFn fun i : Fin 30 => RT.role (.west i))

/-- One segment: lower path, west chain, and the next fork at `(-32,8,5)`. -/
def segPiece (ph : Phase) : List (Pt × RT) :=
  lowerPiece ph ++ westPiece ++ [((-32, 8, 5), .role .middleFork)]

/-- The head path from `(0,8,6)` (above the last fork) to the gate `(0,18,0)`. -/
def headPiece : List (Pt × RT) :=
  (walk (0, 8, 6) (List.ofFn headStep)).zip
    (List.ofFn fun i : Fin 51 => RT.role (.head i))

/-- LIFT_1's first LU, receiving the launch: `(0,18,1)` in the head frame. -/
def luEntry : Pt × RT := ((0, 18, 1), .lu)

/-- The frame shift of piece `k`. -/
def sh (k : ℕ) : Pt := (32 * (k : ℤ) - 1, 0, 0)

/-- The middle segments `k, k - 1, …, 1`. -/
def segsM : ℕ → List (PhysicalMove 3 Port)
  | 0 => []
  | k + 1 => (segPiece .middle).map (toMove (sh (k + 1))) ++ segsM k

/-- The head path and the LU it launches. -/
def headM : List (PhysicalMove 3 Port) := (headPiece ++ [luEntry]).map (toMove (sh 0))

/-- **The keyed return over `m + 1` stations, ending with LIFT_1's LU**
(reference tiles, leg frame). -/
def routeM (m : ℕ) : List (PhysicalMove 3 Port) :=
  tailPiece.map (toMove (sh (m + 1))) ++
    ((segPiece .first).map (toMove (sh (m + 1))) ++ (segsM m ++ headM))

/-- The handoff head of the last OUT station (the `bterm` head, leg frame). -/
def headCell (m : ℕ) : Pt := (0, 2, 0) + sh (m + 1)

/-- The blockers of the return over `m + 1` stations. -/
def blockersL (m : ℕ) : List Pt :=
  headCell m :: ((0, 8, 4) + sh 0) :: (List.range (m + 1)).map fun j => (0, 8, 6) + sh (j + 1)

/-- The blocker set. -/
def blockers (m : ℕ) : Finset (Position 3) := ((blockersL m).map P).toFinset

/-- Local cells. -/
def tailC : List Pt := tailPiece.map Prod.fst

/-- Local cells. -/
def segC (ph : Phase) : List Pt := (segPiece ph).map Prod.fst

/-- Local cells (head and LU). -/
def headC : List Pt := (headPiece ++ [luEntry]).map Prod.fst

/-- The middle segments' cells. -/
def segsC : ℕ → List Pt
  | 0 => []
  | k + 1 => (segC .middle).map (· + sh (k + 1)) ++ segsC k

/-- All cells of the return (and the LU). -/
def cellsM (m : ℕ) : List Pt :=
  tailC.map (· + sh (m + 1)) ++
    ((segC .first).map (· + sh (m + 1)) ++ (segsC m ++ headC.map (· + sh 0)))

section Joint

variable {L' : Type} [DecidableEq L']

/-- The return without its final LU move. -/
def bodyM (m : ℕ) : List (PhysicalMove 3 Port) :=
  tailPiece.map (toMove (sh (m + 1))) ++
    ((segPiece .first).map (toMove (sh (m + 1))) ++
      (segsM m ++ headPiece.map (toMove (sh 0))))

/-- Role entries. -/
def isRole : RT → Bool
  | .role _ => true
  | _ => false

end Joint

/-- LIFT_1's parity after a `bterm` return of parity `parity`. -/
def liftParity (parity : Bool) : Tile.Construction.Passes.Lift.Lft1Spelling.Parity :=
  if parity then .even else .odd

end Tile.Construction.Passes.Out.BtermLiftJ


