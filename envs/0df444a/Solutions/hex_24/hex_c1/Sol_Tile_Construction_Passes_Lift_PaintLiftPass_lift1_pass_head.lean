-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_head
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:34:31.934311+00:00
-- url     : https://prove2.me/submissions/e69d452f-6b8b-4b24-8ead-87fe1323ecb7

import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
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
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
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
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Range
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.Lft1Shear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Shear

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

/-- The stations of `b :: bs`: station `i` for `b`, then the run from the next state. -/
theorem stationRun_cons_fst (p : Parity) (s : State) (i : Nat) (b : Bool) (bs : List Bool) :
    (stationRun p s i (b :: bs)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) bs).1 := by
  simp only [stationRun]

end Tile.Construction.Passes.Lift.Lft1Shear



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

theorem readerTile_eq (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s b r =
      relabel (spellC p s b) (readerTileL b r) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerTile, readerTileL, relabel] <;>
    split_ifs <;> rfl

theorem readerPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellC p s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eq]

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

theorem relabel_tile2 (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Lift.Lft1Store.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Lift.Lft1Store.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  cases p <;>
  simp [Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Passes.Lift.Lft1Store.startTile, startTileL,
    Tile.Construction.Passes.Lift.Lft1Store.startSecondTile, startSecondTileL,
    Tile.Construction.Passes.Lift.Lft1Store.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northCornerTile, northCornerTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northRunTile, northRunTileL,
    Tile.Construction.Passes.Lift.Lft1Store.evenTerminal, evenTerminalL,
    Tile.Construction.Passes.Lift.Lft1Store.oddTerminal, oddTerminalL,
    relabel_tile2, spellC, spellW, baseL, Function.comp_def]

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem changedStoreTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile]
  split_ifs <;> rfl

theorem storeBridge_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.storeBridge p s b =
      relabelMove (spellC p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Station.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2]
  rfl

theorem nativeStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece, rawStorePiece_eq,
      nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs with h <;>
    simp [relabelMove, changedStoreTile_eq, storeBridge_eq] <;> assumption

theorem nativeReturnPath_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath, nativeReturnPathL,
      List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellC p s b) (changedReturnTileL p (written s b) i) =
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL,
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile,
      Tile.Construction.Passes.Lift.Lft1Return.returnTile]
    split_ifs <;> rfl
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Passes.Lift.Lft1Station.returnBridge, relabel_tile2]
    rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedLoTileL q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedLoTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Passes.Lift.Lft1Station.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eq (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Passes.Lift.Lft1Return.oddLoTail p s b
      else Tile.Construction.Passes.Lift.Lft1Return.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellC p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Return.oddLoTail, oddLoTailL,
      Tile.Construction.Passes.Lift.Lft1Return.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece, nativeReturnPieceL,
      List.map_append,
    nativeReturnPath_eq, loTail_eq, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eq]

/-- **Mirror of the unsheared station**: the source station
`Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b` is the local station of shape
`(p, b, written s b)` spelled in the context `(p, s, b)`. -/
theorem stationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.stationPiece, stationPieceL,
    Tile.Construction.Passes.Lift.Lft1Station.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eq, nativeStorePiece_eq, nativeReturnPiece_eq]
  congr 1
  · congr 1
    simp only [Tile.Construction.Passes.Lift.Lft1Guide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Passes.Lift.Lft1Guide.guideTile]
    split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Passes.Lift.Lft1Station.forkTile]
    split_ifs <;> rfl

end Station

section Shear

variable (base : LL → String)

theorem crossedGlue_relabel (a : MoveL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue (relabelMove (spellW base) a) up =
      spellW base (crossedGlueL a up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue, crossedGlueL, relabelMove,
      relabel]
  cases a.2 (if up then yp else ym) <;> rfl

theorem beforeBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (beforeBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, beforeBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem afterBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.afterBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (afterBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, afterBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem bridgeMoves_relabel (a b : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves (relabelMove (spellW base) a)
        (relabelMove (spellW base) b) (spellW base c) up =
      (bridgeMovesL a b c up).map (relabelMove (spellW base)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves, bridgeMovesL, List.map_map]
  congr 1
  funext k
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile, bridgeTileL, relabel]
  split_ifs <;> rfl

theorem shearGo_relabel : ∀ (L : List MoveL) (o sp : MoveL),
    Tile.Construction.Passes.Lift.Lft1Shear.shearGo (relabelMove (spellW base) o)
        (relabelMove (spellW base) sp) (L.map (relabelMove (spellW base))) =
      (shearGoL o sp L).map (relabelMove (spellW base))
  | [], _, _ => rfl
  | cur :: rest, o, sp => by
    have hup : Tile.Construction.Passes.Lift.Lft1Shear.crossesUp (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesUpL o cur := rfl
    have hdn : Tile.Construction.Passes.Lift.Lft1Shear.crossesDown (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesDownL o cur := rfl
    have hsh : Tile.Construction.Passes.Lift.Lft1Shear.shifted (relabelMove (spellW base) cur) =
        relabelMove (spellW base) (shiftedL cur) := rfl
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearGo, shearGoL, hup, hdn,
        hsh,
      crossedGlue_relabel]
    split_ifs
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [shearGo_relabel rest cur]
      simp

/-- **The shear commutes with spelling**: shearing the spelled moves is
spelling the sheared local moves (crossed glues and bridge labels included). -/
theorem shearMoves_relabel (L : List MoveL) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearMoves (L.map (relabelMove (spellW base))) =
      (shearMovesL L).map (relabelMove (spellW base)) := by
  cases L with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearMoves, shearMovesL]
    exact shearGo_relabel base rest first (shiftedL first)

end Shear

/-- **Mirror of the sheared station**: `Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece
p s b` is the sheared local station of shape `(p, b, written s b)`, spelled in
context `(p, s, b)`. -/
theorem shearedStationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b =
      (stationL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece, stationPiece_eq, stationL]
  exact shearMoves_relabel (baseL p s b) _

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellC p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellC p s b := funext (spellG_tag p s b)

/-- **The driver's stations are the source stations**: with the source
spelling, the template of `(s, b)` is `Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p
s b` translated by `v`. -/
theorem template_source (p : Parity) (v : Position 3) (s : State) (b : Bool) :
    (liftDriver (relabel spellG) p v).template s b =
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b).map
          (translateMove v) := by
  rw [shearedStationPiece_eq, ← ents_map]
  simp only [liftDriver, List.map_map]
  congr 1
  funext en
  simp [relabelMove, relabel_relabel, spellG_comp_tag]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

theorem shearGo_append (b : SMove) (B : List SMove) (hb : b.1 1 < 13) :
    ∀ (A : List SMove) (o sp : SMove), (lastOf o A).1 1 < 13 →
      shearGo o sp (A ++ b :: B) = shearGo o sp A ++ shearGo b (shifted b) B
  | [], o, sp, ho => by
    have hu : crossesUp o b = false := by
      simp only [crossesUp, decide_eq_false_iff_not, not_and, not_le]; intro; exact hb
    have hd : crossesDown o b = false := by
      simp only [crossesDown, decide_eq_false_iff_not, not_and, not_lt]
      intro h; simp only [lastOf] at ho; omega
    simp [shearGo, hu, hd]
  | a :: A, o, sp, ho => by
    have ih := shearGo_append b B hb A a
    simp only [List.cons_append, shearGo]
    split_ifs <;> simp [ih _ ho]

theorem shearMoves_append (A B : List SMove) (a : SMove) (b : SMove)
    (ha : (lastOf a A).1 1 < 13) (hb : b.1 1 < 13) :
    shearMoves ((a :: A) ++ (b :: B)) = shearMoves (a :: A) ++ shearMoves (b :: B) := by
  simp only [List.cons_append, shearMoves]
  exact shearGo_append b B hb A a (shifted a) ha

@[simp] theorem pos_apply0 (x y z : ℤ) : pos x y z 0 = x := rfl

@[simp] theorem pos_apply1 (x y z : ℤ) : pos x y z 1 = y := rfl

@[simp] theorem pos_apply2 (x y z : ℤ) : pos x y z 2 = z := rfl

theorem shearGo_tx (d : ℤ) : ∀ (A : List SMove) (o sp : SMove),
    shearGo (tx d o) (tx d sp) (A.map (tx d)) = (shearGo o sp A).map (tx d)
  | [], _, _ => rfl
  | a :: A, o, sp => by
    have hu : crossesUp (tx d o) (tx d a) = crossesUp o a := by rfl
    have hd : crossesDown (tx d o) (tx d a) = crossesDown o a := by rfl
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    have hg : ∀ up, crossedGlue (tx d o) up = crossedGlue o up := fun _ => rfl
    have hbb : ∀ m g up, beforeBridge (tx d m) g up = tx d (beforeBridge m g up) :=
      fun _ _ _ => rfl
    have hab : ∀ m g up, afterBridge (tx d m) g up = tx d (afterBridge m g up) :=
      fun _ _ _ => rfl
    have hbm : ∀ m m' g up, bridgeMoves (tx d m) (tx d m') g up =
        (bridgeMoves m m' g up).map (tx d) := by
      intro m m' g up
      simp [bridgeMoves, tx, List.map_map, Function.comp_def]
    simp only [List.map_cons, shearGo, hu, hd, hs, hg]
    split_ifs <;> simp [hbb, hab, hbm, shearGo_tx d A]

theorem shearMoves_tx (d : ℤ) (A : List SMove) :
    shearMoves (A.map (tx d)) = (shearMoves A).map (tx d) := by
  cases A with
  | nil => rfl
  | cons a A =>
    simp only [List.map_cons, shearMoves]
    have hs : shifted (tx d a) = tx d (shifted a) := rfl
    rw [hs, shearGo_tx]

theorem lastOf_append (o z : SMove) : ∀ (X : List SMove), lastOf o (X ++ [z]) = z
  | [] => rfl
  | a :: X => lastOf_append a z X

theorem lastOf_map_tx (d : ℤ) : ∀ (o : SMove) (X : List SMove),
    lastOf (tx d o) (X.map (tx d)) = tx d (lastOf o X)
  | _, [] => rfl
  | _, a :: X => lastOf_map_tx d a X

/-- A source station starts at the LU `(-1,1,1)` and ends at the fork `(31,1,0)`. -/
theorem stationPiece_ends (p : Parity) (s : State) (b : Bool) :
    ∃ a A, Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b = a :: A ∧ a.1 1 = 1 ∧
      (lastOf a A).1 1 = 1 := by
  rw [stationPiece_eq]
  refine ⟨relabelMove (spellC p s b) (pos (-1) 1 1, readerTileL b .lu),
    ((((readerPieceL b).tail ++ nativeStorePieceL p b (written s b) ++
      nativeReturnPieceL p (written s b)) ++ guidePieceL)).map (relabelMove (spellC p s b)) ++
      [relabelMove (spellC p s b) (pos 31 1 0, forkTileL)], ?_, rfl, ?_⟩
  · simp [stationPieceL, nativeStationPieceL, readerPieceL,
      Tile.Construction.Passes.Lift.Lft1Reader.readerPos, List.map_append]
  · rw [lastOf_append]
    rfl

theorem stationAt_ends (p : Parity) (s : State) (b : Bool) (i : ℕ) :
    ∃ a A, stationAt p s b i = a :: A ∧ a.1 1 = 1 ∧ (lastOf a A).1 1 = 1 := by
  obtain ⟨a, A, h, ha, hl⟩ := stationPiece_ends p s b
  refine ⟨tx (32 * (i : ℤ)) a, A.map (tx (32 * (i : ℤ))), ?_, ?_, ?_⟩
  · simp only [stationAt, h, List.map_cons]
    rfl
  · simpa [tx] using ha
  · rw [lastOf_map_tx]
    simpa [tx] using hl

theorem shearMoves_stationAt (p : Parity) (s : State) (b : Bool) (i : ℕ) :
    shearMoves (stationAt p s b i) =
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b).map
          (tx (32 * (i : ℤ))) := by
  have : stationAt p s b i =
      (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b).map (tx (32 * (i : ℤ))) := rfl
  rw [this, shearMoves_tx]
  rfl

/-- The source keyed route starts at the reset tail's first cell, `y = 2`. -/
theorem routePieceN_head (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n : ℕ) :
    ∃ r R, Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n = r :: R ∧ r.1 1 = 2 := by
  simp only [Tile.Construction.Passes.Lift.Lft1Route.routePieceN,
    Tile.Construction.Passes.Lift.Lft1Route.tailPiece,
        Tile.Construction.Passes.Lift.Lft1Route.serialPiece,
    Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints,
    Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  simp only [List.length_cons, List.finRange_succ, List.map_cons,
    List.cons_append]
  exact ⟨_, _, rfl, by simp [Tile.Construction.Passes.Lift.Lft1Route.point]⟩

theorem translate_tx (p : Parity) (v : Position 3) (k : ℕ) (d : ℤ) (m : SMove)
    (hv : v = P (d + 32 * (k : ℤ), 0, 0)) :
    translateMove ((liftDriver (relabel spellG) p v).origin k) (translateMove v m) =
      tx d m := by
  have ho : ∀ a, (liftDriver (relabel spellG) p v).origin k a = (k : ℤ) * P (-32, 0, 0) a :=
    fun a => Tile.Construction.Passes.Driver.Driver.origin_apply _ k a
  simp only [translateMove, tx, Prod.mk.injEq, and_true]
  funext a
  rw [Position.translate_apply, Position.translate_apply, ho, hv]
  fin_cases a <;> simp [P] <;> ring

/-- **The station part of the source pass is the driver's row.**  For a word
`bits` read from state `s`, with station `j` at `x + 32 (i + j)`, the shear of
the station sequence is the driver's station moves at offset
`32 (i + |bits| - 1)`. -/
theorem shear_stationRun (p : Parity) :
    ∀ (bits : List Bool) (s : State) (i : ℕ) (v : Position 3), bits ≠ [] →
      v = P (32 * ((i : ℤ) + bits.length - 1), 0, 0) →
      shearMoves (stationRun p s i bits).1 = passMoves (liftDriver (relabel spellG) p v) s bits
  | [], _, _, _, h, _ => absurd rfl h
  | [b], s, i, v, _, hv => by
    simp only [stationRun, List.append_nil, passMoves, List.length_nil]
    rw [shearMoves_stationAt]
    simp only [Tile.Construction.Passes.Driver.Driver.placed, template_source, List.map_map]
    congr 1
    funext m
    refine (translate_tx p v 0 (32 * (i : ℤ)) m ?_).symm
    rw [hv]
    congr 2
    simp
  | b :: b' :: w, s, i, v, _, hv => by
    obtain ⟨a, A, ha, -, hl⟩ := stationAt_ends p s b i
    obtain ⟨r, R, hr, hr1, -⟩ := stationAt_ends p (step s b) b' (i + 1)
    have hrest : (stationRun p (step s b) (i + 1) (b' :: w)).1 =
        r :: (R ++ (stationRun p (step (step s b) b') (i + 1 + 1) w).1) := by
      simp only [stationRun, hr, List.cons_append]
    rw [show (stationRun p s i (b :: b' :: w)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 by
        simp only [stationRun], ha, hrest,
      shearMoves_append A _ a r (by rw [hl]; norm_num) (by rw [hr1]; norm_num), ← ha, ← hrest,
      shear_stationRun p (b' :: w) (step s b) (i + 1) v (by simp)
        (by rw [hv]; congr 2; simp; ring)]
    change _ = (liftDriver (relabel spellG) p v).placed s b (b' :: w).length ++ _
    congr 1
    rw [shearMoves_stationAt]
    simp only [Tile.Construction.Passes.Driver.Driver.placed, template_source, List.map_map]
    congr 1
    funext m
    refine (translate_tx p v (b' :: w).length (32 * (i : ℤ)) m ?_).symm
    rw [hv]
    congr 2
    simp
    ring

theorem lastOf_append_cons (o c : SMove) : ∀ (A C : List SMove),
    lastOf o (A ++ c :: C) = lastOf c C
  | [], _ => rfl
  | a :: A, C => lastOf_append_cons a c A C

theorem stationRun_ends (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ), bits ≠ [] →
    ∃ a A, (stationRun p s i bits).1 = a :: A ∧ (lastOf a A).1 1 = 1
  | [], _, _, h => absurd rfl h
  | [b], s, i, _ => by
    obtain ⟨a, A, ha, -, hl⟩ := stationAt_ends p s b i
    exact ⟨a, A, by simp [stationRun, ha], hl⟩
  | b :: b' :: w, s, i, _ => by
    obtain ⟨a, A, ha, -, -⟩ := stationAt_ends p s b i
    obtain ⟨r, R, hr, hl⟩ := stationRun_ends p (b' :: w) (step s b) (i + 1) (by simp)
    refine ⟨a, A ++ r :: R, ?_, by rw [lastOf_append_cons]; exact hl⟩
    rw [show (stationRun p s i (b :: b' :: w)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 by
        simp only [stationRun], ha, hr]
    rfl

/-- **The source LIFT_1 pass is the driver's row followed by the keyed route**:
`Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p k bits` (read from `initial`, stations at
`x = 32 j`, one shear of the whole sequence) is the driver's station moves at
offset `32 (|bits| - 1)` followed by the sheared keyed route. -/
theorem shearedPass_source (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (bits : List Bool) (hb : bits ≠ []) :
    shearedPass p k bits =
      passMoves (liftDriver (relabel spellG) p (P (32 * ((bits.length : ℤ) - 1), 0, 0)))
          initial bits ++
        shearMoves (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k bits.length) := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hb
  obtain ⟨r, R, hr, hr1⟩ := routePieceN_head p k (b :: w).length
  obtain ⟨a', A', hA', hl⟩ := stationRun_ends p (b :: w) initial 0 hb
  rw [shearedPass, orderedPass, hA', hr,
    shearMoves_append A' R a' r (by rw [hl]; norm_num) (by rw [hr1]; norm_num),
    ← hA', ← hr, shear_stationRun p (b :: w) initial 0
      (P (32 * (((b :: w).length : ℤ) - 1), 0, 0)) hb (by simp)]

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove tx lastOf)

section Translate

open Tile.Construction.Passes.Fan.StructuralGuide (toward axisSegment polyline)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints lowerCorners)

open Tile.Construction.Passes.Lift.Lift1J (pos_apply0 pos_apply1 pos_apply2)

end Translate

section Blocks

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown)

open Tile.Construction.Passes.Lift.Lift1J (shearMoves_append shearMoves_tx lastOf_append_cons lastOf_map_tx pos_apply0 pos_apply1 pos_apply2)

theorem shear_app {X Y : List SMove} (hX : Low X) (hY : ∀ b B, Y = b :: B → b.1 1 < 13) :
    shearMoves (X ++ Y) = shearMoves X ++ shearMoves Y := by
  cases X with
  | nil => rfl
  | cons a A =>
    cases Y with
    | nil => rw [List.append_nil, show shearMoves ([] : List SMove) = [] from rfl, List.append_nil]
    | cons b B => exact shearMoves_append A B a b (hX.2 a A rfl) (hY b B rfl)

variable (p : Parity) (k : RouteKey)

end Blocks

section LocalRoute

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves)

open Tile.Construction.Passes.Lift.Lift1J (shearMoves_tx)

end LocalRoute

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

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

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Source

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (P3 P_P3 relabel_relabel)

end Source

section Run

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (ents Ent liftDriver t0Tile exitTile exitCell allShapes GLab tag)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Geometry.Segments (pieceBoxes Covers ClipApart InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

variable {L' : Type} [DecidableEq L']

end Run

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Lift.PaintLiftStation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedStationPiece stationAt stationRun finalRouteKey)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity GLab globSys spellG spellC tag relabel relabelMove ents ents_map stationL exitCell exitTile t0Tile routeG allShapes shearedStationPiece_eq spellG_comp_tag relabel_relabel readerTileL readerTile_eq tx lastOf stationAt_ends shearMoves_stationAt parentC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (Low shear_app)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- With the source spelling, the station part is the sheared source station. -/
theorem ents_spellG (p : Parity) (s : State) (b : Bool) :
    (ents p b (written s b)).map (fun en => (P en.c, relabel (spellG ∘ tag p s b) en.t)) =
      shearedStationPiece p s b := by
  rw [shearedStationPiece_eq, ← ents_map, List.map_map, spellG_comp_tag]
  rfl

/-- The sheared source station starts with the reader LU at `(-1, 1, 1)`. -/
theorem station_head (p : Parity) (s : State) (b : Bool) :
    (shearedStationPiece p s b).head? =
      some (P (-1, 1, 1), Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s b .lu) := by
  obtain ⟨en, hh, hc, ht⟩ := (allShapes p b (written s b)).head
  rw [← ents_spellG, List.head?_map, hh, Option.map_some, hc, ht, spellG_comp_tag,
    readerTile_eq p s b .lu]
  rfl

theorem stationAt_low (p : Parity) (s : State) (b : Bool) (i : ℕ) : Low (stationAt p s b i) := by
  obtain ⟨a, A, h, ha, hl⟩ := stationAt_ends p s b i
  refine ⟨fun b' B hb => ?_, fun a' A' ha' => ?_⟩
  · rw [h] at hb
    cases hb
    omega
  · rw [h] at ha'
    cases ha'
    omega

/-- **The shear of the source station run is the station list.** -/
theorem shear_stationRun (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ),
    shearMoves (stationRun p s i bits).1 = stationsAt p s i bits
  | [], _, _ => rfl
  | [b], s, i => by
      simp only [stationRun, List.append_nil, stationsAt]
      rw [shearMoves_stationAt]
  | b :: b' :: w, s, i => by
      have hrest : (stationRun p s i (b :: b' :: w)).1 =
          stationAt p s b i ++ (stationRun p (step s b) (i + 1) (b' :: w)).1 :=
        Tile.Construction.Passes.Lift.Lft1Shear.stationRun_cons_fst p s i b (b' :: w)
      rw [hrest, shear_app (stationAt_low p s b i), shearMoves_stationAt,
        shear_stationRun p (b' :: w) (step s b) (i + 1)]
      · rfl
      · intro c C hc
        obtain ⟨a, A, h, ha, -⟩ := stationAt_ends p (step s b) b' (i + 1)
        have hr : (stationRun p (step s b) (i + 1) (b' :: w)).1 =
            stationAt p (step s b) b' (i + 1) ++
              (stationRun p (step (step s b) b') (i + 1 + 1) w).1 :=
          Tile.Construction.Passes.Lift.Lft1Shear.stationRun_cons_fst p (step s b) (i + 1) b' w
        rw [hr, h] at hc
        cases hc
        omega

/-- The first move of the station list of a word: the reader LU at `(-1, 1, 1)`. -/
theorem stationsAt_head (p : Parity) (s : State) (i : ℕ) (b : Bool) (w : List Bool) :
    (stationsAt p s i (b :: w)).head? =
      some (tx (32 * (i : ℤ)) (P (-1, 1, 1), Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s
          b .lu)) := by
  show ((shearedStationPiece p s b).map (tx (32 * (i : ℤ))) ++ _).head? = _
  rw [List.head?_append, List.head?_map, station_head]
  rfl

end

end Tile.Construction.Passes.Lift.PaintLiftStation



end

-- source: Tile.Construction.Passes.Lift.PaintLiftPass
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftPass

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag readerTileL liftDriver shearedPass_source)

open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation

open Tile.Construction.Passes.Lift.PaintLiftRoute

noncomputable section

/-- **The source LIFT_1 pass is the station list, then the sheared route.** -/
theorem lift1_pass_eq (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ []) :
    shearedPass p k bits =
      stationsAt p initial 0 bits ++ shearMoves (routePieceN p k bits.length) := by
  rw [shearedPass_source p k bits hb, ← shear_stationRun p bits initial 0]
  congr 2
  refine (Tile.Construction.Passes.Lift.Lift1J.shear_stationRun p bits initial 0 _ hb ?_).symm
  simp

/-- A zero `x`-shift is the identity. -/
theorem tx_zero (m : SMove) : tx (32 * ((0 : ℕ) : ℤ)) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [tx, Nat.cast_zero, mul_zero, add_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The pass starts with the reader LU at `(-1, 1, 1)`. -/
theorem lift1_pass_head_proof (p : Parity) (k : RouteKey) (b : Bool) (w : List Bool) :
    (shearedPass p k (b :: w)).head? =
      some (P (-1, 1, 1), Tile.Construction.Passes.Lift.Lft1Reader.readerTile p initial b .lu) := by
  rw [lift1_pass_eq p k (b :: w) (by simp), List.head?_append, stationsAt_head, tx_zero]
  rfl

end

end Tile.Construction.Passes.Lift.PaintLiftPass



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.PaintLiftPass in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control (State step initial) in
open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass stationRun finalRouteKey) in
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN nextLaunch) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Out.BtermLiftJ (P) in
open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG spellG2 tag readerTileL liftDriver) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (spellR luTileR eT headE mvS sh32) in
theorem solution :
    ∀ (p : Parity) (k : RouteKey) (b : Bool) (w : List Bool),
    (shearedPass p k (b :: w)).head? =
      some (P (-1, 1, 1), Tile.Construction.Passes.Lift.Lft1Reader.readerTile p initial b .lu) :=
  @Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_head_proof
end
