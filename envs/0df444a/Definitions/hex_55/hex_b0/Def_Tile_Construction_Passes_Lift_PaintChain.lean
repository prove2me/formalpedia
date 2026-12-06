-- Prove2me | Definitions.hex_55.hex_b0.Def_Tile_Construction_Passes_Lift_PaintChain
-- name    : Tile_Construction_Passes_Lift_PaintChain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:37:43.125601+00:00
-- url     : https://prove2.me/theorems/55b0fd24-1242-4143-90f7-ef4c1fe66886
-- title:
--   Tile.Construction.Passes.Lift.PaintChain
-- statement:
--   G10 paint: generic bond-chain transport.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.PaintChain` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/PaintChain.lean

import Definitions.hex_19.hex_71.Def_Tile_ATAM_QuarterTurn
import Definitions.hex_54.hex_49.Def_Tile_Construction_Platform_ExecutableScale_grp
import Definitions.hex_43.hex_d2.Def_Tile_Checker_FiniteSingletonRouteTranslation
import Definitions.hex_c5.hex_5a.Def_Tile_ATAM_GlueLift
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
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
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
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
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.WithBot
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- A physical move of the native platform: a cell and a `String`-glued tile. -/
abbrev SMove := PhysicalMove 3 String

/-- `b` sits on a lattice neighbour of `a` and the two facing native glues are
one positive-strength identity. -/
def Bonds (a b : SMove) : Prop :=
  ∃ e : Direction 3, nbr a.1 e = b.1 ∧
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw a.2 b.2 e

/-- **A bond chain**: every move after the first bonds, with positive native
strength, to the move placed just before it (the shape of
`ReturnBonds.BondChain`). -/
def BondChain : List SMove → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => Bonds a b ∧ BondChain (b :: rest)

/-- **A move map** into the native platform: a cell map and a direction map
that commute with lattice stepping, and a tile map carrying positive bonds of
the source glue `G` to positive native bonds on the mapped direction. -/
structure MoveMap {L : Type} [DecidableEq L] (G : GluePhysics L) where
  pos : Position 3 → Position 3
  dir : Direction 3 → Direction 3
  tile : PhysicalTile 3 L → PhysicalTile 3 String
  nbr_eq : ∀ (q : Position 3) (e : Direction 3), pos (nbr q e) = nbr (pos q) (dir e)
  bond_pos : ∀ (a b : PhysicalTile 3 L) (e : Direction 3),
    0 < bondStrength G.interactionLaw a b e →
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tile a)
          (tile b) (dir e)

end Tile.Construction.Passes.Lift.PaintChain

namespace Tile.Construction.Passes.Lift.PaintChain.MoveMap

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- The image of a move. -/
def apply (F : MoveMap G) (m : PhysicalMove 3 L) : SMove := (F.pos m.1, F.tile m.2)

@[simp] theorem apply_fst (F : MoveMap G) (m : PhysicalMove 3 L) : (F.apply m).1 = F.pos m.1 := rfl

@[simp] theorem apply_snd (F : MoveMap G) (m : PhysicalMove 3 L) : (F.apply m).2 = F.tile m.2 := rfl

/-- Move maps compose: a native-to-native map after a source map. -/
def comp (F : MoveMap Tile.Construction.Platform.TileNumbering.glue) (H : MoveMap G) :
    MoveMap G where
  pos := F.pos ∘ H.pos
  dir := F.dir ∘ H.dir
  tile := F.tile ∘ H.tile
  nbr_eq := fun q e => by
    simp only [Function.comp]
    rw [H.nbr_eq, F.nbr_eq]
  bond_pos := fun a b e h => F.bond_pos _ _ _ (H.bond_pos a b e h)

@[simp] theorem comp_apply (F : MoveMap Tile.Construction.Platform.TileNumbering.glue)
    (H : MoveMap G) (m : PhysicalMove 3 L) :
    (F.comp H).apply m = F.apply (H.apply m) := rfl

/-- **Relabelling** by any label map into `String` (cells and directions fixed):
a positive bond is one shared label, which stays shared. -/
def relabel (g : L → String) : MoveMap G where
  pos := id
  dir := id
  tile := GlueLift.liftTile g
  nbr_eq := fun _ _ => rfl
  bond_pos := fun a b e h => by
    change 0 < G.bond (a e) (b e.opposite) at h
    change 0 < Tile.Construction.Platform.TileNumbering.glue.bond ((a e).map g)
        ((b e.opposite).map g)
    obtain ⟨l, ha, hb, -⟩ := (GluePhysics.bond_pos_iff G _ _).mp h
    rw [ha, hb]
    simp [GluePhysics.bond, Tile.Construction.Platform.TileNumbering.glue]

/-- **A quarter turn** of cells, directions and tiles. -/
def rotate (q : QuarterTurn) : MoveMap Tile.Construction.Platform.TileNumbering.glue where
  pos := q.rotatePosition
  dir := q.rotateDirection
  tile := Tile.ATAM.rotateTile q
  nbr_eq := fun p e => by
    change q.rotatePosition (Position.translate e.step p) =
      Position.translate (q.rotateDirection e).step (q.rotatePosition p)
    exact q.rotate_step p e
  bond_pos := fun a b e h => by
    change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
        (Tile.ATAM.rotateTile q a (q.rotateDirection e))
      (Tile.ATAM.rotateTile q b (q.rotateDirection e).opposite)
    rw [← q.rotateDirection_opposite e, rotateTile_apply_rotate, rotateTile_apply_rotate]
    exact h

/-- **A translation** of cells. -/
def translate (v : Position 3) : MoveMap Tile.Construction.Platform.TileNumbering.glue where
  pos := Position.translate v
  dir := id
  tile := id
  nbr_eq := fun q e => (route_nbr_translate v q e).symm
  bond_pos := fun _ _ _ h => h

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

end Good

end Tile.Construction.Passes.Lift.PaintChain


