-- Prove2me | Definitions.hex_eb.hex_8e.Def_Tile_Construction_Chain_CrossTdnPairs
-- name    : Tile_Construction_Chain_CrossTdnPairs
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:41:12.447636+00:00
-- url     : https://prove2.me/theorems/eb8e096f-b116-4027-ac52-760056d99f45
-- title:
--   Tile.Construction.Chain.CrossTdnPairs
-- statement:
--   Conditional finite TDN/chain pair classification.
--
--   Definition layer of module `Tile.Construction.Chain.CrossTdnPairs` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/CrossTdnPairs.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_46.hex_8b.Def_Tile_Construction_Native_RegionShallow
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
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
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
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
import Init.Util
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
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
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Mathlib.Data.Finset.SDiff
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
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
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

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossTdnPairs

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Native.RegionShallow (allK)

inductive Phase where
  | station | pre | segment (east : Bool) | head
  deriving DecidableEq

/-- Classification of every finite local pair satisfying the cooriented
final-pass y/z equality and x residue. -/
def pairOK (K : CKind) (t : ℤ × ℤ × ℤ × ℕ)
    (phase : Phase) (c : Cell) : Bool :=
  !decide (t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
    t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) ||
  match K, phase with
  | .P, .station => decide (t.1 = c.1)
  | .P, .segment false => decide (c.1 - t.1 = 32)
  | .F, .head => decide (t.1 - c.1 = 32)
  | .M, .head => decide (t.1 - c.1 = 32)
  | _, _ => false

/-- The twelve exact generated source tables, including both parities and
both station bits, satisfy the pair classification. -/
def finitePairsOK : Bool :=
  allK.all fun K => (chainTmpl K).all fun t =>
    [false, true].all fun p =>
      ([false, true].all fun b =>
        (stationCells p b).all fun c => pairOK K t .station c) &&
      (prefixCells p).all (pairOK K t .pre) &&
      ([false, true].all fun east =>
        (segCells p east).all fun c => pairOK K t (.segment east) c) &&
      (headCells p).all (pairOK K t .head)

/-- The offset `c.x - t.x` a phase allows for a chain cell of kind `K`. -/
def allowedOff : CKind → Phase → Option ℤ
  | .P, .station => some 0
  | .P, .segment false => some 32
  | .F, .head => some (-32)
  | .M, .head => some (-32)
  | _, _ => none

/-- `d` is the allowed offset. -/
def OffOK : Option ℤ → ℤ → Prop
  | some v, d => d = v
  | none, _ => False

/-- No multiple of `32` in `[a, b]`. -/
def noMult (a b : ℤ) : Bool := decide (b < a ∨ b - b % 32 < a)

/-- Every multiple of `32` in `[lo, hi]` is the allowed offset. -/
def offBoxOK : Option ℤ → ℤ → ℤ → Bool
  | some v, lo, hi => noMult lo (min hi (v - 1)) && noMult (max lo (v + 1)) hi
  | none, lo, hi => noMult lo hi

/-- The `y`/`z` equations and `t.y ≤ 8` have no solution on the boxes `bt`, `bc`. -/
def Apart (bt bc : Cell × Cell) : Prop :=
  min (max bt.1.2.1 bt.2.2.1) 8 < min bc.1.2.1 bc.2.2.1 - 17 ∨
    max bc.1.2.1 bc.2.2.1 - 17 < min bt.1.2.1 bt.2.2.1 ∨
    max bt.1.2.2 bt.2.2.2 < min bc.1.2.2 bc.2.2.2 + 7 ∨
    max bc.1.2.2 bc.2.2.2 + 7 < min bt.1.2.2 bt.2.2.2

instance (bt bc : Cell × Cell) : Decidable (Apart bt bc) := by
  unfold Apart
  infer_instance

/-- The pair test of a chain box `bt` and a TDN box `bc`. -/
def pairBoxOK (v : Option ℤ) (bt bc : Cell × Cell) : Bool :=
  decide (Apart bt bc) ||
    offBoxOK v (min bc.1.1 bc.2.1 - max bt.1.1 bt.2.1) (max bc.1.1 bc.2.1 - min bt.1.1 bt.2.1)

/-- The box-pair test for every box of the chain template of kind `K`. -/
def boxesOK (K : CKind) : Bool :=
  (Tile.Geometry.Segments.pieceBoxes (Tile.Construction.Chain.Chain.chainTurns K)).all fun bt =>
    ([false, true].all fun p => [false, true].all fun b =>
      (Tile.Geometry.Segments.pieceBoxes
          (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.stationTurns p b)).all
        (pairBoxOK (allowedOff K .station) bt)) &&
    (Tile.Geometry.Segments.pieceBoxes
        Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.prefixTurns).all
      (pairBoxOK (allowedOff K .pre) bt) &&
    ([false, true].all fun east =>
      (Tile.Geometry.Segments.pieceBoxes (Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.segTurns
          east)).all
        (pairBoxOK (allowedOff K (.segment east)) bt)) &&
    (Tile.Geometry.Segments.pieceBoxes
        Tile.Construction.Passes.Tdn.TDNKGenerated.Rule.headTurns).all
      (pairBoxOK (allowedOff K .head) bt)

/-- Membership in one of the exact source lists at a fixed parity. The bit
arguments are used only in the source phases where they select a list. -/
def SourcePiece (p b : Bool) : Phase → Cell → Prop
  | .station, c => c ∈ stationCells p b
  | .pre, c => c ∈ prefixCells p
  | .segment east, c => c ∈ segCells p east
  | .head, c => c ∈ headCells p

end Tile.Construction.Chain.CrossTdnPairs


