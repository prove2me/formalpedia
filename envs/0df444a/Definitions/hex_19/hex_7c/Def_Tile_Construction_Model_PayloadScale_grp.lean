-- Prove2me | Definitions.hex_19.hex_7c.Def_Tile_Construction_Model_PayloadScale_grp
-- name    : Tile_Construction_Model_PayloadScale_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:00:52.583553+00:00
-- url     : https://prove2.me/theorems/197c35f8-8b6c-46bd-ade8-58e3eb2e815b
-- title:
--   Model.PayloadScale and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Model.WordCodec`, `Tile.Construction.Model.PayloadScale`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Model/WordCodec.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Model/PayloadScale.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_cb.Def_Tile_Simulation_CanonicalTarget
import Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
import Definitions.hex_b2.hex_77.Def_Tile_Construction_Model_Scale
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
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
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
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

-- source: Tile.Construction.Model.WordCodec
section

set_option autoImplicit false

namespace Tile.Construction.Model.WordCodec

open Tile.ATAM Tile.Geometry Tile.Simulation

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The inventory index of a target tile (its first, hence only, occurrence). -/
def tileIdx (t : TileType 2 (GluePort code.Label)) : ℕ :=
  (code.tiles.map code.decodeTile).idxOf t

variable (n : ℕ) (hn : code.tiles.length = n)

end Tile.Construction.Model.WordCodec



end

-- source: Tile.Construction.Model.PayloadScale
section

set_option autoImplicit false

namespace Tile.Construction.Model.PayloadScale

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

theorem pairsIn_length (c : List (Bool × Bool)) : (pairsIn c).length = 12 * c.length := by
  induction c with
  | nil => rfl
  | cons p c ih =>
      simp only [pairsIn, List.flatMap_cons, List.length_append, bitSym, List.length_cons,
        List.length_nil] at ih ⊢
      rw [ih]; ring

theorem bodyBits_length (body : List BodySymbol) : (bodyBits body).length = 6 * body.length := by
  induction body with
  | nil => rfl
  | cons s body ih =>
      simp only [bodyBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      rw [ih]
      cases s <;> simp [bodySymbolBits, dirSym] <;> ring

theorem fieldsIn_length (w : ℕ) (fs : List (Bool × List (Bool × Bool)))
    (hw : ∀ f ∈ fs, f.2.length = w) : (fieldsIn fs).length = fs.length * (6 + 12 * w) := by
  induction fs with
  | nil => simp [fieldsIn]
  | cons f fs ih =>
      have h1 := hw f List.mem_cons_self
      have ih' := ih (fun g hg => hw g (List.mem_cons_of_mem f hg))
      simp only [fieldsIn, List.flatMap_cons, List.length_append, List.length_cons] at ih' ⊢
      rw [ih', pairsIn_length, h1]
      simp only [sepSym, List.length_cons, List.length_nil]
      ring

/-- The delivered length for fields of a common width `w`. -/
theorem deliveredWord_length (w : ℕ) (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)
    (hw : ∀ f ∈ fs, f.2.length = w) :
    (deliveredWord d0 d1 m c fs body ds).length =
      1 + 6 * (7 + 2 * c.length + fs.length * (1 + 2 * w) + body.length + ds.length) := by
  simp only [deliveredWord, deliveredTail, counterBlock, probeTail, List.length_cons,
    List.length_append, pairsIn_length, fieldsIn_length w fs hw, bodyBits_length,
    probeBits_length, dirSym, sepSym, endSym, List.length_nil]
  ring

/-- The R5 shape of a delivered word at target size `n`. -/
structure R5Shape (n : ℕ) (c : List (Bool × Bool)) (fs : List (Bool × List (Bool × Bool)))
    (body : List BodySymbol) (ds : List Bool) : Prop where
  counter_width : c.length = (Tile.Construction.Model.Scale.widths n).1
  fields_count : fs.length = 14
  fields_width : ∀ f ∈ fs, f.2.length = (Tile.Construction.Model.Scale.widths n).1
  body_count : body.length = 4 * n ^ 2 + 5 * n + 1
  probe_width : ds.length = (Tile.Construction.Model.Scale.widths n).2

/-- The payload size at target size `n`: the delivered length is `r5C n + 2`. -/
def r5C (n : ℕ) : ℕ := Tile.Construction.Model.Scale.wordLengthR5 n - 2

/-- The probe size at target size `n`: the probe word length is `r5M n + 2`. -/
def r5M (n : ℕ) : ℕ := 17 + 6 * (Tile.Construction.Model.Scale.widths n).2

theorem two_le_wordLengthR5 (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
  unfold Tile.Construction.Model.Scale.wordLengthR5 Tile.Construction.Model.Scale.wordLength; omega

theorem r5C_add_two (n : ℕ) : r5C n + 2 = Tile.Construction.Model.Scale.wordLengthR5 n := by
  have := two_le_wordLengthR5 n; unfold r5C; omega

theorem r5M_le_r5C (n : ℕ) : r5M n ≤ r5C n := by
  unfold r5M r5C Tile.Construction.Model.Scale.wordLengthR5 Tile.Construction.Model.Scale.wordLength
  omega

theorem widths_pos (n : ℕ) : 1 ≤ (Tile.Construction.Model.Scale.widths n).1 ∧ 1 ≤
    (Tile.Construction.Model.Scale.widths n).2 := by
  rw [← Tile.Construction.Model.Scale.widths_fixed n]
  exact ⟨le_max_left _ _, le_max_left _ _⟩

open Tile.ATAM Tile.Geometry

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Model.PayloadScale



end


