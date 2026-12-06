-- Prove2me | solution 1 for Tile.Construction.Prefix.Q6EvenFExclusion.FLft.northPort_lstem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T18:15:54.485954+00:00
-- url     : https://prove2.me/submissions/9ec23b05-9651-4c97-aa07-35f3ffaeb434

import Theorems.hex_5b.hex_09.Thm_Tile_Construction_Prefix_Q6EvenFExclusion_FLft_northPort_lstem_oddRepair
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
import Lean.Elab.Tactic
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
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.EvenFStem
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Prefix.EvenStationHeads (heads EvenNs)

open Tile.Construction.Passes.Lift.SpellChars

theorem Stem.lit {s : String} (h : Pre s) : Stem s := h

theorem Stem.pre {s : String} (h : Stem s) : Pre s := h

/-- An arbitrary right continuation (frame, side or mode suffix) preserves a stem. -/
theorem Stem.append {s : String} (h : Stem s) (tail : String) : Stem (s ++ tail) := by
  obtain ⟨pc, hp, hl⟩ := h
  refine ⟨pc, hp, hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

/-- Some prefix of the literal's characters separates from the station heads. -/
theorem stem_of_any {s : String}
    (h : (List.range (s.toList.length + 1)).any (fun k => decide (SepC (s.toList.take k))) = true) :
    Stem s := by
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  exact ⟨s.toList.take k, of_decide_eq_true hk, List.take_prefix _ _⟩

end Tile.Construction.Prefix.Q6EvenFExclusion



end

-- source: Tile.Construction.Prefix.EvenFLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Prefix.Q6EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Seed.RootedNative (NoStartIn)

namespace FLft

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

theorem ba_left (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b)[i]? = a[i]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos a i h, ByteArray.getElem_append_left h]

theorem ba_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b)[i]? = b[i - a.size]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have h'' : i - a.size < b.size := by omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos b (i - a.size) h'',
    ByteArray.getElem_append_right h]

/-- A pattern that can start neither inside `h` nor inside `x` cannot start inside `h ++ x`
(each start position already disagrees inside its own piece). -/
theorem noStartIn_append {h x pat : String} (hh : NoStartIn h pat) (hx : NoStartIn x pat) :
    NoStartIn (h ++ x) pat := by
  intro q hq
  rw [String.toByteArray_append, ByteArray.size_append] at hq
  rw [String.toByteArray_append, ByteArray.size_append]
  by_cases hlt : q < h.toByteArray.size
  · obtain ⟨k, hk, hqk, hne⟩ := hh q hlt
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_left _ _ _ hqk]
    exact hne
  · obtain ⟨k, hk, hqk, hne⟩ := hx (q - h.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_right _ _ _ (by omega) (by omega)]
    have e : q + k - h.toByteArray.size = q - h.toByteArray.size + k := by omega
    rw [e]
    exact hne

theorem Pre.append {ℓ : String} (h : Pre ℓ) (x : String) : Pre (ℓ ++ x) :=
  ((Stem.lit h).append x).pre

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := Or.inl ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨h, rest, hh, rfl⟩ | ⟨h, rest, hh, rfl⟩
  · exact Or.inl ⟨p, rest ++ x, hp, String.append_assoc ..⟩
  · exact Or.inr (Or.inl ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)
  · exact Or.inr (Or.inr ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)

/-- The state name after a constructor head: one of the three alternatives of `LStem`. -/
theorem lft_state_lstem (h : String) (hh : LHead h) (s : State) :
    LStem (h ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  obtain ⟨hp, h1, h2⟩ := hh
  have good : ∀ x y : String, NoStartIn ("L" ++ x) "LFT1.END.LFT1D" →
      NoStartIn ("L" ++ x) "LFT1D" → LStem (h ++ ("L" ++ x ++ y)) := by
    intro x y hx1 hx2
    refine Or.inl ⟨h ++ ("L" ++ x), y, ⟨?_, noStartIn_append h1 hx1, noStartIn_append h2 hx2⟩,
      by simp only [String.append_assoc]⟩
    rw [← String.append_assoc]
    exact Pre.append hp x
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = m
  cases m with
  | q c =>
    have e : ("LFT1.q" : String) = "L" ++ "FT1.q" := by
        first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
        (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
  | header =>
    have e : ("LFT1.H" : String) = "L" ++ "FT1.H" ++ "" := by
        first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
        (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
  | final key =>
    cases key with
    | D =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      exact Or.inr (Or.inl ⟨h, "", ⟨hp, h1, h2⟩, by
        rw [show ("LFT1.END." ++ "LFT1D" : String) = "LFT1.END.LFT1D" ++
            "" by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp]⟩)
    | T =>
      have e : ("LFT1.END." ++ "LFT1T" : String) = "L" ++ "FT1.END.LFT1T" ++ "" := by
          first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
          (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
    | dormantBad =>
      have e : ("LFT1.END." ++ "dormant-bad" : String) =
          "L" ++ "FT1.END.dormant-bad" ++ "" := by
              first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
          (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)

/-- Some prefix length of the literal gives a separated, rename-stable literal stem. -/
theorem LStem.of_check {s : String}
    (h : (List.range (s.toList.length + 1)).any (fun n =>
      (List.range (n + 1)).any (fun k => decide (SepC ((s.toList.take n).take k))) &&
      decide (NoStartIn (String.ofList (s.toList.take n)) "LFT1.END.LFT1D") &&
      decide (NoStartIn (String.ofList (s.toList.take n)) "LFT1D")) = true) : LStem s := by
  obtain ⟨n, -, hn⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨hk, h1⟩, h2⟩ := hn
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hk
  have hp : Pre (String.ofList (s.toList.take n)) :=
    ⟨(s.toList.take n).take k, of_decide_eq_true hk, by
      rw [String.toList_ofList]; exact List.take_prefix _ _⟩
  have e : s = String.ofList (s.toList.take n) ++ String.ofList (s.toList.drop n) :=
    String.toList_injective (by
      rw [String.toList_append, String.toList_ofList, String.toList_ofList, List.take_append_drop])
  rw [e]
  exact (LStem.lit ⟨hp, h1, h2⟩).append _

/-- The even north constructor head (`L` after `:k` separates from every station head). -/
theorem fixed_head_00 : LHead "c43-r1-north[north17[base,ln[e,e:k" :=
  ⟨by change Pre "c43-r1-north[north17[base,ln[e,e:kL"; (open Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel))), by ((((try simp only [String.reduceAppend]); decide))),
    by ((((try simp only [String.reduceAppend]); decide)))⟩

theorem northPort_lstem_ln : ∀ p s n, LStem (northPortSpell (.ln p s n)) := by
  intro p s n
  cases p
  · dsimp only [northPortSpell, northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
    have hs : LStem ("c43-r1-north[north17[base,ln[e,e:k" ++
        Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) :=
      lft_state_lstem "c43-r1-north[north17[base,ln[e,e:k" fixed_head_00 s
    simpa only [← String.append_assoc, String.reduceAppend] using
      ((((hs.append ",").append (toString n.val)).append "]").append "]]")
  · dsimp only [northPortSpell, northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
    ((
        ((try simp only [↓reduceIte, ← String.append_assoc,
            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             repeat (first
                                 | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                 (by decide +kernel)))
                                 | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                 exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                     (by decide +kernel))))
                                 | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             ((with_reducible_and_instances
                                 refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                          (first
                                                                                                              | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                 | with_reducible_and_instances apply LStem.append))))))

theorem northPort_lstem_lo : ∀ p s n, LStem (northPortSpell (.lo p s n)) := by
  intro p s n
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_bi : ∀ p s, LStem (northPortSpell (.bi p s)) := by
  intro p s
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_cp : ∀ p s, LStem (northPortSpell (.cp p s)) := by
  intro p s
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_branch : ∀ p s b, LStem (northPortSpell (.branch p s b)) := by
  intro p s b
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_q : ∀ p s b, LStem (northPortSpell (.q p s b)) := by
  intro p s b
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_d : ∀ p s b, LStem (northPortSpell (.d p s b)) := by
  intro p s b
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_sa : ∀ p s b, LStem (northPortSpell (.sa p s b)) := by
  intro p s b
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_store : ∀ tr e, LStem (northPortSpell (.store tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_northPath : ∀ tr e, LStem (northPortSpell (.northPath tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_evenJog : ∀ tr e, LStem (northPortSpell (.evenJog tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_evenDrop : ∀ tr e, LStem (northPortSpell (.evenDrop tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_returnPath : ∀ tr e, LStem (northPortSpell (.returnPath tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_bridge : ∀ tr e o, LStem (northPortSpell (.bridge tr e o)) := by
  intro tr e o
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Prefix.Q6EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Prefix.Q6EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                           (first
                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Family.OwnedCore Tile.Construction.Prefix.EvenStationHeads Tile.Construction.Passes.Lift.SpellChars in (exact Tile.Construction.Prefix.Q6EvenFExclusion.stem_of_any (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.Q6EvenFExclusion Tile.Construction.Prefix.Q6EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

/-- Every LIFT_1 north17 station port: parity, then (at either parity) the state name. -/
theorem northPort_lstem_proof (g : NorthPort) : LStem (northPortSpell g) := by
  cases g with
  | ln p s n => exact northPort_lstem_ln p s n
  | lo p s n => exact northPort_lstem_lo p s n
  | bi p s => exact northPort_lstem_bi p s
  | cp p s => exact northPort_lstem_cp p s
  | branch p s b => exact northPort_lstem_branch p s b
  | q p s b => exact northPort_lstem_q p s b
  | d p s b => exact northPort_lstem_d p s b
  | sa p s b => exact northPort_lstem_sa p s b
  | store tr e => exact northPort_lstem_store tr e
  | northPath tr e => exact northPort_lstem_northPath tr e
  | evenJog tr e => exact northPort_lstem_evenJog tr e
  | evenDrop tr e => exact northPort_lstem_evenDrop tr e
  | oddRepair tr e => exact northPort_lstem_oddRepair tr e
  | returnPath tr e => exact northPort_lstem_returnPath tr e
  | bridge tr e o => exact northPort_lstem_bridge tr e o

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLft

end Tile.Construction.Prefix.Q6EvenFExclusion



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.Q6EvenFExclusion in
open Tile.Construction.Prefix.Q6EvenFExclusion.FLft in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Seed.RootedNative (NoStartIn) in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.Construction.Passes.Lift.Lft1Reader in
open Tile.Construction.Passes.Lift.Lft1Store in
open Tile.Construction.Passes.Lift.Lft1Return in
open Tile.Construction.Passes.Lift.Lft1Guide in
open Tile.Construction.Passes.Lift.Lft1Station in
open Tile.Construction.Passes.Lift.Lft1Route in
open Tile.Construction.Passes.Lift.Lft1Shear in
theorem solution :
    ∀ (g : NorthPort),
    LStem (northPortSpell g) :=
  @Tile.Construction.Prefix.Q6EvenFExclusion.FLft.northPort_lstem_proof
end
