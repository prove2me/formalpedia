-- Prove2me | solution 1 for Tile.Construction.Head.EvenFExclusion.FTdm.tdm_stem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:48:54.142614+00:00
-- url     : https://prove2.me/submissions/f0456dc0-614b-4e85-94bc-34dd636547fa

import Definitions.hex_db.hex_44.Def_Tile_Construction_Head_EvenFTdm
import Init.Core
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Coe
import Init.Control.Basic
import Init.Control.Id
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.BasicAux
import Init.Data.Bool
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.Iterators.PostconditionMonad
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Ord.UInt
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.ToString.Name
import Init.Data.Vector.Basic
import Init.Dynamic
import Init.Ext
import Init.Meta.Defs
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.SizeOf
import Init.System.IO
import Init.System.IOError
import Init.System.ST
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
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
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Tdm.PassFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.PassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

namespace Guide

open Tile.Construction.Passes.Tdm.GuideFamily

open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint)

end Guide

open Tile.Construction.Passes.Tdm.StationShear

open Tile.Construction.Passes.Tdm.ForkFamily

open Tile.Construction.Passes.Tdm.RouteShear

theorem component_stock :
    componentFamily.stock =
      ((shearedStationFamily.stock ∪ Guide.family.stock) ∪ forkFamily.stock) ∪
        shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Passes.Tdm.PassFamily



end

-- source: Tile.Construction.Head.EvenFStem
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- A source spelling projection; the target is not replaced by an unrelated literal. -/
theorem evenHead_literal :
    evenHead = "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]" := by
  change
    ("c43-r1-north[north17[base," ++
      ("ln[" ++ "e" ++ "," ++ ("e" ++ ":k" ++ "Q6SER.HEAD") ++ "," ++
        "0" ++ "]")) ++ "]]" =
      "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]"
  rfl

theorem Stem.intro {s : String} (n x y : Nat)
    (hs : (s.toList[n]?).map Char.toNat = some x)
    (hq : (evenHead.toList[n]?).map Char.toNat = some y)
    (hne : x ≠ y) : Stem s := ⟨n, x, y, hs, hq, hne⟩

theorem Stem.lit {s : String} (h : Pre s) : Stem s := h

theorem entry_append (xs ys : List Char) (n x : Nat)
    (h : (xs[n]?).map Char.toNat = some x) :
    ((xs ++ ys)[n]?).map Char.toNat = some x := by
  induction xs generalizing n with
  | nil => simp at h
  | cons c xs ih =>
    cases n with
    | zero => exact h
    | succ n => exact ih n h

/-- A frame suffix, mode suffix, or arbitrary right continuation preserves a witness. -/
theorem Stem.append {s : String} (h : Stem s) (tail : String) : Stem (s ++ tail) := by
  obtain ⟨n, x, y, hs, hq, hne⟩ := h
  refine ⟨n, x, y, ?_, hq, hne⟩
  rw [String.toList_append]
  exact entry_append _ _ n x hs

theorem diffB_witness : ∀ (xs ys : List Char), diffB xs ys = true →
    ∃ n x y : Nat, (xs[n]?).map Char.toNat = some x ∧ (ys[n]?).map Char.toNat = some y ∧ x ≠ y
  | [], _, h => by simp only [diffB, Bool.false_eq_true] at h
  | _ :: _, [], h => by simp only [diffB, Bool.false_eq_true] at h
  | x :: xs, y :: ys, h => by
    simp only [diffB, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact ⟨0, x.toNat, y.toNat, rfl, rfl, fun e => h (Char.toNat_inj.mp e)⟩
    · obtain ⟨n, a, b, h1, h2, h3⟩ := diffB_witness xs ys h
      exact ⟨n + 1, a, b, h1, h2, h3⟩

/-- A literal differing from the target spelling at some position is a stem. -/
theorem Stem.of_diffB {s : String}
    (h : diffB s.toList "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]".toList = true) :
    Stem s := by
  obtain ⟨n, x, y, h1, h2, h3⟩ := diffB_witness _ _ h
  exact ⟨n, x, y, h1, by rw [evenHead_literal]; exact h2, h3⟩

theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc,
    String.append_assoc, String.append_assoc]⟩

end Tile.Construction.Head.EvenFExclusion



end

-- source: Tile.Construction.Head.EvenFTrvDelay
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace SourceRoots

/-- The source DELAY grammar begins with DLY, without a driver-state table check. -/
theorem dly_ssn (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  obtain ⟨v, hv⟩ := s
  cases v with
  | idle phase =>
    refine ⟨"I" ++ toString phase.val, ?_⟩
    show "DLY.I" ++ toString phase.val = _
    simp only [← String.append_assoc, String.reduceAppend]
  | output phase first held seen =>
    refine ⟨"O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen, ?_⟩
    show "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen = _
    simp only [← String.append_assoc, String.reduceAppend]

end SourceRoots

namespace FTrv

section Shared

/-- Every DELAY north17 station port: parity, then the state-name root `DLY.`. -/
theorem dly_north_stem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := SourceRoots.dly_ssn s
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.Control.sourceStateName,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := SourceRoots.dly_ssn c
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple,
        Tile.Construction.Passes.Delay.Control.sourceStateName,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

theorem dly_lo_stem (μ p s) (n : Nat) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := dly_north_stem _ _

theorem tdm_passName_root (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    ∃ r, Tile.Construction.Passes.Tdm.Core.passName j = "T" ++ r :=
  ⟨"DM." ++ toString (j.val + 1), by
    unfold Tile.Construction.Passes.Tdm.Core.passName
    rw [← String.append_assoc, show ("T" ++ "DM." : String) =
        "TDM." by simp only [String.reduceAppend]]⟩

/-- A TDM station label: `north17[base,<family>[<parity>,<parity>:kTDM.…`. -/
theorem tdm_baseLab_stem (μ : Tile.Construction.Passes.Tdm.Core.Mode) (family : String)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (p : Tile.Construction.Passes.Tdm.Core.Parity)
        (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdm.North.baseLab μ family
      (Tile.Construction.Passes.Tdm.Core.parityName p ::
          Tile.Construction.Passes.Tdm.North.stateName j p :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head2 (Tile.Construction.Passes.Tdm.Core.parityName p)
    (Tile.Construction.Passes.Tdm.North.stateName j p) fields
  obtain ⟨t, ht⟩ := tdm_passName_root j
  unfold Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.North.rawLab
      Tile.Construction.Passes.Tdm.Core.modeSpell
  rw [hr]
  apply Stem.append
  cases p
  · have h := (Stem.lit he).append (t ++ r ++ "]" ++ "]]")
    have e : ("[e,e:kT" : String) = "[" ++ ("e" ++ ("," ++ ("e" ++ (":k" ++ "T")))) := by
      simp only [String.reduceAppend]
    simpa only [Tile.Construction.Passes.Tdm.Core.parityName,
        Tile.Construction.Passes.Tdm.North.stateName, ht,
      Bool.false_eq_true, ↓reduceIte, e, String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by
        simp only [String.reduceAppend]
    simpa only [Tile.Construction.Passes.Tdm.Core.parityName,
        Tile.Construction.Passes.Tdm.North.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem tdm_localLab_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  tdm_baseLab_stem μ family j p fields he ho

theorem tdm_transitionLab_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (b : Bool) (family : String)
        (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  tdm_baseLab_stem μ family j p _ he ho

theorem tdm_lo_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (k : Nat) :
        Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) :=
  tdm_localLab_stem j μ p "lo" _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))))))) (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

end Shared

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FTrv

end Tile.Construction.Head.EvenFExclusion



end

-- source: Tile.Construction.Head.EvenFTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

namespace FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

theorem modeSpell_stem {a : String} (h : Stem a) (μ : Mode) : Stem (modeSpell μ a) :=
  h.append _

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) := FTrv.tdm_lo_stem _ _ _ _

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdm.North.sa j μ p b) :=
  FTrv.tdm_localLab_stem _ _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))))))) (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : Stem (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n o) := by
  obtain ⟨t, ht⟩ := FTrv.tdm_passName_root j
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.North.transitionFields, String.intercalate_cons_cons,
      String.intercalate_singleton, Tile.Construction.Passes.Tdm.North.stateName]
     ((
         (simp only [Tile.Construction.Passes.Tdm.Core.parityName, ht, Bool.false_eq_true,
             ↓reduceIte,
             ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    Stem (guidePortSpell j p g) := by
  obtain ⟨t, ht⟩ := FTrv.tdm_passName_root j
  cases g <;> cases p <;> (dsimp only [guidePortSpell]; ((
                                                            (simp only [Tile.Construction.Passes.Tdm.Core.parityName, ht, Bool.false_eq_true,
                                                                ↓reduceIte,
                                                                ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

theorem shearSpelling_stem (c : String) (k : Nat) :
    Stem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  ((repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))

/-- A keyed route label `c43-r1-<family>[…]#TDMj~μ` has a stem as soon as `c43-r1-<family>`
does. -/
theorem routeLabel_stem (j : Pass) (μ : Mode) (family : String)
    (fields : List String) (hf : Pre ("c43-r1-" ++ family)) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j μ family fields) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.routeLabel
      Tile.Construction.Passes.Tdm.RouteFamily.keyed
  apply modeSpell_stem
  exact ((((Stem.lit hf).append _).append _).append _).append _ |>.append _

/-- A keyed route label of the family `edge` stems at its first field. -/
theorem routeLabel_stem1 (j : Pass) (μ : Mode) (family f0 : String)
    (fields : List String) (hf : Pre ("c43-r1-" ++ family ++ "[" ++ f0)) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j μ family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  unfold Tile.Construction.Passes.Tdm.RouteFamily.routeLabel
      Tile.Construction.Passes.Tdm.RouteFamily.keyed
  apply modeSpell_stem
  rw [hr]
  simp only [← String.append_assoc]
  repeat (first | exact Stem.lit hf | apply Stem.append)

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (tailEdge j μ p i) := routeLabel_stem1 _ _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (tailFork j μ p) := routeLabel_stem _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerStart_stem (j : Pass) (μ : Mode) (p : Parity) (f : Bool) :
    Stem (lowerStart j μ p f) := routeLabel_stem _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerEdge_stem (j : Pass) (μ : Mode) (p : Parity) (f : Bool) (i : Nat) :
    Stem (lowerEdge j μ p f i) := routeLabel_stem1 _ _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westIn_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (westIn j μ p) := routeLabel_stem _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (westEdge j μ p i) := routeLabel_stem1 _ _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westArrive_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (westArrive j μ p) := routeLabel_stem _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem upperStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (upperStart j μ p) := routeLabel_stem _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem headEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (headEdge j μ p i) := routeLabel_stem1 _ _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.Core.parityName,
        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
      Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
     ((repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append))))

theorem resetStartFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j μ p) := by
  unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.Core.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
     ((repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append))))

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact FTrv.dly_lo_stem _ _ _ _

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : Stem g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, Stem (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n)) (hg : Stem g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem prefix_ln_e :
    Pre ("c43-r1-north[north17[base," ++ "ln" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,ln[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_ln_o :
    Pre ("c43-r1-north[north17[base," ++ "ln" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,ln[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_bi_e :
    Pre ("c43-r1-north[north17[base," ++ "bi" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,bi[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_bi_o :
    Pre ("c43-r1-north[north17[base," ++ "bi" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,bi[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_cp_e :
    Pre ("c43-r1-north[north17[base," ++ "cp" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,cp[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_cp_o :
    Pre ("c43-r1-north[north17[base," ++ "cp" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,cp[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_branch_e :
    Pre ("c43-r1-north[north17[base," ++ "branch" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,branch[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_branch_o :
    Pre ("c43-r1-north[north17[base," ++ "branch" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,branch[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_q_e :
    Pre ("c43-r1-north[north17[base," ++ "q" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,q[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_q_o :
    Pre ("c43-r1-north[north17[base," ++ "q" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,q[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_d_e :
    Pre ("c43-r1-north[north17[base," ++ "d" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,d[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_d_o :
    Pre ("c43-r1-north[north17[base," ++ "d" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,d[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_store_e :
    Pre ("c43-r1-north[north17[base," ++ "store" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,store[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_store_o :
    Pre ("c43-r1-north[north17[base," ++ "store" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,store[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_np_e :
    Pre ("c43-r1-north[north17[base," ++ "np" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,np[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_np_o :
    Pre ("c43-r1-north[north17[base," ++ "np" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,np[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_even_jog_e :
    Pre ("c43-r1-north[north17[base," ++ "even-jog" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,even-jog[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_even_jog_o :
    Pre ("c43-r1-north[north17[base," ++ "even-jog" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,even-jog[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_even_drop_e :
    Pre ("c43-r1-north[north17[base," ++ "even-drop" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,even-drop[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_even_drop_o :
    Pre ("c43-r1-north[north17[base," ++ "even-drop" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,even-drop[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_odd_repair_e :
    Pre ("c43-r1-north[north17[base," ++ "odd-repair" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,odd-repair[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_odd_repair_o :
    Pre ("c43-r1-north[north17[base," ++ "odd-repair" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,odd-repair[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_return_e :
    Pre ("c43-r1-north[north17[base," ++ "return" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,return[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_return_o :
    Pre ("c43-r1-north[north17[base," ++ "return" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,return[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                                                 first
                                                                                                                     | exact prefix_lo_e
                                                                                                                     | exact prefix_lo_o
                                                                                                                     | exact prefix_ln_e
                                                                                                                     | exact prefix_ln_o
                                                                                                                     | exact prefix_bi_e
                                                                                                                     | exact prefix_bi_o
                                                                                                                     | exact prefix_cp_e
                                                                                                                     | exact prefix_cp_o
                                                                                                                     | exact prefix_branch_e
                                                                                                                     | exact prefix_branch_o
                                                                                                                     | exact prefix_q_e
                                                                                                                     | exact prefix_q_o
                                                                                                                     | exact prefix_d_e
                                                                                                                     | exact prefix_d_o
                                                                                                                     | exact prefix_sa_e
                                                                                                                     | exact prefix_sa_o
                                                                                                                     | exact prefix_store_e
                                                                                                                     | exact prefix_store_o
                                                                                                                     | exact prefix_np_e
                                                                                                                     | exact prefix_np_o
                                                                                                                     | exact prefix_even_jog_e
                                                                                                                     | exact prefix_even_jog_o
                                                                                                                     | exact prefix_even_drop_e
                                                                                                                     | exact prefix_even_drop_o
                                                                                                                     | exact prefix_odd_repair_e
                                                                                                                     | exact prefix_odd_repair_o
                                                                                                                     | exact prefix_return_e
                                                                                                                     | exact prefix_return_o)))
                                                                                     | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                                                      first
                                                                                                                          | exact prefix_lo_e
                                                                                                                          | exact prefix_lo_o
                                                                                                                          | exact prefix_ln_e
                                                                                                                          | exact prefix_ln_o
                                                                                                                          | exact prefix_bi_e
                                                                                                                          | exact prefix_bi_o
                                                                                                                          | exact prefix_cp_e
                                                                                                                          | exact prefix_cp_o
                                                                                                                          | exact prefix_branch_e
                                                                                                                          | exact prefix_branch_o
                                                                                                                          | exact prefix_q_e
                                                                                                                          | exact prefix_q_o
                                                                                                                          | exact prefix_d_e
                                                                                                                          | exact prefix_d_o
                                                                                                                          | exact prefix_sa_e
                                                                                                                          | exact prefix_sa_o
                                                                                                                          | exact prefix_store_e
                                                                                                                          | exact prefix_store_o
                                                                                                                          | exact prefix_np_e
                                                                                                                          | exact prefix_np_o
                                                                                                                          | exact prefix_even_jog_e
                                                                                                                          | exact prefix_even_jog_o
                                                                                                                          | exact prefix_even_drop_e
                                                                                                                          | exact prefix_even_drop_o
                                                                                                                          | exact prefix_odd_repair_e
                                                                                                                          | exact prefix_odd_repair_o
                                                                                                                          | exact prefix_return_e
                                                                                                                          | exact prefix_return_o)))
                                                                                     | exact bridgeLab_stem _ _ _ _ _ _
                                                                                     | exact shearSpelling_stem _ _
                                                                                     | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                                                   first
                                                                                                                       | exact prefix_lo_e
                                                                                                                       | exact prefix_lo_o
                                                                                                                       | exact prefix_ln_e
                                                                                                                       | exact prefix_ln_o
                                                                                                                       | exact prefix_bi_e
                                                                                                                       | exact prefix_bi_o
                                                                                                                       | exact prefix_cp_e
                                                                                                                       | exact prefix_cp_o
                                                                                                                       | exact prefix_branch_e
                                                                                                                       | exact prefix_branch_o
                                                                                                                       | exact prefix_q_e
                                                                                                                       | exact prefix_q_o
                                                                                                                       | exact prefix_d_e
                                                                                                                       | exact prefix_d_o
                                                                                                                       | exact prefix_sa_e
                                                                                                                       | exact prefix_sa_o
                                                                                                                       | exact prefix_store_e
                                                                                                                       | exact prefix_store_o
                                                                                                                       | exact prefix_np_e
                                                                                                                       | exact prefix_np_o
                                                                                                                       | exact prefix_even_jog_e
                                                                                                                       | exact prefix_even_jog_o
                                                                                                                       | exact prefix_even_drop_e
                                                                                                                       | exact prefix_even_drop_o
                                                                                                                       | exact prefix_odd_repair_e
                                                                                                                       | exact prefix_odd_repair_o
                                                                                                                       | exact prefix_return_e
                                                                                                                       | exact prefix_return_o)))
                                                                                       | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                                                        first
                                                                                                                            | exact prefix_lo_e
                                                                                                                            | exact prefix_lo_o
                                                                                                                            | exact prefix_ln_e
                                                                                                                            | exact prefix_ln_o
                                                                                                                            | exact prefix_bi_e
                                                                                                                            | exact prefix_bi_o
                                                                                                                            | exact prefix_cp_e
                                                                                                                            | exact prefix_cp_o
                                                                                                                            | exact prefix_branch_e
                                                                                                                            | exact prefix_branch_o
                                                                                                                            | exact prefix_q_e
                                                                                                                            | exact prefix_q_o
                                                                                                                            | exact prefix_d_e
                                                                                                                            | exact prefix_d_o
                                                                                                                            | exact prefix_sa_e
                                                                                                                            | exact prefix_sa_o
                                                                                                                            | exact prefix_store_e
                                                                                                                            | exact prefix_store_o
                                                                                                                            | exact prefix_np_e
                                                                                                                            | exact prefix_np_o
                                                                                                                            | exact prefix_even_jog_e
                                                                                                                            | exact prefix_even_jog_o
                                                                                                                            | exact prefix_even_drop_e
                                                                                                                            | exact prefix_even_drop_o
                                                                                                                            | exact prefix_odd_repair_e
                                                                                                                            | exact prefix_odd_repair_o
                                                                                                                            | exact prefix_return_e
                                                                                                                            | exact prefix_return_o)))
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ((
          repeat (with_reducible first
              | exact MovesStem.nil
              | apply MovesStem.cons
              | apply MovesStem.append
              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                     repeat (with_reducible first
                         | assumption
                         | apply ite_stem
                         | apply withFace_none_stem
                         | apply withFace_some_stem
                         | apply tile2_stem
                         | apply tile3_stem
                         | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                               with_reducible first
                       | exact lo_stem _ _ _ _
                       | exact sa_stem _ _ _ _
                       | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                   first
                                                       | exact prefix_lo_e
                                                       | exact prefix_lo_o
                                                       | exact prefix_ln_e
                                                       | exact prefix_ln_o
                                                       | exact prefix_bi_e
                                                       | exact prefix_bi_o
                                                       | exact prefix_cp_e
                                                       | exact prefix_cp_o
                                                       | exact prefix_branch_e
                                                       | exact prefix_branch_o
                                                       | exact prefix_q_e
                                                       | exact prefix_q_o
                                                       | exact prefix_d_e
                                                       | exact prefix_d_o
                                                       | exact prefix_sa_e
                                                       | exact prefix_sa_o
                                                       | exact prefix_store_e
                                                       | exact prefix_store_o
                                                       | exact prefix_np_e
                                                       | exact prefix_np_o
                                                       | exact prefix_even_jog_e
                                                       | exact prefix_even_jog_o
                                                       | exact prefix_even_drop_e
                                                       | exact prefix_even_drop_o
                                                       | exact prefix_odd_repair_e
                                                       | exact prefix_odd_repair_o
                                                       | exact prefix_return_e
                                                       | exact prefix_return_o)))
                       | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                        first
                                                            | exact prefix_lo_e
                                                            | exact prefix_lo_o
                                                            | exact prefix_ln_e
                                                            | exact prefix_ln_o
                                                            | exact prefix_bi_e
                                                            | exact prefix_bi_o
                                                            | exact prefix_cp_e
                                                            | exact prefix_cp_o
                                                            | exact prefix_branch_e
                                                            | exact prefix_branch_o
                                                            | exact prefix_q_e
                                                            | exact prefix_q_o
                                                            | exact prefix_d_e
                                                            | exact prefix_d_o
                                                            | exact prefix_sa_e
                                                            | exact prefix_sa_o
                                                            | exact prefix_store_e
                                                            | exact prefix_store_o
                                                            | exact prefix_np_e
                                                            | exact prefix_np_o
                                                            | exact prefix_even_jog_e
                                                            | exact prefix_even_jog_o
                                                            | exact prefix_even_drop_e
                                                            | exact prefix_even_drop_o
                                                            | exact prefix_odd_repair_e
                                                            | exact prefix_odd_repair_o
                                                            | exact prefix_return_e
                                                            | exact prefix_return_o)))
                       | exact bridgeLab_stem _ _ _ _ _ _
                       | exact shearSpelling_stem _ _
                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
    · dsimp only; ((
                      repeat (with_reducible first
                          | assumption
                          | apply ite_stem
                          | apply withFace_none_stem
                          | apply withFace_some_stem
                          | apply tile2_stem
                          | apply tile3_stem
                          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                with_reducible first
                        | exact lo_stem _ _ _ _
                        | exact sa_stem _ _ _ _
                        | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                    first
                                                        | exact prefix_lo_e
                                                        | exact prefix_lo_o
                                                        | exact prefix_ln_e
                                                        | exact prefix_ln_o
                                                        | exact prefix_bi_e
                                                        | exact prefix_bi_o
                                                        | exact prefix_cp_e
                                                        | exact prefix_cp_o
                                                        | exact prefix_branch_e
                                                        | exact prefix_branch_o
                                                        | exact prefix_q_e
                                                        | exact prefix_q_o
                                                        | exact prefix_d_e
                                                        | exact prefix_d_o
                                                        | exact prefix_sa_e
                                                        | exact prefix_sa_o
                                                        | exact prefix_store_e
                                                        | exact prefix_store_o
                                                        | exact prefix_np_e
                                                        | exact prefix_np_o
                                                        | exact prefix_even_jog_e
                                                        | exact prefix_even_jog_o
                                                        | exact prefix_even_drop_e
                                                        | exact prefix_even_drop_o
                                                        | exact prefix_odd_repair_e
                                                        | exact prefix_odd_repair_o
                                                        | exact prefix_return_e
                                                        | exact prefix_return_o)))
                        | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                         first
                                                             | exact prefix_lo_e
                                                             | exact prefix_lo_o
                                                             | exact prefix_ln_e
                                                             | exact prefix_ln_o
                                                             | exact prefix_bi_e
                                                             | exact prefix_bi_o
                                                             | exact prefix_cp_e
                                                             | exact prefix_cp_o
                                                             | exact prefix_branch_e
                                                             | exact prefix_branch_o
                                                             | exact prefix_q_e
                                                             | exact prefix_q_o
                                                             | exact prefix_d_e
                                                             | exact prefix_d_o
                                                             | exact prefix_sa_e
                                                             | exact prefix_sa_o
                                                             | exact prefix_store_e
                                                             | exact prefix_store_o
                                                             | exact prefix_np_e
                                                             | exact prefix_np_o
                                                             | exact prefix_even_jog_e
                                                             | exact prefix_even_jog_o
                                                             | exact prefix_even_drop_e
                                                             | exact prefix_even_drop_o
                                                             | exact prefix_odd_repair_e
                                                             | exact prefix_odd_repair_o
                                                             | exact prefix_return_e
                                                             | exact prefix_return_o)))
                        | exact bridgeLab_stem _ _ _ _ _ _
                        | exact shearSpelling_stem _ _
                        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                                                   first
                                                                                                                       | exact prefix_lo_e
                                                                                                                       | exact prefix_lo_o
                                                                                                                       | exact prefix_ln_e
                                                                                                                       | exact prefix_ln_o
                                                                                                                       | exact prefix_bi_e
                                                                                                                       | exact prefix_bi_o
                                                                                                                       | exact prefix_cp_e
                                                                                                                       | exact prefix_cp_o
                                                                                                                       | exact prefix_branch_e
                                                                                                                       | exact prefix_branch_o
                                                                                                                       | exact prefix_q_e
                                                                                                                       | exact prefix_q_o
                                                                                                                       | exact prefix_d_e
                                                                                                                       | exact prefix_d_o
                                                                                                                       | exact prefix_sa_e
                                                                                                                       | exact prefix_sa_o
                                                                                                                       | exact prefix_store_e
                                                                                                                       | exact prefix_store_o
                                                                                                                       | exact prefix_np_e
                                                                                                                       | exact prefix_np_o
                                                                                                                       | exact prefix_even_jog_e
                                                                                                                       | exact prefix_even_jog_o
                                                                                                                       | exact prefix_even_drop_e
                                                                                                                       | exact prefix_even_drop_o
                                                                                                                       | exact prefix_odd_repair_e
                                                                                                                       | exact prefix_odd_repair_o
                                                                                                                       | exact prefix_return_e
                                                                                                                       | exact prefix_return_o)))
                                                                                       | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                                                        first
                                                                                                                            | exact prefix_lo_e
                                                                                                                            | exact prefix_lo_o
                                                                                                                            | exact prefix_ln_e
                                                                                                                            | exact prefix_ln_o
                                                                                                                            | exact prefix_bi_e
                                                                                                                            | exact prefix_bi_o
                                                                                                                            | exact prefix_cp_e
                                                                                                                            | exact prefix_cp_o
                                                                                                                            | exact prefix_branch_e
                                                                                                                            | exact prefix_branch_o
                                                                                                                            | exact prefix_q_e
                                                                                                                            | exact prefix_q_o
                                                                                                                            | exact prefix_d_e
                                                                                                                            | exact prefix_d_o
                                                                                                                            | exact prefix_sa_e
                                                                                                                            | exact prefix_sa_o
                                                                                                                            | exact prefix_store_e
                                                                                                                            | exact prefix_store_o
                                                                                                                            | exact prefix_np_e
                                                                                                                            | exact prefix_np_o
                                                                                                                            | exact prefix_even_jog_e
                                                                                                                            | exact prefix_even_jog_o
                                                                                                                            | exact prefix_even_drop_e
                                                                                                                            | exact prefix_even_drop_o
                                                                                                                            | exact prefix_odd_repair_e
                                                                                                                            | exact prefix_odd_repair_o
                                                                                                                            | exact prefix_return_e
                                                                                                                            | exact prefix_return_o)))
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · ((
        with_reducible first
            | exact lo_stem _ _ _ _
            | exact sa_stem _ _ _ _
            | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                        first
                                            | exact prefix_lo_e
                                            | exact prefix_lo_o
                                            | exact prefix_ln_e
                                            | exact prefix_ln_o
                                            | exact prefix_bi_e
                                            | exact prefix_bi_o
                                            | exact prefix_cp_e
                                            | exact prefix_cp_o
                                            | exact prefix_branch_e
                                            | exact prefix_branch_o
                                            | exact prefix_q_e
                                            | exact prefix_q_o
                                            | exact prefix_d_e
                                            | exact prefix_d_o
                                            | exact prefix_sa_e
                                            | exact prefix_sa_o
                                            | exact prefix_store_e
                                            | exact prefix_store_o
                                            | exact prefix_np_e
                                            | exact prefix_np_o
                                            | exact prefix_even_jog_e
                                            | exact prefix_even_jog_o
                                            | exact prefix_even_drop_e
                                            | exact prefix_even_drop_o
                                            | exact prefix_odd_repair_e
                                            | exact prefix_odd_repair_o
                                            | exact prefix_return_e
                                            | exact prefix_return_o)))
            | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                             first
                                                 | exact prefix_lo_e
                                                 | exact prefix_lo_o
                                                 | exact prefix_ln_e
                                                 | exact prefix_ln_o
                                                 | exact prefix_bi_e
                                                 | exact prefix_bi_o
                                                 | exact prefix_cp_e
                                                 | exact prefix_cp_o
                                                 | exact prefix_branch_e
                                                 | exact prefix_branch_o
                                                 | exact prefix_q_e
                                                 | exact prefix_q_o
                                                 | exact prefix_d_e
                                                 | exact prefix_d_o
                                                 | exact prefix_sa_e
                                                 | exact prefix_sa_o
                                                 | exact prefix_store_e
                                                 | exact prefix_store_o
                                                 | exact prefix_np_e
                                                 | exact prefix_np_o
                                                 | exact prefix_even_jog_e
                                                 | exact prefix_even_jog_o
                                                 | exact prefix_even_drop_e
                                                 | exact prefix_even_drop_o
                                                 | exact prefix_odd_repair_e
                                                 | exact prefix_odd_repair_o
                                                 | exact prefix_return_e
                                                 | exact prefix_return_o)))
            | exact bridgeLab_stem _ _ _ _ _ _
            | exact shearSpelling_stem _ _
            | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))
  · split <;> ((
                  with_reducible first
                      | exact lo_stem _ _ _ _
                      | exact sa_stem _ _ _ _
                      | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                  first
                                                      | exact prefix_lo_e
                                                      | exact prefix_lo_o
                                                      | exact prefix_ln_e
                                                      | exact prefix_ln_o
                                                      | exact prefix_bi_e
                                                      | exact prefix_bi_o
                                                      | exact prefix_cp_e
                                                      | exact prefix_cp_o
                                                      | exact prefix_branch_e
                                                      | exact prefix_branch_o
                                                      | exact prefix_q_e
                                                      | exact prefix_q_o
                                                      | exact prefix_d_e
                                                      | exact prefix_d_o
                                                      | exact prefix_sa_e
                                                      | exact prefix_sa_o
                                                      | exact prefix_store_e
                                                      | exact prefix_store_o
                                                      | exact prefix_np_e
                                                      | exact prefix_np_o
                                                      | exact prefix_even_jog_e
                                                      | exact prefix_even_jog_o
                                                      | exact prefix_even_drop_e
                                                      | exact prefix_even_drop_o
                                                      | exact prefix_odd_repair_e
                                                      | exact prefix_odd_repair_o
                                                      | exact prefix_return_e
                                                      | exact prefix_return_o)))
                      | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                       first
                                                           | exact prefix_lo_e
                                                           | exact prefix_lo_o
                                                           | exact prefix_ln_e
                                                           | exact prefix_ln_o
                                                           | exact prefix_bi_e
                                                           | exact prefix_bi_o
                                                           | exact prefix_cp_e
                                                           | exact prefix_cp_o
                                                           | exact prefix_branch_e
                                                           | exact prefix_branch_o
                                                           | exact prefix_q_e
                                                           | exact prefix_q_o
                                                           | exact prefix_d_e
                                                           | exact prefix_d_o
                                                           | exact prefix_sa_e
                                                           | exact prefix_sa_o
                                                           | exact prefix_store_e
                                                           | exact prefix_store_o
                                                           | exact prefix_np_e
                                                           | exact prefix_np_o
                                                           | exact prefix_even_jog_e
                                                           | exact prefix_even_jog_o
                                                           | exact prefix_even_drop_e
                                                           | exact prefix_even_drop_o
                                                           | exact prefix_odd_repair_e
                                                           | exact prefix_odd_repair_o
                                                           | exact prefix_return_e
                                                           | exact prefix_return_o)))
                      | exact bridgeLab_stem _ _ _ _ _ _
                      | exact shearSpelling_stem _ _
                      | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                                                 first
                                                                                                                     | exact prefix_lo_e
                                                                                                                     | exact prefix_lo_o
                                                                                                                     | exact prefix_ln_e
                                                                                                                     | exact prefix_ln_o
                                                                                                                     | exact prefix_bi_e
                                                                                                                     | exact prefix_bi_o
                                                                                                                     | exact prefix_cp_e
                                                                                                                     | exact prefix_cp_o
                                                                                                                     | exact prefix_branch_e
                                                                                                                     | exact prefix_branch_o
                                                                                                                     | exact prefix_q_e
                                                                                                                     | exact prefix_q_o
                                                                                                                     | exact prefix_d_e
                                                                                                                     | exact prefix_d_o
                                                                                                                     | exact prefix_sa_e
                                                                                                                     | exact prefix_sa_o
                                                                                                                     | exact prefix_store_e
                                                                                                                     | exact prefix_store_o
                                                                                                                     | exact prefix_np_e
                                                                                                                     | exact prefix_np_o
                                                                                                                     | exact prefix_even_jog_e
                                                                                                                     | exact prefix_even_jog_o
                                                                                                                     | exact prefix_even_drop_e
                                                                                                                     | exact prefix_even_drop_o
                                                                                                                     | exact prefix_odd_repair_e
                                                                                                                     | exact prefix_odd_repair_o
                                                                                                                     | exact prefix_return_e
                                                                                                                     | exact prefix_return_o)))
                                                                                     | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                                                      first
                                                                                                                          | exact prefix_lo_e
                                                                                                                          | exact prefix_lo_o
                                                                                                                          | exact prefix_ln_e
                                                                                                                          | exact prefix_ln_o
                                                                                                                          | exact prefix_bi_e
                                                                                                                          | exact prefix_bi_o
                                                                                                                          | exact prefix_cp_e
                                                                                                                          | exact prefix_cp_o
                                                                                                                          | exact prefix_branch_e
                                                                                                                          | exact prefix_branch_o
                                                                                                                          | exact prefix_q_e
                                                                                                                          | exact prefix_q_o
                                                                                                                          | exact prefix_d_e
                                                                                                                          | exact prefix_d_o
                                                                                                                          | exact prefix_sa_e
                                                                                                                          | exact prefix_sa_o
                                                                                                                          | exact prefix_store_e
                                                                                                                          | exact prefix_store_o
                                                                                                                          | exact prefix_np_e
                                                                                                                          | exact prefix_np_o
                                                                                                                          | exact prefix_even_jog_e
                                                                                                                          | exact prefix_even_jog_o
                                                                                                                          | exact prefix_even_drop_e
                                                                                                                          | exact prefix_even_drop_o
                                                                                                                          | exact prefix_odd_repair_e
                                                                                                                          | exact prefix_odd_repair_o
                                                                                                                          | exact prefix_return_e
                                                                                                                          | exact prefix_return_o)))
                                                                                     | exact bridgeLab_stem _ _ _ _ _ _
                                                                                     | exact shearSpelling_stem _ _
                                                                                     | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                    first
                                        | exact prefix_lo_e
                                        | exact prefix_lo_o
                                        | exact prefix_ln_e
                                        | exact prefix_ln_o
                                        | exact prefix_bi_e
                                        | exact prefix_bi_o
                                        | exact prefix_cp_e
                                        | exact prefix_cp_o
                                        | exact prefix_branch_e
                                        | exact prefix_branch_o
                                        | exact prefix_q_e
                                        | exact prefix_q_o
                                        | exact prefix_d_e
                                        | exact prefix_d_o
                                        | exact prefix_sa_e
                                        | exact prefix_sa_o
                                        | exact prefix_store_e
                                        | exact prefix_store_o
                                        | exact prefix_np_e
                                        | exact prefix_np_o
                                        | exact prefix_even_jog_e
                                        | exact prefix_even_jog_o
                                        | exact prefix_even_drop_e
                                        | exact prefix_even_drop_o
                                        | exact prefix_odd_repair_e
                                        | exact prefix_odd_repair_o
                                        | exact prefix_return_e
                                        | exact prefix_return_o)))
        | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                         first
                                             | exact prefix_lo_e
                                             | exact prefix_lo_o
                                             | exact prefix_ln_e
                                             | exact prefix_ln_o
                                             | exact prefix_bi_e
                                             | exact prefix_bi_o
                                             | exact prefix_cp_e
                                             | exact prefix_cp_o
                                             | exact prefix_branch_e
                                             | exact prefix_branch_o
                                             | exact prefix_q_e
                                             | exact prefix_q_o
                                             | exact prefix_d_e
                                             | exact prefix_d_o
                                             | exact prefix_sa_e
                                             | exact prefix_sa_o
                                             | exact prefix_store_e
                                             | exact prefix_store_o
                                             | exact prefix_np_e
                                             | exact prefix_np_o
                                             | exact prefix_even_jog_e
                                             | exact prefix_even_jog_o
                                             | exact prefix_even_drop_e
                                             | exact prefix_even_drop_o
                                             | exact prefix_odd_repair_e
                                             | exact prefix_odd_repair_o
                                             | exact prefix_return_e
                                             | exact prefix_return_o)))
        | exact bridgeLab_stem _ _ _ _ _ _
        | exact shearSpelling_stem _ _
        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; ((
                       repeat (with_reducible first
                           | assumption
                           | apply ite_stem
                           | apply withFace_none_stem
                           | apply withFace_some_stem
                           | apply tile2_stem
                           | apply tile3_stem
                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                 with_reducible first
                         | exact lo_stem _ _ _ _
                         | exact sa_stem _ _ _ _
                         | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                     first
                                                         | exact prefix_lo_e
                                                         | exact prefix_lo_o
                                                         | exact prefix_ln_e
                                                         | exact prefix_ln_o
                                                         | exact prefix_bi_e
                                                         | exact prefix_bi_o
                                                         | exact prefix_cp_e
                                                         | exact prefix_cp_o
                                                         | exact prefix_branch_e
                                                         | exact prefix_branch_o
                                                         | exact prefix_q_e
                                                         | exact prefix_q_o
                                                         | exact prefix_d_e
                                                         | exact prefix_d_o
                                                         | exact prefix_sa_e
                                                         | exact prefix_sa_o
                                                         | exact prefix_store_e
                                                         | exact prefix_store_o
                                                         | exact prefix_np_e
                                                         | exact prefix_np_o
                                                         | exact prefix_even_jog_e
                                                         | exact prefix_even_jog_o
                                                         | exact prefix_even_drop_e
                                                         | exact prefix_even_drop_o
                                                         | exact prefix_odd_repair_e
                                                         | exact prefix_odd_repair_o
                                                         | exact prefix_return_e
                                                         | exact prefix_return_o)))
                         | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                          first
                                                              | exact prefix_lo_e
                                                              | exact prefix_lo_o
                                                              | exact prefix_ln_e
                                                              | exact prefix_ln_o
                                                              | exact prefix_bi_e
                                                              | exact prefix_bi_o
                                                              | exact prefix_cp_e
                                                              | exact prefix_cp_o
                                                              | exact prefix_branch_e
                                                              | exact prefix_branch_o
                                                              | exact prefix_q_e
                                                              | exact prefix_q_o
                                                              | exact prefix_d_e
                                                              | exact prefix_d_o
                                                              | exact prefix_sa_e
                                                              | exact prefix_sa_o
                                                              | exact prefix_store_e
                                                              | exact prefix_store_o
                                                              | exact prefix_np_e
                                                              | exact prefix_np_o
                                                              | exact prefix_even_jog_e
                                                              | exact prefix_even_jog_o
                                                              | exact prefix_even_drop_e
                                                              | exact prefix_even_drop_o
                                                              | exact prefix_odd_repair_e
                                                              | exact prefix_odd_repair_o
                                                              | exact prefix_return_e
                                                              | exact prefix_return_o)))
                         | exact bridgeLab_stem _ _ _ _ _ _
                         | exact shearSpelling_stem _ _
                         | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | (apply FTrv.tdm_localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                    first
                                        | exact prefix_lo_e
                                        | exact prefix_lo_o
                                        | exact prefix_ln_e
                                        | exact prefix_ln_o
                                        | exact prefix_bi_e
                                        | exact prefix_bi_o
                                        | exact prefix_cp_e
                                        | exact prefix_cp_o
                                        | exact prefix_branch_e
                                        | exact prefix_branch_o
                                        | exact prefix_q_e
                                        | exact prefix_q_o
                                        | exact prefix_d_e
                                        | exact prefix_d_o
                                        | exact prefix_sa_e
                                        | exact prefix_sa_o
                                        | exact prefix_store_e
                                        | exact prefix_store_o
                                        | exact prefix_np_e
                                        | exact prefix_np_o
                                        | exact prefix_even_jog_e
                                        | exact prefix_even_jog_o
                                        | exact prefix_even_drop_e
                                        | exact prefix_even_drop_o
                                        | exact prefix_odd_repair_e
                                        | exact prefix_odd_repair_o
                                        | exact prefix_return_e
                                        | exact prefix_return_o)))
        | (apply FTrv.tdm_transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdm Tile.Construction.Head.EvenFExclusion.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                         first
                                             | exact prefix_lo_e
                                             | exact prefix_lo_o
                                             | exact prefix_ln_e
                                             | exact prefix_ln_o
                                             | exact prefix_bi_e
                                             | exact prefix_bi_o
                                             | exact prefix_cp_e
                                             | exact prefix_cp_o
                                             | exact prefix_branch_e
                                             | exact prefix_branch_o
                                             | exact prefix_q_e
                                             | exact prefix_q_o
                                             | exact prefix_d_e
                                             | exact prefix_d_o
                                             | exact prefix_sa_e
                                             | exact prefix_sa_o
                                             | exact prefix_store_e
                                             | exact prefix_store_o
                                             | exact prefix_np_e
                                             | exact prefix_np_o
                                             | exact prefix_even_jog_e
                                             | exact prefix_even_jog_o
                                             | exact prefix_even_drop_e
                                             | exact prefix_even_drop_o
                                             | exact prefix_odd_repair_e
                                             | exact prefix_odd_repair_o
                                             | exact prefix_return_e
                                             | exact prefix_return_o)))
        | exact bridgeLab_stem _ _ _ _ _ _
        | exact shearSpelling_stem _ _
        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · exact resetStartFork_stem _ _ _

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_stem _ _ _
                                       | exact nextLaunch_stem _ _ _
                                       | exact shearSpelling_stem _ _
                                       | exact tailEdge_stem _ _ _ _
                                       | exact tailFork_stem _ _ _
                                       | exact lowerStart_stem _ _ _ _
                                       | exact lowerEdge_stem _ _ _ _ _
                                       | exact westIn_stem _ _ _
                                       | exact westEdge_stem _ _ _ _
                                       | exact westArrive_stem _ _ _
                                       | exact upperStart_stem _ _ _
                                       | exact headEdge_stem _ _ _ _)) | ((
                                                     with_reducible first
                                                         | exact resetStart_stem _ _ _
                                                         | exact nextLaunch_stem _ _ _
                                                         | exact shearSpelling_stem _ _
                                                         | exact tailEdge_stem _ _ _ _
                                                         | exact tailFork_stem _ _ _
                                                         | exact lowerStart_stem _ _ _ _
                                                         | exact lowerEdge_stem _ _ _ _ _
                                                         | exact westIn_stem _ _ _
                                                         | exact westEdge_stem _ _ _ _
                                                         | exact westArrive_stem _ _ _
                                                         | exact upperStart_stem _ _ _
                                                         | exact headEdge_stem _ _ _ _))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_stem _ _ _
                                             | exact nextLaunch_stem _ _ _
                                             | exact shearSpelling_stem _ _
                                             | exact tailEdge_stem _ _ _ _
                                             | exact tailFork_stem _ _ _
                                             | exact lowerStart_stem _ _ _ _
                                             | exact lowerEdge_stem _ _ _ _ _
                                             | exact westIn_stem _ _ _
                                             | exact westEdge_stem _ _ _ _
                                             | exact westArrive_stem _ _ _
                                             | exact upperStart_stem _ _ _
                                             | exact headEdge_stem _ _ _ _))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_stem _ _ _
                                       | exact nextLaunch_stem _ _ _
                                       | exact shearSpelling_stem _ _
                                       | exact tailEdge_stem _ _ _ _
                                       | exact tailFork_stem _ _ _
                                       | exact lowerStart_stem _ _ _ _
                                       | exact lowerEdge_stem _ _ _ _ _
                                       | exact westIn_stem _ _ _
                                       | exact westEdge_stem _ _ _ _
                                       | exact westArrive_stem _ _ _
                                       | exact upperStart_stem _ _ _
                                       | exact headEdge_stem _ _ _ _)) | ((
                                                     with_reducible first
                                                         | exact resetStart_stem _ _ _
                                                         | exact nextLaunch_stem _ _ _
                                                         | exact shearSpelling_stem _ _
                                                         | exact tailEdge_stem _ _ _ _
                                                         | exact tailFork_stem _ _ _
                                                         | exact lowerStart_stem _ _ _ _
                                                         | exact lowerEdge_stem _ _ _ _ _
                                                         | exact westIn_stem _ _ _
                                                         | exact westEdge_stem _ _ _ _
                                                         | exact westArrive_stem _ _ _
                                                         | exact upperStart_stem _ _ _
                                                         | exact headEdge_stem _ _ _ _))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_stem _ _ _
                                       | exact nextLaunch_stem _ _ _
                                       | exact shearSpelling_stem _ _
                                       | exact tailEdge_stem _ _ _ _
                                       | exact tailFork_stem _ _ _
                                       | exact lowerStart_stem _ _ _ _
                                       | exact lowerEdge_stem _ _ _ _ _
                                       | exact westIn_stem _ _ _
                                       | exact westEdge_stem _ _ _ _
                                       | exact westArrive_stem _ _ _
                                       | exact upperStart_stem _ _ _
                                       | exact headEdge_stem _ _ _ _)) | ((
                                                     with_reducible first
                                                         | exact resetStart_stem _ _ _
                                                         | exact nextLaunch_stem _ _ _
                                                         | exact shearSpelling_stem _ _
                                                         | exact tailEdge_stem _ _ _ _
                                                         | exact tailFork_stem _ _ _
                                                         | exact lowerStart_stem _ _ _ _
                                                         | exact lowerEdge_stem _ _ _ _ _
                                                         | exact westIn_stem _ _ _
                                                         | exact westEdge_stem _ _ _ _
                                                         | exact westArrive_stem _ _ _
                                                         | exact upperStart_stem _ _ _
                                                         | exact headEdge_stem _ _ _ _))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_stem _ _ _
                                             | exact nextLaunch_stem _ _ _
                                             | exact shearSpelling_stem _ _
                                             | exact tailEdge_stem _ _ _ _
                                             | exact tailFork_stem _ _ _
                                             | exact lowerStart_stem _ _ _ _
                                             | exact lowerEdge_stem _ _ _ _ _
                                             | exact westIn_stem _ _ _
                                             | exact westEdge_stem _ _ _ _
                                             | exact westArrive_stem _ _ _
                                             | exact upperStart_stem _ _ _
                                             | exact headEdge_stem _ _ _ _))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_stem _ _ _
                                             | exact nextLaunch_stem _ _ _
                                             | exact shearSpelling_stem _ _
                                             | exact tailEdge_stem _ _ _ _
                                             | exact tailFork_stem _ _ _
                                             | exact lowerStart_stem _ _ _ _
                                             | exact lowerEdge_stem _ _ _ _ _
                                             | exact westIn_stem _ _ _
                                             | exact westEdge_stem _ _ _ _
                                             | exact westArrive_stem _ _ _
                                             | exact upperStart_stem _ _ _
                                             | exact headEdge_stem _ _ _ _))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_stem _ _ _
                                       | exact nextLaunch_stem _ _ _
                                       | exact shearSpelling_stem _ _
                                       | exact tailEdge_stem _ _ _ _
                                       | exact tailFork_stem _ _ _
                                       | exact lowerStart_stem _ _ _ _
                                       | exact lowerEdge_stem _ _ _ _ _
                                       | exact westIn_stem _ _ _
                                       | exact westEdge_stem _ _ _ _
                                       | exact westArrive_stem _ _ _
                                       | exact upperStart_stem _ _ _
                                       | exact headEdge_stem _ _ _ _)) | ((
                                                     with_reducible first
                                                         | exact resetStart_stem _ _ _
                                                         | exact nextLaunch_stem _ _ _
                                                         | exact shearSpelling_stem _ _
                                                         | exact tailEdge_stem _ _ _ _
                                                         | exact tailFork_stem _ _ _
                                                         | exact lowerStart_stem _ _ _ _
                                                         | exact lowerEdge_stem _ _ _ _ _
                                                         | exact westIn_stem _ _ _
                                                         | exact westEdge_stem _ _ _ _
                                                         | exact westArrive_stem _ _ _
                                                         | exact upperStart_stem _ _ _
                                                         | exact headEdge_stem _ _ _ _))

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
/-- **TDM component stems.** Every nonblank face label of every generator of
the TDM component family (sheared stations and their bridges, guide, fork,
sheared keyed return route) begins with a separating literal stem.  Proof:
case on the four subfamilies of `component_stock` and on each tile
constructor; every label constructor begins with a `c43-r1-north[…`,
`c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…`
literal. -/
theorem tdm_stem_proof :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

end FTdm

end Tile.Construction.Head.EvenFExclusion



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Head in
open Tile.Construction.Head.EvenFExclusion in
open Tile.Construction.Head.EvenFExclusion.FTdm in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core in
theorem solution :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) :=
  @Tile.Construction.Head.EvenFExclusion.FTdm.tdm_stem_proof
end
