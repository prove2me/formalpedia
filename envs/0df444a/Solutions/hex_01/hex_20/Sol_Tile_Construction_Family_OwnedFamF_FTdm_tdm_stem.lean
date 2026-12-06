-- Prove2me | solution 1 for Tile.Construction.Family.OwnedFamF.FTdm.tdm_stem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T01:11:44.905069+00:00
-- url     : https://prove2.me/submissions/ac916305-73e7-4f70-97f0-7055de41ae61

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_1f.hex_48.Def_Tile_Construction_Passes_Delay_StemClash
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
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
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
import Init.Data.Ord.Basic
import Init.Data.Ord.String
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
import Init.Data.Vector.Basic
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic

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

-- source: Tile.Construction.Family.AlphabetPresenter
section

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel NoStartIn)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft)

end CBP

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

section Lo

/-- Every DELAY state name begins with `DLY.`. -/
theorem dly_ssn (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  obtain ⟨v, hv⟩ := s
  cases v with
  | idle phase =>
    refine ⟨"I" ++ toString phase.val, ?_⟩
    show "DLY.I" ++ toString phase.val = _
    rw [← String.append_assoc, show ("DLY." ++ "I" : String) = "DLY.I" by decide]
  | output phase first held seen =>
    refine ⟨"O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen, ?_⟩
    show "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen = _
    simp only [String.append_assoc]
    rw [show ("DLY.O" : String) = "DLY." ++ "O" by decide, String.append_assoc]

end Lo

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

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

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end NP

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Seed.RootedNative (seedClosure)

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end Z10BT

end Tile.Construction.Family.AlphabetPresenter



end

-- source: Tile.Construction.Passes.Delay.StemClash
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StemClash

open Tile.Construction.Family.OwnedCore

/-- A clash survives any extension of both sides. -/
theorem clash_ext :
    ∀ {a b a' b' : List Char}, Clash a b = true → a <+: a' → b <+: b' → ¬ a' <+: b'
  | [], _, _, _, h, _, _ => by simp [Clash] at h
  | _ :: _, [], _, _, h, _, _ => by simp [Clash] at h
  | x :: xs, y :: ys, a', b', h, ⟨ra, ha⟩, ⟨rb, hb⟩ => by
    subst ha; subst hb
    rintro ⟨r, hr⟩
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hr
    obtain ⟨hxy, hr⟩ := hr
    simp only [Clash, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact h hxy
    · exact clash_ext h (List.prefix_append xs ra) (List.prefix_append ys rb)
        ⟨r, by rw [List.append_assoc]; exact hr⟩

theorem clash_comm : ∀ a b : List Char, Clash a b = Clash b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Clash, clash_comm xs ys]
    cases h : (x == y) <;> simp_all [bne, BEq.comm]

/-- A common prefix does not change a clash. -/
theorem clash_append_left : ∀ (x a b : List Char), Clash (x ++ a) (x ++ b) = Clash a b
  | [], _, _ => rfl
  | c :: x, a, b => by
    simp only [List.cons_append, Clash, bne_self_eq_false, Bool.false_or]
    exact clash_append_left x a b

/-- A clash survives extending both sides, as a `Clash` fact. -/
theorem clash_mono : ∀ {a b : List Char} (c d : List Char), Clash a b = true →
    Clash (a ++ c) (b ++ d) = true
  | [], _, _, _, h => by simp [Clash] at h
  | _ :: _, [], _, _, h => by simp [Clash] at h
  | x :: xs, y :: ys, c, d, h => by
    simp only [List.cons_append, Clash, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (clash_mono c d h)

/-- Separation from a clash with every head. -/
theorem sep_of_clash {p : String} {H : List String}
    (h : ∀ q ∈ H, Clash p.toList q.toList = true) : Sep p H := by
  intro q hq
  have hc := h q hq
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

/-- The port words are prefix-free once closed by `[` (a fact about 14 short words). -/
theorem northPorts_clash :
    ∀ w ∈ northPorts.map String.toList, ∀ w' ∈ northPorts.map String.toList, w ≠ w' →
    Clash (w ++ ['[']) (w' ++ ['[']) = true := by decide +kernel

/-- Two base continuations: different ports clash in the port word, the same port in what
follows `[`. -/
theorem port_clash {w w' t q : List Char} (u : List Char)
    (hw : w ∈ northPorts.map String.toList) (hw' : w' ∈ northPorts.map String.toList)
    (htq : Clash t q = true) : Clash (w ++ '[' :: t) (w' ++ '[' :: (q ++ u)) = true := by
  by_cases e : w = w'
  · subst e
    rw [clash_append_left]
    simp only [Clash, bne_self_eq_false, Bool.false_or]
    have h := clash_mono [] u htq
    rwa [List.append_nil] at h
  · have h := clash_mono t (q ++ u) (northPorts_clash w hw w' hw' e)
    simpa only [List.append_assoc, List.singleton_append] using h

/-- A base stem `northBase ++ port ++ "[" ++ t` separates from a covered `H` when `t` clashes
with every continuation of `Q`. -/
theorem sep_cover_north {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {w : List Char} (hw : w ∈ northPorts.map String.toList) (p : String) {t : List Char}
    (hp : p.toList = northBase.toList ++ (w ++ '[' :: t)) (hq : ∀ q ∈ Q, Clash t q = true) :
    Sep p H := by
  apply sep_of_clash
  intro h hh
  rw [hp]
  rcases c h hh with ⟨w', hw', q, hq', u, hu⟩ | ⟨_, hc⟩
  · rw [hu, clash_append_left]
    exact port_clash u hw hw' (hq q hq')
  · have h' := clash_mono (w ++ '[' :: t) [] hc
    rwa [List.append_nil] at h'

/-- Any other stem separates from a covered `H` by one clash with `northBase` and its clashes
with the literal heads `HO`. -/
theorem sep_cover_other {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    (p : String) (hb : Clash p.toList northBase.toList = true)
    (ho : ∀ h ∈ HO, Clash p.toList h.toList = true) : Sep p H := by
  apply sep_of_clash
  intro h hh
  rcases c h hh with ⟨w', _, q, _, u, hu⟩ | ⟨hmem, _⟩
  · rw [hu]
    have h' := clash_mono [] (w' ++ '[' :: (q ++ u)) hb
    rwa [List.append_nil] at h'
  · exact ho h hmem

/-- **Cover check for a stem list.** The stems `P`, decoded once, are classified by `E`; one
Boolean check over `E` separates every stem from a covered `H`. -/
theorem sep_cover_entries {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {P : List String} {E : List (Option (List Char × List Char) × List Char)}
    {NB : List Char} {PL HOL : List (List Char)}
    (hNB : northBase.toList = NB) (hPL : northPorts.map String.toList = PL)
    (hHO : HO.map String.toList = HOL) (hP : P.map String.toList = E.map Prod.snd)
    (hE : E.all (entryOK Q NB PL HOL) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp
  have hm : p.toList ∈ E.map Prod.snd := hP ▸ List.mem_map_of_mem hp
  obtain ⟨⟨o, s⟩, he, hs⟩ := List.mem_map.mp hm
  have hx : entryOK Q NB PL HOL (o, s) = true := List.all_eq_true.mp hE (o, s) he
  dsimp only at hs
  subst hs
  rcases o with _ | ⟨w, t⟩
  · simp only [entryOK, Bool.and_eq_true, List.all_eq_true] at hx
    obtain ⟨hb, ho⟩ := hx
    exact sep_cover_other c p (by rw [hNB]; exact hb)
      (fun h hh => ho _ (hHO ▸ List.mem_map_of_mem hh))
  · simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
    obtain ⟨⟨hst, hw⟩, hq⟩ := hx
    exact sep_cover_north c (hPL ▸ hw) p (by rw [hNB]; exact hst) hq

/-- **Cover check for a head list.** The heads `H`, decoded once, are checked by one Boolean
pass (`headOK`), instead of one certificate per head. -/
theorem cover_of_check {Q : List (List Char)} {HO H : List String} {NB : List Char}
    {PL HOL HL : List (List Char)}
    (hNB : northBase.toList = NB) (hPL : northPorts.map String.toList = PL)
    (hHO : HO.map String.toList = HOL) (hH : H.map String.toList = HL)
    (hc : HL.all (headOK Q NB PL HOL) = true) : NorthCover Q HO H := by
  intro h hh
  have hm : h.toList ∈ HL := hH ▸ List.mem_map_of_mem hh
  have hx := List.all_eq_true.mp hc h.toList hm
  simp only [headOK, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hx
  rcases hx with ⟨w, hw, q, hq, hpre⟩ | ⟨hmem, hcl⟩
  · obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp hpre
    refine Or.inl ⟨w, hPL ▸ hw, q, hq, u, ?_⟩
    rw [hNB, ← hu]
    simp only [List.append_assoc, List.cons_append]
  · refine Or.inr ⟨?_, by rw [hNB]; exact hcl⟩
    rw [← hHO] at hmem
    obtain ⟨h', hh', he⟩ := List.mem_map.mp hmem
    have e : h' = h := by
      calc h' = String.ofList h'.toList := (String.ofList_toList).symm
        _ = String.ofList h.toList := by rw [he]
        _ = h := String.ofList_toList
    exact e ▸ hh'

/-- `sep_cover_entries` with the entries computed by `classify`. -/
theorem sep_cover_auto {Q : List (List Char)} {HO H : List String} (c : NorthCover Q HO H)
    {P : List String}
    (hE : ((P.map String.toList).map (fun pc =>
        (classify northBase.toList (northPorts.map String.toList) pc, pc))).all
        (entryOK Q northBase.toList (northPorts.map String.toList) (HO.map String.toList)) = true) :
    ∀ p ∈ P, Sep p H :=
  sep_cover_entries c rfl rfl rfl (by simp [List.map_map]) hE

/-- Separation of a stem list from a head list, from the clash of their character lists. -/
theorem sep_all_of_lists {P H : List String} {PL HL : List (List Char)}
    (hP : P.map String.toList = PL) (hH : H.map String.toList = HL)
    (h : PL.all (fun a => HL.all (fun b => Clash a b)) = true) : ∀ p ∈ P, Sep p H := by
  intro p hp q hq
  have ha : p.toList ∈ PL := hP ▸ List.mem_map_of_mem hp
  have hb : q.toList ∈ HL := hH ▸ List.mem_map_of_mem hq
  have hc : Clash p.toList q.toList = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  refine ⟨clash_ext hc (List.prefix_refl _) (List.prefix_refl _), ?_⟩
  rw [clash_comm] at hc
  exact clash_ext hc (List.prefix_refl _) (List.prefix_refl _)

end Tile.Construction.Passes.Delay.StemClash



end

-- source: Tile.Construction.Family.OwnedFamFStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamF

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedSplit

/-- Every head is a base label `northBase ++ port ++ "[o,o:kQ" ++ …` or a head of `hOther`
(which clashes with `northBase`): one Boolean check over the heads
(`Tile.Construction.Passes.Delay.StemClash.cover_of_check`). -/
theorem H_cover : Tile.Construction.Passes.Delay.StemClash.NorthCover [qL] hOther H := by
    (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (
        exact Tile.Construction.Passes.Delay.StemClash.cover_of_check rfl rfl rfl rfl
            (by decide +kernel)))

theorem fRest_sep : ∀ p ∈ fRest, Sep p H := by (open Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.StemClash in (exact Tile.Construction.Passes.Delay.StemClash.sep_cover_auto H_cover (by decide +kernel)))

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

theorem Stem.lit {ℓ : String} (h : Pre ℓ) : Stem ℓ := by
  obtain ⟨p, hs, t, ht⟩ := h
  refine ⟨p, String.ofList t, hs, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem fHead_sep : ∀ p ∈ fHead, Sep p H :=
  Tile.Construction.Passes.Delay.StemClash.sep_all_of_lists rfl rfl (by decide +kernel)

/-- `northBase`, the port words, the tails and the listed stems as character lists. -/
def northBaseC : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',']

def northPortsC : List (List Char) :=
  [['l', 'o'],
   ['l', 'n'],
   ['b', 'i'],
   ['c', 'p'],
   ['b', 'r', 'a', 'n', 'c', 'h'],
   ['q'],
   ['d'],
   ['s', 'a'],
   ['s', 't', 'o', 'r', 'e'],
   ['n', 'p'],
   ['e', 'v', 'e', 'n', '-', 'j', 'o', 'g'],
   ['e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p'],
   ['o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r'],
   ['r', 'e', 't', 'u', 'r', 'n']]

def tailsC : List (List Char) :=
  [['e'],
   ['o', ',', 'o', ':', 'k', 'T'],
   ['o', ',', 'o', ':', 'k', 'D'],
   ['o', ',', 'o', ':', 'k', 'L']]

def stemsC : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'Q', '6', 'S', 'E', 'R', '-', 'l'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'b'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'T'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'd'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u'],
   ['c', '4', '3', '-', 'r', '1', '-', 's', 'h', 'e', 'a', 'r', '['],
   ['U', 'N', 'U', 'S', 'E', 'D', '-', 'E', 'X', 'C', 'U', 'R', 'S', 'I', 'O', 'N', '-', 'L', 'A', 'B', 'E', 'L'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6', 'S', 'E', 'R', '.', 'H', 'E', 'A', 'D', ',']]

theorem northBaseC_eq : Tile.Construction.Passes.Delay.StemClash.northBase.toList = northBaseC := by decide +kernel

theorem northPortsC_eq : Tile.Construction.Passes.Delay.StemClash.northPorts.map String.toList = northPortsC := by decide +kernel

theorem stemsC_eq : (fRest ++ fHead).map String.toList = stemsC := by decide +kernel

/-- The search `stem_lit` ran, on the characters of a label: a base stem `northBase ++ port ++ "[" ++
tail` whose tail clashes with `qL`, or a listed stem of `fRest`/`fHead`, as a prefix. -/
def stemCheck (l : List Char) : Bool :=
  (northBaseC.isPrefixOf l && northPortsC.any fun w => tailsC.any fun t =>
      (w ++ '[' :: t).isPrefixOf (l.drop northBaseC.length) && Tile.Construction.Passes.Delay.StemClash.Clash t qL) ||
    stemsC.any fun p => p.isPrefixOf l

/-- Soundness of `stemCheck`: `sep_cover_north` for a base stem, `fRest_sep`/`fHead_sep` otherwise. -/
theorem Pre.of_check {s : String} (h : stemCheck s.toList = true) : Pre s := by
  simp only [stemCheck, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    List.isPrefixOf_iff_prefix] at h
  rcases h with ⟨hb, w, hw, t, -, hp, hq⟩ | ⟨p, hp, hps⟩
  · rw [← northPortsC_eq] at hw
    refine Pre.intro (p := String.ofList (northBaseC ++ (w ++ '[' :: t)))
      (Tile.Construction.Passes.Delay.StemClash.sep_cover_north H_cover hw _ (t := t)
        (by rw [String.toList_ofList, northBaseC_eq])
        (fun q hq' => by rw [List.mem_singleton.1 hq']; exact hq)) ?_
    rw [String.toList_ofList, ← List.prefix_iff_eq_append.1 hb]
    exact (List.prefix_append_right_inj _).2 hp
  · rw [← stemsC_eq] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rcases List.mem_append.1 hq with hq | hq
    · exact Pre.intro (fRest_sep q hq) hps
    · exact Pre.intro (fHead_sep q hq) hps

theorem Stem.pre {ℓ : String} (h : Stem ℓ) : Pre ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

/-- Append closure available to the source-grammar proofs without changing the legacy provider. -/
theorem Pre.extend {ℓ : String} (h : Pre ℓ) (x : String) : Pre (ℓ ++ x) :=
  ((Stem.lit h).append x).pre

theorem Pre.of_sep {p : String} (hp : Sep p H) : Pre p :=
  Pre.intro hp (List.prefix_refl _)

theorem stemTail_clash (tail : StemTail) :
    ∀ q ∈ [qL], Tile.Construction.Passes.Delay.StemClash.Clash tail.word.toList q = true := by
  cases tail <;> decide

theorem Pre.north {w : String} (hw : w ∈ Tile.Construction.Passes.Delay.StemClash.northPorts)
    (tail : StemTail) :
    Pre (Tile.Construction.Passes.Delay.StemClash.northBase ++ w ++ "[" ++ tail.word) := by
  apply Pre.of_sep
  apply Tile.Construction.Passes.Delay.StemClash.sep_cover_north H_cover
    (w := w.toList) (List.mem_map_of_mem hw) _ (t := tail.word.toList)
  · simp only [String.toList_append,
      show ("[" : String).toList = ['['] from rfl,
      List.append_assoc, List.singleton_append]
  · exact stemTail_clash tail

/-- `String.intercalate` with a literal first field: the first field leads. -/
theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

/-- Two leading fields. -/
theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc, String.append_assoc,
    String.append_assoc]⟩

end Tile.Construction.Family.OwnedFamF



end

-- source: Tile.Construction.Family.OwnedFamFTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.AlphabetPresenter

namespace FTrv

section Shared

/-- Every DELAY north17 station port: parity, then the state-name root `DLY.`. -/
theorem dly_north_stem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := NP.dly_ssn s
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.Control.sourceStateName,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := NP.dly_ssn c
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple,
        Tile.Construction.Passes.Delay.Control.sourceStateName,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))

theorem dly_lo_stem (μ p s) (n : Nat) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := dly_north_stem _ _

theorem tdm_passName_root (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    ∃ r, Tile.Construction.Passes.Tdm.Core.passName j = "T" ++ r :=
  ⟨"DM." ++ toString (j.val + 1), by
    unfold Tile.Construction.Passes.Tdm.Core.passName
    rw [← String.append_assoc, show ("T" ++ "DM." : String) = "TDM." by decide]⟩

/-- A TDM station label: `north17[base,<family>[<parity>,<parity>:kTDM.…`. -/
theorem tdm_baseLab_stem (μ : Tile.Construction.Passes.Tdm.Core.Mode) (family : String)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (p : Tile.Construction.Passes.Tdm.Core.Parity)
        (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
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
  · have h := (Stem.lit he).append
      ("," ++ Tile.Construction.Passes.Tdm.North.stateName j false ++ r ++ "]" ++ "]]")
    have e : ("[e" : String) = "[" ++ "e" := by decide
    simpa only [Tile.Construction.Passes.Tdm.Core.parityName, Bool.false_eq_true, ↓reduceIte, e,
      String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by decide
    simpa only [Tile.Construction.Passes.Tdm.Core.parityName,
        Tile.Construction.Passes.Tdm.North.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem tdm_localLab_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  tdm_baseLab_stem μ family j p fields he ho

theorem tdm_transitionLab_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (b : Bool) (family : String)
        (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  tdm_baseLab_stem μ family j p _ he ho

theorem tdm_lo_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (k : Nat) :
        Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) := by
  exact tdm_localLab_stem j μ p "lo" _ 
    (by
      exact Pre.north (w := "lo")
        (List.Mem.head _)
        .even) 
    (by
      exact Pre.north (w := "lo")
        (List.Mem.head _)
        .travel)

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

end Tile.Construction.Family.OwnedFamF



end

-- source: Tile.Construction.Family.OwnedFamFTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF.FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

theorem modeSpell_stem {a : String} (h : Stem a) (μ : Mode) : Stem (modeSpell μ a) :=
  h.append _

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) := FTrv.tdm_lo_stem _ _ _ _

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdm.North.sa j μ p b) := by
  exact FTrv.tdm_localLab_stem _ _ _ _ _ 
    (by
      exact Pre.north (w := "sa")
        (List.Mem.tail _
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.head _)
                    )
                  )
                )
              )
            )
          )
        )
        .even) 
    (by
      exact Pre.north (w := "sa")
        (List.Mem.tail _
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.head _)
                    )
                  )
                )
              )
            )
          )
        )
        .travel)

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
             ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    Stem (guidePortSpell j p g) := by
  obtain ⟨t, ht⟩ := FTrv.tdm_passName_root j
  cases g <;> cases p <;> (dsimp only [guidePortSpell]; ((
                                                            (simp only [Tile.Construction.Passes.Tdm.Core.parityName, ht, Bool.false_eq_true,
                                                                ↓reduceIte,
                                                                ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append)))))))

/-- The shear label `c43-r1-shear[tdm,…` begins with the stem `c43-r1-shear[` of `fRest`. -/
theorem shearSpelling_stem (c : String) (k : Nat) :
    Stem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  have e : ("c43-r1-shear[tdm," : String) = "c43-r1-shear[" ++ "tdm," := by decide
  have hm : List.Mem "c43-r1-shear[" fRest := by
    unfold fRest
    repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
  have hs : Stem "c43-r1-shear[" := ⟨_, "", fRest_sep _ hm, String.append_empty.symm⟩
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  rw [e]
  exact ((((hs.append _).append _).append _).append _).append _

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
    Stem (tailEdge j μ p i) := by
  exact routeLabel_stem1 _ _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[t"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.head _)
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ail")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (tailFork j μ p) := by
  exact routeLabel_stem _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-t"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.head _)
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ail-fork")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerStart_stem (j : Pass) (μ : Mode) (p : Parity) (f : Bool) :
    Stem (lowerStart j μ p f) := by
  exact routeLabel_stem _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-l"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.head _)
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ower")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerEdge_stem (j : Pass) (μ : Mode) (p : Parity) (f : Bool) (i : Nat) :
    Stem (lowerEdge j μ p f i) := by
  exact routeLabel_stem1 _ _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[l"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.head _)
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ower")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westIn_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (westIn j μ p) := by
  exact routeLabel_stem _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-w"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.tail _
                                                                          (List.Mem.head _)
                                                                        )
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "est-in")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (westEdge j μ p i) := by
  exact routeLabel_stem1 _ _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[w"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.head _)
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "est")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westArrive_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (westArrive j μ p) := by
  exact routeLabel_stem _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-a"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.tail _
                                                                          (List.Mem.tail _
                                                                            (List.Mem.head _)
                                                                          )
                                                                        )
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "rrive")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem upperStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (upperStart j μ p) := by
  exact routeLabel_stem _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-reset-u"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.tail _
                                                                    (List.Mem.tail _
                                                                      (List.Mem.tail _
                                                                        (List.Mem.tail _
                                                                          (List.Mem.tail _
                                                                            (List.Mem.tail _
                                                                              (List.Mem.head _)
                                                                            )
                                                                          )
                                                                        )
                                                                      )
                                                                    )
                                                                  )
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "pper")

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem headEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (headEdge j μ p i) := by
  exact routeLabel_stem1 _ _ _ _ _ 
    (by
      exact (Pre.of_sep (fRest_sep "c43-r1-edge[h"
          (List.Mem.tail _
            (List.Mem.tail _
              (List.Mem.tail _
                (List.Mem.tail _
                  (List.Mem.tail _
                    (List.Mem.tail _
                      (List.Mem.tail _
                        (List.Mem.tail _
                          (List.Mem.tail _
                            (List.Mem.tail _
                              (List.Mem.tail _
                                (List.Mem.tail _
                                  (List.Mem.tail _
                                    (List.Mem.tail _
                                      (List.Mem.tail _
                                        (List.Mem.tail _
                                          (List.Mem.tail _
                                            (List.Mem.tail _
                                              (List.Mem.tail _
                                                (List.Mem.tail _
                                                  (List.Mem.tail _
                                                    (List.Mem.tail _
                                                      (List.Mem.tail _
                                                        (List.Mem.tail _
                                                          (List.Mem.tail _
                                                            (List.Mem.tail _
                                                              (List.Mem.tail _
                                                                (List.Mem.tail _
                                                                  (List.Mem.head _)
                                                                )
                                                              )
                                                            )
                                                          )
                                                        )
                                                      )
                                                    )
                                                  )
                                                )
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          ))).extend "ead")

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.Core.parityName,
        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
      Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
     (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append))))

theorem resetStartFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j μ p) := by
  unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.Core.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
     (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))) | apply Stem.append))))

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

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
                                                                                     | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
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
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
                                                                                       | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ((
          repeat (with_reducible first
              | exact MovesStem.nil
              | apply MovesStem.cons
              | apply MovesStem.append
              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                     repeat (with_reducible first
                         | assumption
                         | apply ite_stem
                         | apply withFace_none_stem
                         | apply withFace_some_stem
                         | apply tile2_stem
                         | apply tile3_stem
                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                               with_reducible first
                       | exact lo_stem _ _ _ _
                       | exact sa_stem _ _ _ _
                       | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
                       | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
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
                          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                with_reducible first
                        | exact lo_stem _ _ _ _
                        | exact sa_stem _ _ _ _
                        | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
                        | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
                        | exact bridgeLab_stem _ _ _ _ _ _
                        | exact shearSpelling_stem _ _
                        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
                                                                                       | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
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
            | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
            | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
            | exact bridgeLab_stem _ _ _ _ _ _
            | exact shearSpelling_stem _ _
            | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))
  · split <;> ((
                  with_reducible first
                      | exact lo_stem _ _ _ _
                      | exact sa_stem _ _ _ _
                      | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
                      | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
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
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
                                                                                     | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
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
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
        | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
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
                           | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                 with_reducible first
                         | exact lo_stem _ _ _ _
                         | exact sa_stem _ _ _ _
                         | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
                         | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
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
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedFamF.FTdm Tile.Construction.Family.OwnedFamF.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
        | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamF Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedSplit in (exact Tile.Construction.Family.OwnedFamF.Pre.of_check (by decide +kernel)))))))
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

end Tile.Construction.Family.OwnedFamF.FTdm



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.OwnedFamF in
open Tile.Construction.Family.OwnedFamF.FTdm in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core in
theorem solution :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) :=
  @Tile.Construction.Family.OwnedFamF.FTdm.tdm_stem_proof
end
