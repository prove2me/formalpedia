-- Prove2me | Definitions.hex_37.hex_14.Def_Tile_Construction_Seed_ClosureZLabels_grp
-- name    : Tile_Construction_Seed_ClosureZLabels_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:29:15.775231+00:00
-- url     : https://prove2.me/theorems/3714142b-ed16-4794-8c10-836f2681e16e
-- title:
--   Seed.ClosureZLabels and 9 more modules
-- statement:
--   Definition layer of 10 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Seed.Closure`, `Tile.Construction.Seed.Ports`, `Tile.Construction.Seed.FirstAttach`, `Tile.Construction.Seed.CarriedWordPrimrec`, `Tile.Construction.Seed.ApexSeamSeedPreservation`, `Tile.Construction.Seed.Interior`, `Tile.Construction.Seed.ForeignLabelCensusHard`, `Tile.Construction.Seed.CodeBuilderSeedDecoder`, `Tile.Construction.Seed.ReceiptNative`, `Tile.Construction.Seed.ClosureZLabels`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Closure.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Ports.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/FirstAttach.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/CarriedWordPrimrec.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/ApexSeamSeedPreservation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Interior.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/ForeignLabelCensusHard.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/CodeBuilderSeedDecoder.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/ReceiptNative.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/ClosureZLabels.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_ce.hex_69.Def_Tile_Construction_Model_ServiceModel
import Definitions.hex_75.hex_ee.Def_Tile_Construction_Native_RetentionNotch
import Definitions.hex_ad.hex_eb.Def_Tile_Construction_Seed_RootedNative
import Definitions.hex_59.hex_41.Def_Tile_Construction_Seed_MacroSeedValid
import Definitions.hex_ee.hex_9f.Def_Tile_Construction_Seed_Rooted
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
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
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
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
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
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
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Classical
import Init.Control.Id
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.List.BasicAux
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Ext
import Init.SizeOf
import Init.Util
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Notation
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
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.System.IO
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Range
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
import Lean
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.RelClasses
import Mathlib.Tactic.Tauto

-- source: Tile.Construction.Seed.Closure
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Closure

open Tile.ATAM Tile.Geometry

open Tile.Construction.Seed.Rooted

variable {SL : Type} [DecidableEq SL]

/-- The upward face, `+z`. -/
def up : Direction 3 := ⟨2, .positive⟩

end Tile.Construction.Seed.Closure



end

-- source: Tile.Construction.Seed.Ports
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Ports

open Tile.ATAM Tile.Geometry

open Tile.Construction.Seed.Rooted (zDown)

section Split

variable {SL : Type} [DecidableEq SL]

/-- Every nonblank seed face pointing at a seed-vacant cell is a `+z` port face. -/
def ExposedOnlyPorts (S : System 3 SL) (P : SL → Prop) : Prop :=
  ∀ (q : Position 3) (e : Direction 3) (t : TileType 3 (GluePort SL)),
    S.seed q = none → S.seed (Position.translate e.step q) = some t →
      ∀ ℓ, t e.opposite = some ℓ → e = zDown ∧ P ℓ

end Split

section Branch

open Tile.Construction.Seed.Columns

end Branch

end Tile.Construction.Seed.Ports



end

-- source: Tile.Construction.Seed.FirstAttach
section

set_option autoImplicit false

namespace Tile.Construction.Seed.FirstAttach

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedDecode

open Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.MacroSeedLane

open Tile.Construction.Seed.Columns

open Tile.Construction.Seed.Inventory

/-- The literal frame-zero odd Q6D tile, whose lower face receives the seed's
exposed Q6SER launch. -/
def firstReaderTile : PhysicalTile 3 String :=
  Tile.Construction.Family.FamiliesSmall.mk none
    (some "c43-r1-north[north17[base,ln[o,o:kQ6SER.HEAD,0]]]")
    none none
    (some "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]") none

end Tile.Construction.Seed.FirstAttach



end

-- source: Tile.Construction.Seed.CarriedWordPrimrec
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CarriedWordPrimrec

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Seed.CarriedWordSelectionPrimrec

/-- The constructor-tagged data of a word symbol. -/
abbrev SymData : Type :=
  Bool ⊕ (Bool × Bool) ⊕ Bool ⊕ (Bool × Bool) ⊕ Bool ⊕ (Mark × Bool × Bool) ⊕ Bool ⊕ Unit

def symEquiv : Sym ≃ SymData where
  toFun s := match s with
    | .D x => .inl x
    | .cnt b a => .inr (.inl (b, a))
    | .S st => .inr (.inr (.inl st))
    | .B st dg => .inr (.inr (.inr (.inl (st, dg))))
    | .SEG l => .inr (.inr (.inr (.inr (.inl l))))
    | .flag m e t => .inr (.inr (.inr (.inr (.inr (.inl (m, e, t))))))
    | .P x => .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))
    | .E => .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
  invFun x := match x with
    | .inl x => .D x
    | .inr (.inl (b, a)) => .cnt b a
    | .inr (.inr (.inl st)) => .S st
    | .inr (.inr (.inr (.inl (st, dg)))) => .B st dg
    | .inr (.inr (.inr (.inr (.inl l)))) => .SEG l
    | .inr (.inr (.inr (.inr (.inr (.inl (m, e, t)))))) => .flag m e t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => .P x
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => .E
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with x | ⟨b, a⟩ | x | ⟨st, dg⟩ | x | ⟨m, e, t⟩ | x | ⟨⟩ <;> rfl

instance : Primcodable Sym := Primcodable.ofEquiv SymData symEquiv

def marksEquiv : Marks ≃
    Option ℕ × Option ℕ × Option ℕ × Option (ℕ × Fin 4) × Option ℕ × Option ℕ where
  toFun m := (m.sstar, m.bstar, m.bdag, m.live, m.em, m.t)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Marks := Primcodable.ofEquiv _ marksEquiv

section Layout

variable {α : Type*} [Primcodable α] {c : α → Content} {mk : α → Marks}

variable (hn : Primrec fun a => (c a).n) (hdig : Primrec fun a => (c a).dig)
  (hcb : Primrec fun a => (c a).cb)
  (htab : Primrec fun x : α × ℕ × Fin 4 => (c x.1).tab x.2.1 x.2.2)
  (hprobe : Primrec fun a => (c a).probe) (hmk : Primrec mk)

end Layout

end Tile.Construction.Seed.CarriedWordPrimrec



end

-- source: Tile.Construction.Seed.ApexSeamSeedPreservation
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ApexSeamSeedPreservation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The physical input face that distinguishes a terminal fork in frame `j`. -/
def guideFace (j : Fin 4) : Direction 3 :=
  Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm

end Tile.Construction.Seed.ApexSeamSeedPreservation



end

-- source: Tile.Construction.Seed.Interior
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Interior

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Strictly deeper than the foreign outgoing bound 122 from every face. -/
def Deep (n : ℕ) (p : Position 3) : Prop :=
  ∀ f : Fin 4, 122 < Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale n) f
    (Tile.Construction.Model.ServiceModel.centred n (Blocks.blockIndex
        (Tile.Construction.Model.Repr.blockScale n) p) p)

end

end Tile.Construction.Seed.Interior



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

/-- No occurrence of `pat` can start at a byte of `p`: for every byte
position `q` of `p` some byte of `pat` already disagrees with `p` at a
position still inside `p`.  A finite check on two literals. -/
def NoStartIn (p pat : String) : Prop :=
  ∀ q, q < p.toByteArray.size → ∃ k, k < pat.toByteArray.size ∧
    q + k < p.toByteArray.size ∧ p.toByteArray[q + k]? ≠ pat.toByteArray[k]?

instance (p pat : String) : Decidable (NoStartIn p pat) := by
  unfold NoStartIn; infer_instance

end Replace

/-- The excluded DRP namespace as a character list. -/
abbrev drpStem : List Char := ("c43-r1-DRP:" : String).toList

/-- A literal stem `p` *separates*: it is nonempty, does not begin with `'S'`
(every `SEED:` bond does), and it is prefix-incomparable with
`c43-r1-DRP:` (so nothing that begins with `p` begins with `c43-r1-DRP:`). -/
def Sep (p : String) : Prop :=
  p.toList ≠ [] ∧ p.toList.head? ≠ some 'S' ∧ ¬ p.toList <+: drpStem ∧ ¬ drpStem <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep; infer_instance

/-- `ℓ` begins with a separating literal stem. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

/-- `toString` on a `String` is the identity (it is the `ToString String` instance). -/
theorem str_toString (s : String) : toString s = s := rfl

/-- `ℓ` literally begins with `P`. -/
def Pre (P ℓ : String) : Prop := ∃ rest, ℓ = P ++ rest

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- The two literal LFT handoff labels of the private codebooks. -/
def cbpLft (odd : Bool) : String :=
  if odd then "c43-r1-north[north17[base,lo[o,o:kLFT1.H,3]]]"
  else "c43-r1-north[north17[base,lo[e,e:kLFT1.H,3]]]"

/-- The namespace classes of a side-zero CBP codebook entry. -/
def CBPNative (x : String) : Prop :=
  Pre "c43-r1-BF0:" x ∨ Pre "c43-r1-FUP0:" x ∨ x = cbpLft false ∨ x = cbpLft true

/-- **The codebook certificate the station branch needs** (not proved here):
every class template is `c43-r1-BF0:`-prefixed and every route-private entry is
in a `BF0`/`FUP0` namespace or one of the two LFT handoffs. This is a statement
about the four generated arrays only (no stock, no state names). -/
def CBPCodebookNamespaced : Prop :=
  (∀ (odd : Bool) (i : Nat) (t : Nat × Bool × String),
      (if odd then oddTemplates else evenTemplates)[i]? = some t →
        Pre "c43-r1-BF0:" t.2.2) ∧
  (∀ (odd : Bool) (i : Nat) (x : String),
      (if odd then oddPrivate else evenPrivate)[i]? = some x → CBPNative x)

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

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

/-- A separating literal stem in which no LFT1 renaming pattern can start. -/
def LftGood (p : String) : Prop :=
  Sep p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

instance (p : String) : Decidable (LftGood p) := by unfold LftGood; infer_instance

/-- `ℓ` begins with a rename-stable separating literal stem. -/
def LStem (ℓ : String) : Prop := ∃ p rest, LftGood p ∧ ℓ = p ++ rest

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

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

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Seed.CodeBuilderSeedDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeedDecoder

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedGlue (mapTile)

variable {L : Type} [DecidableEq L]

/-- The exact emitted `SEEDC` tile after the source-side label map. -/
def seedCTile (ι : ℕ × Fin 4 → L) : TileType 3 (GluePort L) :=
  mapTile (ι ∘ sideLabel 0) seedcE.tile

end Tile.Construction.Seed.CodeBuilderSeedDecoder



end

-- source: Tile.Construction.Seed.ReceiptNative
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ReceiptNative

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed

open Tile.ATAM.R5Service (Macro Side Edge Tile3)

open Tile.Construction.Seed.MacroSeedGlue (mapTile move moveCell movedM)

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates)

open Tile.Construction.Seed.MacroSeedLane (resOrigin sideIdx)

open Tile.Construction.Seed.Columns (Entry cellPos colCell colTemplate)

open Tile.Construction.Model.ServiceInstallLayout (Payload gateCell slice Port)

open Tile.Construction.Seed.Inventory (runtimeLabel)

def framedEntry (k : Fin 4) (a : Entry) : Tile3 String :=
  mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) a.tile)

def gateE : Entry :=
  ⟨-1, 18, 0, 0, 0, 0, 0, 111, 269, true, 6, false⟩

end Tile.Construction.Seed.ReceiptNative



end

-- source: Tile.Construction.Seed.ClosureZLabels
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ClosureZLabels

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

/-- **The `+z` labels of `seedClosure`**: SEED bonds, the `c43-r1-DRP:` namespace, the
framed TDN₁₂ launch and the framed Q6SER port label. -/
def ZLabel (ℓ : String) : Prop :=
  XLabel ℓ ∨ ∃ j : Fin 4,
    ℓ = Tile.Construction.Frames.Frozen.label j Tile.Construction.Family.SeedFrozenRoots.tdnLaunch ∨
      ℓ = Tile.Construction.Frames.Frozen.label j Tile.Construction.Labels.DRPString.portLabel

/-- A DRP source tile all of whose faces (including `+z`) are in the DRP namespace. -/
def AllDrp (t : PhysicalTile 3 String) : Prop :=
  ∀ d a, t d = some a → drpLabel a

/-- **Prefix-free test**: the label starts with none of `SEED:`, `c43-r1-DRP:`,
`c43-r1-north[` (the common prefix of `tdnLaunch` and `portLabel`).  Decidable on one
literal string. -/
def PrefixFree (ℓ : String) : Prop :=
  ¬ ("SEED:".toList <+: ℓ.toList) ∧ ¬ ("c43-r1-DRP:".toList <+: ℓ.toList) ∧
    ¬ ("c43-r1-north[".toList <+: ℓ.toList)

instance (ℓ : String) : Decidable (PrefixFree ℓ) := by unfold PrefixFree; infer_instance

end Tile.Construction.Seed.ClosureZLabels



end


