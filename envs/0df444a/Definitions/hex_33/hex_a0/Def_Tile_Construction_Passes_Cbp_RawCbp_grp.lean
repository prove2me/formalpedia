-- Prove2me | Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
-- name    : Tile_Construction_Passes_Cbp_RawCbp_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:18:49.66042+00:00
-- url     : https://prove2.me/theorems/33a065e4-8ab7-4eb3-8bff-5d7ec0f7143e
-- title:
--   Passes.Cbp.RawCbp and 32 more modules
-- statement:
--   Definition layer of 33 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Delay.Transducer`, `Tile.Construction.Passes.Lift.SourceBits`, `Tile.Construction.Passes.Tdm.DelaySeparation`, `Tile.Construction.Passes.Delay.RouteSpelling`, `Tile.Construction.Passes.Fan.OutLauncherSpelling`, `Tile.Construction.Passes.Cbp.FupFace`, `Tile.Construction.Passes.Fan.ReleaseGuideBlocker`, `Tile.Construction.Passes.Delay.DepositBoundaryEncoding`, `Tile.Construction.Passes.Tdm.CrossOrient`, `Tile.Construction.Passes.Delay.OriginBoundary`, `Tile.Construction.Passes.Fan.OutReadStopCover`, `Tile.Construction.Passes.Lift.TravelForeign`, `Tile.Construction.Passes.Delay.Word`, `Tile.Construction.Passes.Lift.Lft1ComponentOrient`, `Tile.Construction.Passes.Delay.ControlCardinality`, `Tile.Construction.Passes.Lift.LftTravelResetReceiver`, `Tile.Construction.Passes.Fup.CheckBase`, `Tile.Construction.Passes.Tdm.StationHeadGrammar`, `Tile.Construction.Passes.Delay.DepositOldBoundary`, `Tile.Construction.Passes.Delay.LiveKeys`, `Tile.Construction.Passes.Delay.HandoffEntry`, `Tile.Construction.Passes.Fan.MiddleForkStep`, `Tile.Construction.Passes.Delay.StageNear`, `Tile.Construction.Passes.Delay.StageBoxes`, `Tile.Construction.Passes.Lift.ProbeState`, `Tile.Construction.Passes.Delay.WestReceivers`, `Tile.Construction.Passes.Lift.ProbeStartPhase`, `Tile.Construction.Passes.Lift.ProbeDigits0`, `Tile.Construction.Passes.Lift.ProbeDigits1`, `Tile.Construction.Passes.Lift.ProbeControl`, `Tile.Construction.Passes.Lift.ProbeEnd`, `Tile.Construction.Passes.Lift.ProbeTransition`, `Tile.Construction.Passes.Cbp.RawCbp`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Transducer.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/SourceBits.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/DelaySeparation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/RouteSpelling.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/OutLauncherSpelling.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/FupFace.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ReleaseGuideBlocker.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositBoundaryEncoding.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/CrossOrient.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/OriginBoundary.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/OutReadStopCover.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/TravelForeign.lean and 21 more modules

import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Definitions.hex_1f.hex_48.Def_Tile_Construction_Passes_Delay_StemClash
import Definitions.hex_c0.hex_fb.Def_Tile_Construction_Passes_Fup_RowType
import Definitions.hex_7f.hex_9f.Def_Tile_Construction_Labels_Id
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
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
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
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
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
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
import Mathlib.Data.Nat.Nth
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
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
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat

-- source: Tile.Construction.Passes.Delay.Transducer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Transducer

/-- One output DELAY pass on a row: filler `0` at station 0, every other bit moved one station
east, the last bit falls off (it is `fallen`). -/
def shift (u : List Bool) : List Bool := false :: u.dropLast

/-- The bit that falls off the east end during an output pass on row `u` (none on an empty
row). -/
def fallen (u : List Bool) : Option Bool := u.getLast?

/-- The final test of a pass on row `u`: every bit before the falling bit is `0`. -/
def finalTest (u : List Bool) : Bool := u.dropLast.all fun b => !b

/-- The row after `m` output passes, as the design states it: `0^m w[0..L−1−m]`. -/
def delayRow (m : ℕ) (w : List Bool) : List Bool :=
  List.replicate m false ++ w.take (w.length - m)

/-- The pass in which output `m` happens: `p_m = ⌈32m/17⌉`. -/
def phasePass (m : ℕ) : ℕ := (32 * m + 16) / 17

end Tile.Construction.Passes.Delay.Transducer



end

-- source: Tile.Construction.Passes.Lift.SourceBits
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SourceBits

abbrev Bit6 := Fin 6 → Bool

def bits (x : Bit6) : List Bool := [x 0,x 1,x 2,x 3,x 4,x 5]

def make (b0 b1 b2 b3 b4 b5 : Bool) : Bit6 := ![b0,b1,b2,b3,b4,b5]

inductive Kind where
  | bit | sep | terminal | record | segment | digit | flag | bad
  deriving DecidableEq

def endSymbol : Bit6 := make false false true false false false

def bit (value : Bool) : Bit6 := make false false false false value false

def separator (star : Bool) : Bit6 := make false false false true star false

def record (walker dagger : Bool) : Bit6 := make false false true true walker dagger

def segment (live : Bool) : Bit6 := make false true false false live false

def digit (value : Bool) : Bit6 := make false true false true value false

/-- Exact `b2.kind`, including all malformed six-bit patterns. -/
def bKind (x : Bit6) : Kind :=
  if x 0 then if x 5 then .bad else .flag
  else
    match x 1,x 2,x 3 with
    | false,true,false => if x 5 || x 4 then .bad else .terminal
    | false,true,true => .record
    | true,false,false => if x 5 then .bad else .segment
    | true,false,true => if x 5 then .bad else .digit
    | _,_,_ => .bad

/-- Exact `trv.kind`; this overrides the B classifier at leading-one
patterns and at the BIT/S prefixes, rather than changing `bKind`. -/
def travelKind (x : Bit6) : Kind :=
  if x 0 then .flag
  else if !x 1 && !x 2 && !x 3 then if x 5 then .bad else .bit
  else if !x 1 && !x 2 && x 3 then if x 5 then .bad else .sep
  else bKind x

end Tile.Construction.Passes.Lift.SourceBits



end

-- source: Tile.Construction.Passes.Tdm.DelaySeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace DelayFields

/-- A character property of the original serializer, with no replacement
alphabet and no restriction on its state or numeric fields. -/
def NoM (s : String) : Prop := 'M' ∉ s.toList

def resetHead : String := "c43-r1-reset-start["

def AwayReset (s : String) : Prop :=
  ∃ head rest : String,
    (¬ head.toList <+: resetHead.toList ∧ ¬ resetHead.toList <+: head.toList) ∧
    s = head ++ rest

end DelayFields

end Tile.Construction.Passes.Tdm.StationRegistration



end

-- source: Tile.Construction.Passes.Delay.RouteSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.RouteSpelling

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell keySpell)

open Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.SpellingFields

def lowerName (first : Bool) : String := if first then "first" else "middle"

end Tile.Construction.Passes.Delay.RouteSpelling



end

-- source: Tile.Construction.Passes.Fan.OutLauncherSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutLauncherSpelling

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

def launchText (q : Bool) : String :=
  if q then "c43-r1-BF0:north[north17[base,lo[o,o:kH.out,3]]]"
  else "c43-r1-BF0:north[north17[base,lo[e,e:kH.out,3]]]"

def launchTemplate (q : Bool) : String :=
  if q then "c43-r1-BF0:north[north17[base,lo[o,o:k{0},3]]]"
  else "c43-r1-BF0:north[north17[base,lo[e,e:k{0},3]]]"

def launchTail (q : Bool) : String :=
  if q then ":north[north17[base,lo[o,o:kH.out,3]]]"
  else ":north[north17[base,lo[e,e:kH.out,3]]]"

def sideText (side : Fin 4) (q : Bool) : String :=
  "c43-r1-" ++ ("BF" ++ toString side.val) ++ launchTail q

attribute [local irreducible] Tile.Construction.Family.SelectSpelling.evenTemplates
  Tile.Construction.Family.SelectSpelling.oddTemplates
      Tile.Construction.Family.SelectSpelling.stationNames
  Tile.Construction.Family.SelectSpelling.keyNames
      Tile.Construction.Family.SelectSpelling.evenPrivate
      Tile.Construction.Family.SelectSpelling.oddPrivate

end Tile.Construction.Passes.Fan.OutLauncherSpelling



end

-- source: Tile.Construction.Passes.Cbp.FupFace
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FupFace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

/-- The launch face. -/
abbrev zp : Direction 3 := ⟨2, .positive⟩

end Tile.Construction.Passes.Cbp.FupFace



end

-- source: Tile.Construction.Passes.Fan.ReleaseGuideBlocker
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseGuideBlocker

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Driver

def guideBlockerIndex : Fin 63 := ⟨40,by decide⟩

end Tile.Construction.Passes.Fan.ReleaseGuideBlocker



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

def NoAt (s : String) : Prop := '@' ∉ s.toList

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Passes.Tdm.CrossOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

def Avoid (c : Char) (s : String) : Prop := c ∉ s.toList

attribute [local irreducible] Avoid

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

def HasM (s : String) : Prop := 'M' ∈ s.toList

attribute [local irreducible] HasM

end Tile.Construction.Passes.Tdm.CrossOrient



end

-- source: Tile.Construction.Passes.Delay.OriginBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.OriginBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling

open Tile.Construction.Passes.Delay.FrameExclusion

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling

/-- The origin gate's BF launch uses the inverse-frame side, as in the source. -/
def gateHead (j : Fin 4) : String :=
  ("c43-r1-BF" ++ toString ((4 - j.val) % 4) ++
    ":north[north17[base,lo[o,o:kH.sel,3]]") ++ "]"

end Tile.Construction.Passes.Delay.OriginBoundary



end

-- source: Tile.Construction.Passes.Fan.OutReadStopCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutReadStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment)

/-- Each bay stop corner precedes that bay's fork on the FAN head. -/
def stopIndex (k : Fin 3) : Nat := if k.val = 0 then 33 else if k.val = 1 then 76 else 119

section Actual

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

end Actual

end Tile.Construction.Passes.Fan.OutReadStopCover



end

-- source: Tile.Construction.Passes.Lift.TravelForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TravelForeign

open Tile.ATAM Tile.Geometry

/-- Every placed tile of a list carries only labels satisfying `P`. -/
def AllP (P : String → Prop) (xs : List (Position 3 × TileType 3 (GluePort String))) : Prop :=
  ∀ x ∈ xs, ∀ e l, x.2 e = some l → P l

end Tile.Construction.Passes.Lift.TravelForeign



end

-- source: Tile.Construction.Passes.Delay.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Word

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Transducer

/-- Semantic projections of the source state, replacing the generated
87-constructor classifier. -/
def idlePhase (s : DState) : Option Nat :=
  match s.val with
  | .idle phase => some phase.val
  | .output .. => none

def outInfo (s : DState) : Option (Nat × Bool × Bool × Bool) :=
  match s.val with
  | .idle .. => none
  | .output phase first held seen => some (phase.val, first, held, seen)

def isOutPhase (phase : Nat) : Bool :=
  if h : phase < 32 then
    outputPhase ⟨phase, h⟩
  else false

def outState (phase : Nat) (first held seen : Bool) : DState :=
  if h : phase < 32 then
    if ho : outputPhase ⟨phase, h⟩ = true then
      mkOutput ⟨phase, h⟩ ho first held seen
    else initial
  else initial

def run : DState → List Bool → List Bool × DState
  | s, [] => ([], s)
  | s, b :: w =>
      ((delta s b).1 :: (run (delta s b).2 w).1,
       (run (delta s b).2 w).2)

def lastOr : Bool → List Bool → Bool
  | held, [] => held
  | _, b :: w => lastOr b w

def passStart (g : Nat) : DState :=
  if g = 0 then initial else startOf (g % 32) false

def stageRow (w : List Bool) : Nat → List Bool
  | 0 => w
  | g + 1 => (run (passStart g) (stageRow w g)).1

def passKey (w : List Bool) (g : Nat) : DKey :=
  keyOf (run (passStart g) (stageRow w g)).2

/-- The number of outputs strictly before pass `g`: `#{m | ⌈32m/17⌉ < g}`. -/
def outsBefore (g : ℕ) : ℕ := (17 * g + 15) / 32

/-- The start-state table as a Boolean check. -/
def startOK (r : ℕ) : Bool :=
  (!isOutPhase r || (decide (startOf r false = outState r false false false) &&
    decide (outInfo (outState r false false false) = some (r, false, false, false)))) &&
  (isOutPhase r || decide (idlePhase (startOf r false) = some r))

end Tile.Construction.Passes.Delay.Word



end

-- source: Tile.Construction.Passes.Lift.Lft1ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

end Tile.Construction.Passes.Lift.Lft1ComponentOrient



end

-- source: Tile.Construction.Passes.Delay.ControlCardinality
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

abbrev LiveControlState := {s : DState // (keyOf s).live = true}

end Tile.Construction.Passes.Delay.Control



end

-- source: Tile.Construction.Passes.Lift.LftTravelResetReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftTravelResetReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym zp)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

end Tile.Construction.Passes.Lift.LftTravelResetReceiver



end

-- source: Tile.Construction.Passes.Fup.CheckBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Check

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow xm xp ym yp zm zp)

/-- Bit `g` of `m`. -/
def bit (m g : Nat) : Bool := m / 2 ^ g % 2 == 1

/-- The index of the opposite direction. -/
def oppIdx (g : Nat) : Nat := if g % 2 = 0 then g + 1 else g - 1

/-- The six directions in row order. -/
def dirs : List (Direction 3) := [xm, xp, ym, yp, zm, zp]

/-- The row-order index of a direction. -/
def idx (d : Direction 3) : Nat :=
  if d = xm then 0 else if d = xp then 1 else if d = ym then 2 else if d = yp then 3
  else if d = zm then 4 else 5

/-- The face code of a row on a direction. -/
def code (r : TileRow) (d : Direction 3) : Nat :=
  if d = xm then r.xmCode else if d = xp then r.xpCode else if d = ym then r.ymCode
  else if d = yp then r.ypCode else if d = zm then r.zmCode else r.zpCode

/-- No two opposite bits. -/
def pairFree (m : Nat) : Bool :=
  (List.range 6).all fun g => !(bit m g && bit m (oppIdx g))

/-- List lookup with a default, by recursion (used only in statements). -/
def nth {α : Type} : List α → Nat → α → α
  | [], _, a => a
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, a => nth xs n a

def blank : TileRow := ⟨0, 0, 0, 0, 0, 0⟩

end Tile.Construction.Passes.Fup.Check



end

-- source: Tile.Construction.Passes.Tdm.StationHeadGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationHeadGrammar

open Tile.Construction.Passes.Delay.StemClash (northBase northPorts)

/-- The station heads of a pass with mode name `m` and shear tag `t`, as character lists:
the north17 base ports and the bridge at both parities, the guide entry, edge and fork, the reset
start when `reset`, and the shear tag. -/
def heads (m t : String) (reset : Bool) : List (List Char) :=
  let key := ":k".toList ++ m.toList ++ ['.']
  let mode (p : Char) : List Char := p :: ',' :: m.toList ++ ['.']
  (northPorts.flatMap fun w =>
      ['e', 'o'].map fun p => northBase.toList ++ w.toList ++ '[' :: p :: ',' :: p :: key) ++
    (['e', 'o'].map fun p => "c43-r1-north[north17[bridge,".toList ++ p :: ',' :: p :: key) ++
    (['e', 'o'].map fun p => "c43-r1-guide-in[".toList ++ mode p) ++
    (['e', 'o'].map fun p => "c43-r1-edge[guide,".toList ++ mode p) ++
    (['e', 'o'].map fun p => "c43-r1-guide-fork[".toList ++ mode p) ++
    (if reset then ['e', 'o'].map (fun p => "c43-r1-reset-start[".toList ++ p :: ',' :: m.toList)
     else []) ++
    ["c43-r1-shear[".toList ++ t.toList ++ [',']]

/-- `p` is prefix-incomparable with every character list of `HL`. -/
def SepL (HL : List (List Char)) (p : String) : Prop :=
  ∀ h ∈ HL, ¬ p.toList <+: h ∧ ¬ h <+: p.toList

instance (HL : List (List Char)) (p : String) : Decidable (SepL HL p) := by
  unfold SepL; infer_instance

/-- `ℓ` begins with one of the character lists of `HL`. -/
def StemInL (HL : List (List Char)) (ℓ : String) : Prop := ∃ q ∈ HL, q <+: ℓ.toList

end Tile.Construction.Passes.Tdm.StationHeadGrammar



end

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

def NonF : Tile.Construction.Labels.Inventory.Fam → Prop | .f _ => False | _ => True

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Passes.Delay.LiveKeys
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

/-- The live source key image, with any physical role sharing accounted for. -/
def liveKeys : Finset DKey := Finset.univ.image (fun s : LiveControlState => keyOf s.val)

end Tile.Construction.Passes.Delay.Control



end

-- source: Tile.Construction.Passes.Delay.HandoffEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HandoffEntry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Passes.Delay.Control

noncomputable section

/-- The source transition retains its phase on both state families. -/
def statePhase (s : DState) : Nat :=
  match s.val with
  | .idle ph => ph.val
  | .output ph _ _ _ => ph.val

abbrev badState : Tile.Construction.Travel.TrvControl.State := ⟨11,by decide⟩

end

end Tile.Construction.Passes.Delay.HandoffEntry



end

-- source: Tile.Construction.Passes.Fan.MiddleForkStep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkStep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

def middleOccupied : Finset (Position 3) :=
  {pos 0 8 5,pos (-1) 8 4}

end Tile.Construction.Passes.Fan.MiddleForkStep



end

-- source: Tile.Construction.Passes.Delay.StageNear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StageNear

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

/-- Physical coordinate separation at a stage-relative offset. -/
def NearApart (A B : List (Position 3)) (m n : Int) : Prop :=
  ∀ q ∈ A, ∀ r ∈ B, Position.translate (pos (32*m) (17*n) 0) q ≠ r

def upperBand (A : List (Position 3)) : List (Position 3) :=
  A.filter (fun q => decide (16 ≤ q 1))

def lowerBand (A : List (Position 3)) : List (Position 3) :=
  A.filter (fun q => decide (q 1 ≤ 8))

end Tile.Construction.Passes.Delay.StageNear



end

-- source: Tile.Construction.Passes.Delay.StageBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StageBoxes

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StageNear

structure Rect where
  xlo : Int
  xhi : Int
  ylo : Int
  yhi : Int

def InRect (R : Rect) (q : Position 3) : Prop :=
  R.xlo ≤ q 0 ∧ q 0 ≤ R.xhi ∧ R.ylo ≤ q 1 ∧ q 1 ≤ R.yhi

instance (R : Rect) (q : Position 3) : Decidable (InRect R q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def Encloses (R : Rect) (A : List (Position 3)) : Prop := ∀ q ∈ A, InRect R q

/-- Keep only points whose translated positions can lie in the other
family's rectangle. The filter is a necessary condition, not a certificate. -/
def clip (R : Rect) (m n : Int) (A : List (Position 3)) : List (Position 3) :=
  A.filter fun q => decide (InRect R (Position.translate (pos (32*m) (17*n) 0) q))

def stationRect : Rect := ⟨-3,31,-1,20⟩

def segmentRect : Rect := ⟨-1,32,8,19⟩

def headRect : Rect := ⟨-3,1,8,25⟩

end Tile.Construction.Passes.Delay.StageBoxes



end

-- source: Tile.Construction.Passes.Lift.ProbeState
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeState

open Tile.Construction.Prefix.State

/-- Produce membership in the existing prefix set by its defining witness. -/
def prefixFromWord (words : Finset Word) (w : Word)
    (hw : w ∈ words) (n : Fin 6) : Prefix words :=
  ⟨w.take n.val, by
    unfold prefixes
    apply Finset.mem_biUnion.mpr
    refine ⟨w, hw, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨n.val, Finset.mem_range.mpr n.isLt, rfl⟩⟩

def startPrefix (n : Fin 6) :
    Prefix Tile.Construction.Prefix.ProbeState.startWords :=
  prefixFromWord Tile.Construction.Prefix.ProbeState.startWords (separatorWord false)
    (by simp [Tile.Construction.Prefix.ProbeState.startWords]) n

def digitPrefix (x : Bool) (n : Fin 6) : Prefix bitWords :=
  prefixFromWord bitWords (bitWord x)
    (by cases x <;> simp [bitWords]) n

def probeDigitPrefix (x : Bool) (n : Fin 6) :
    Prefix bitOrZeroSeparator :=
  prefixFromWord bitOrZeroSeparator (bitWord x)
    (by cases x <;> simp [bitOrZeroSeparator, bitWords]) n

def probeSeparatorPrefix (n : Fin 6) :
    Prefix bitOrZeroSeparator :=
  prefixFromWord bitOrZeroSeparator (separatorWord false)
    (by simp [bitOrZeroSeparator]) n

def endingPrefix (n : Fin 6) : Prefix endWords :=
  prefixFromWord endWords endWord (by simp [endWords]) n

/-- A typed constructor together with its independently spelled phase name. -/
structure NamedState where
  state : Tile.Construction.Prefix.ProbeState.State
  name : String
  name_eq : Tile.Construction.Prefix.ProbeState.sourceName state = name

def namedHead : NamedState :=
  ⟨.head, "PROBE6.HEAD", rfl⟩

def namedBad : NamedState :=
  ⟨.bad, "PROBE6.BAD", rfl⟩

def namedStart (p : Prefix Tile.Construction.Prefix.ProbeState.startWords) :
    NamedState :=
  ⟨.start p, "PROBE6.S.b1.seen0.p" ++ bitsCode p.1, rfl⟩

def namedDigits0 (p : Prefix bitWords) : NamedState :=
  ⟨.digits0 p, "PROBE6.P.b1.seen0.p" ++ bitsCode p.1, rfl⟩

def namedDigits1 (borrow : Bool) (p : Prefix bitOrZeroSeparator) :
    NamedState :=
  ⟨.digits1 borrow p,
    "PROBE6.P.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++
      ".seen1.p" ++ bitsCode p.1,
    rfl⟩

def namedEnding (borrow : Bool) (p : Prefix endWords) : NamedState :=
  ⟨.ending borrow p,
    "PROBE6.E.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++
      ".seen1.p" ++ bitsCode p.1,
    rfl⟩

def namedDone (borrow : Bool) : NamedState :=
  ⟨.done borrow,
    "PROBE6.DONE.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++ ".seen1.p",
    rfl⟩

/-- Mathematical constructor translation, retaining exact source names. -/
def sourceImage : Tile.Construction.Prefix.Q6serGen.PState → NamedState
  | .p_BAD => namedBad
  | .p_DONE_b0_seen1_p => namedDone false
  | .p_DONE_b1_seen1_p => namedDone true
  | .p_E_b0_seen1_p => namedEnding false (endingPrefix 0)
  | .p_E_b0_seen1_p0 => namedEnding false (endingPrefix 1)
  | .p_E_b0_seen1_p00 => namedEnding false (endingPrefix 2)
  | .p_E_b0_seen1_p001 => namedEnding false (endingPrefix 3)
  | .p_E_b0_seen1_p0010 => namedEnding false (endingPrefix 4)
  | .p_E_b0_seen1_p00100 => namedEnding false (endingPrefix 5)
  | .p_E_b1_seen1_p => namedEnding true (endingPrefix 0)
  | .p_E_b1_seen1_p0 => namedEnding true (endingPrefix 1)
  | .p_E_b1_seen1_p00 => namedEnding true (endingPrefix 2)
  | .p_E_b1_seen1_p001 => namedEnding true (endingPrefix 3)
  | .p_E_b1_seen1_p0010 => namedEnding true (endingPrefix 4)
  | .p_E_b1_seen1_p00100 => namedEnding true (endingPrefix 5)
  | .p_HEAD => namedHead
  | .p_P_b0_seen1_p => namedDigits1 false (probeDigitPrefix false 0)
  | .p_P_b0_seen1_p0 => namedDigits1 false (probeDigitPrefix false 1)
  | .p_P_b0_seen1_p00 => namedDigits1 false (probeDigitPrefix false 2)
  | .p_P_b0_seen1_p000 => namedDigits1 false (probeDigitPrefix false 3)
  | .p_P_b0_seen1_p0000 => namedDigits1 false (probeDigitPrefix false 4)
  | .p_P_b0_seen1_p00000 => namedDigits1 false (probeDigitPrefix false 5)
  | .p_P_b0_seen1_p00001 => namedDigits1 false (probeDigitPrefix true 5)
  | .p_P_b0_seen1_p0001 => namedDigits1 false (probeSeparatorPrefix 4)
  | .p_P_b0_seen1_p00010 => namedDigits1 false (probeSeparatorPrefix 5)
  | .p_P_b1_seen0_p => namedDigits0 (digitPrefix false 0)
  | .p_P_b1_seen0_p0 => namedDigits0 (digitPrefix false 1)
  | .p_P_b1_seen0_p00 => namedDigits0 (digitPrefix false 2)
  | .p_P_b1_seen0_p000 => namedDigits0 (digitPrefix false 3)
  | .p_P_b1_seen0_p0000 => namedDigits0 (digitPrefix false 4)
  | .p_P_b1_seen0_p00000 => namedDigits0 (digitPrefix false 5)
  | .p_P_b1_seen0_p00001 => namedDigits0 (digitPrefix true 5)
  | .p_P_b1_seen1_p => namedDigits1 true (probeDigitPrefix false 0)
  | .p_P_b1_seen1_p0 => namedDigits1 true (probeDigitPrefix false 1)
  | .p_P_b1_seen1_p00 => namedDigits1 true (probeDigitPrefix false 2)
  | .p_P_b1_seen1_p000 => namedDigits1 true (probeDigitPrefix false 3)
  | .p_P_b1_seen1_p0000 => namedDigits1 true (probeDigitPrefix false 4)
  | .p_P_b1_seen1_p00000 => namedDigits1 true (probeDigitPrefix false 5)
  | .p_P_b1_seen1_p00001 => namedDigits1 true (probeDigitPrefix true 5)
  | .p_P_b1_seen1_p0001 => namedDigits1 true (probeSeparatorPrefix 4)
  | .p_P_b1_seen1_p00010 => namedDigits1 true (probeSeparatorPrefix 5)
  | .p_S_b1_seen0_p => namedStart (startPrefix 0)
  | .p_S_b1_seen0_p0 => namedStart (startPrefix 1)
  | .p_S_b1_seen0_p00 => namedStart (startPrefix 2)
  | .p_S_b1_seen0_p000 => namedStart (startPrefix 3)
  | .p_S_b1_seen0_p0001 => namedStart (startPrefix 4)
  | .p_S_b1_seen0_p00010 => namedStart (startPrefix 5)

/-- The state used to index the existing typed source station. -/
def sourceState (s : Tile.Construction.Prefix.Q6serGen.PState) :
    Tile.Construction.Prefix.ProbeState.State :=
  (sourceImage s).state

theorem sourceState_pE (borrow : Bool) :
    sourceState (Tile.Construction.Prefix.Q6serGen.pE borrow) =
      .ending borrow Tile.Construction.Prefix.Transition.emptyEnd := by
  cases borrow <;> rfl

theorem sourceState_pDone (borrow : Bool) :
    sourceState (Tile.Construction.Prefix.Q6serGen.pDone borrow) = .done borrow := by
  cases borrow <;> rfl

end Tile.Construction.Passes.Lift.ProbeState



end

-- source: Tile.Construction.Passes.Delay.WestReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.WestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West

def incomingCode : WestPort → Nat
  | .entrance => 0
  | .edge i => i.val + 1
  | .arrive => 30

end Tile.Construction.Passes.Delay.WestReceivers



end

-- source: Tile.Construction.Passes.Lift.ProbeStartPhase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeStart

open Tile.Construction.Prefix.State (Word Prefix prefixes separatorWord)

open Tile.Construction.Prefix.ProbeState (State startWords step symbolStep)

open Tile.Construction.Prefix.Q6serGen (PState pdelta)

open Tile.Construction.Passes.Lift.ProbeState (sourceState)

theorem take_snoc_getD (w : Word) (n : Nat) (d : Bool)
    (hn : n < w.length) :
    w.take n ++ [w.getD n d] = w.take (n + 1) := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change a :: (w.take n ++ [w.getD n d]) =
            a :: w.take (n + 1)
          exact congrArg (List.cons a) (ih n (by simpa using hn))

theorem getD_default_irrelevant (w : Word) (n : Nat)
    (d e : Bool) (hn : n < w.length) :
    w.getD n d = w.getD n e := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change w.getD n d = w.getD n e
          exact ih n (by simpa using hn)

theorem bit_of_snoc_prefix (w : Word) (n : Nat) (b : Bool)
    (hn : n < w.length) (hp : w.take n ++ [b] <+: w) :
    b = w.getD n false := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero =>
          change b = a
          obtain ⟨tail, ht⟩ := hp
          change b :: tail = a :: w at ht
          exact (List.cons.inj ht).1
      | succ n =>
          change b = w.getD n false
          apply ih n (by simpa using hn)
          obtain ⟨tail, ht⟩ := hp
          refine ⟨tail, ?_⟩
          change a :: ((w.take n ++ [b]) ++ tail) = a :: w at ht
          exact (List.cons.inj ht).2

theorem prefix_length_lt {words : Finset Word} {u : Word}
    (hu : u ∈ prefixes words) : u.length < 6 := by
  unfold prefixes at hu
  obtain ⟨w, _, hm⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
  rw [← he, List.length_take]
  exact lt_of_le_of_lt (Nat.min_le_left _ _) (Finset.mem_range.mp hn)

def prefixAt (i : Fin 6) : Prefix startWords :=
  ⟨(separatorWord false).take i.val, by
    unfold prefixes
    apply Finset.mem_biUnion.mpr
    refine ⟨separatorWord false, by simp [startWords], ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩

theorem prefixAt_length (i : Fin 6) :
    (prefixAt i).val.length = i.val := by
  change ((separatorWord false).take i.val).length = i.val
  rw [List.length_take]
  change min i.val 6 = i.val
  exact Nat.min_eq_left (Nat.le_of_lt i.isLt)

/-- The actual next symbol bit, not an independent driver definition. -/
def inputBit (i : Fin 6) : Bool :=
  (separatorWord false).getD i.val false

/-- Only the original six START constructors. The last branch is i = 5
because the domain is Fin 6. -/
def numericStart (i : Fin 6) : PState :=
  match i.val with
  | 0 => .p_S_b1_seen0_p
  | 1 => .p_S_b1_seen0_p0
  | 2 => .p_S_b1_seen0_p00
  | 3 => .p_S_b1_seen0_p000
  | 4 => .p_S_b1_seen0_p0001
  | _ => .p_S_b1_seen0_p00010

/-- The accepted successor in the original numeric constructor family. -/
def numericNext (i : Fin 6) : PState :=
  if h : i.val + 1 < 6 then numericStart ⟨i.val + 1, h⟩
  else .p_P_b1_seen0_p

/-- The accepted successor in the existing typed state type. -/
def typedNext (i : Fin 6) : State :=
  if h : i.val + 1 < 6 then .start (prefixAt ⟨i.val + 1, h⟩)
  else .digits0 Tile.Construction.Prefix.Transition.emptyBit

/-- This uses the supplied sourceState verbatim, not a new START-only map. -/
theorem sourceState_numericStart (i : Fin 6) :
    sourceState (numericStart i) = .start (prefixAt i) := by
  fin_cases i <;> rfl

theorem sourceState_numericNext (i : Fin 6) :
    sourceState (numericNext i) = typedNext i := by
  by_cases h : i.val + 1 < 6
  · simpa only [numericNext, typedNext, dif_pos h] using
      sourceState_numericStart (⟨i.val + 1, h⟩ : Fin 6)
  · simp only [numericNext, typedNext, dif_neg h]
    rfl

theorem numeric_good (i : Fin 6) :
    pdelta (numericStart i) (inputBit i) =
      (inputBit i, numericNext i) := by
  fin_cases i <;> rfl

theorem numeric_reject (i : Fin 6) :
    pdelta (numericStart i) (!(inputBit i)) =
      (!(inputBit i), .p_BAD) := by
  fin_cases i <;> rfl

theorem extension_eq_take (i : Fin 6) :
    (prefixAt i).val ++ [inputBit i] =
      (separatorWord false).take (i.val + 1) := by
  exact take_snoc_getD (separatorWord false) i.val false (by
    change i.val < 6
    exact i.isLt)

theorem valid_candidate (i : Fin 6) :
    (prefixAt i).val ++ [inputBit i] <+: separatorWord false := by
  rw [extension_eq_take]
  exact ⟨(separatorWord false).drop (i.val + 1),
    List.take_append_drop _ _⟩

theorem valid_written (i : Fin 6) :
    (separatorWord false).getD (prefixAt i).val.length (inputBit i) =
      inputBit i := by
  rw [prefixAt_length]
  exact getD_default_irrelevant (separatorWord false) i.val
    (inputBit i) false (by
      change i.val < 6
      exact i.isLt)

theorem extension_mem (i : Fin 6) (h : i.val + 1 < 6) :
    (prefixAt i).val ++ [inputBit i] ∈ prefixes startWords := by
  rw [extension_eq_take]
  exact (prefixAt ⟨i.val + 1, h⟩).property

theorem extension_not_mem (i : Fin 6)
    (h : ¬ i.val + 1 < 6) :
    (prefixAt i).val ++ [inputBit i] ∉ prefixes startWords := by
  intro hm
  have hlen := prefix_length_lt hm
  have hlen' : i.val + 1 < 6 := by
    simpa only [List.length_append, List.length_cons,
      List.length_nil, prefixAt_length] using hlen
  exact h hlen'

theorem reject_candidate (i : Fin 6) :
    ¬ ((prefixAt i).val ++ [!(inputBit i)] <+: separatorWord false) := by
  intro hp
  have he : (!(inputBit i) : Bool) = inputBit i :=
    bit_of_snoc_prefix (separatorWord false) i.val (!(inputBit i))
      (by
        change i.val < 6
        exact i.isLt) hp
  cases hb : inputBit i <;> simp [hb] at he

/-- Unfold the actual singleton START branch, retaining its dependent
proper-prefix witness. The premises are word facts, not a transition bridge. -/
theorem start_continue (p : Prefix startWords) (b : Bool)
    (hp : p.val ++ [b] <+: separatorWord false)
    (hm : p.val ++ [b] ∈ prefixes startWords)
    (hw : (separatorWord false).getD p.val.length b = b) :
    step (.start p) b = (b, .start ⟨p.val ++ [b], hm⟩) := by
  have hw' : ((separatorWord false)[p.val.length]?).getD b = b := hw
  simp [step, symbolStep, hp, hm, hw']

theorem start_finish (p : Prefix startWords) (b : Bool)
    (hp : p.val ++ [b] <+: separatorWord false)
    (hm : p.val ++ [b] ∉ prefixes startWords)
    (hw : (separatorWord false).getD p.val.length b = b) :
    step (.start p) b =
      (b, .digits0 Tile.Construction.Prefix.Transition.emptyBit) := by
  have hw' : ((separatorWord false)[p.val.length]?).getD b = b := hw
  simp [step, symbolStep, hp, hm, hw']

theorem start_reject (p : Prefix startWords) (b : Bool)
    (hp : ¬ (p.val ++ [b] <+: separatorWord false)) :
    step (.start p) b = (b, .bad) := by
  simp [step, symbolStep, hp]

/-- Accepted START input: advance a proper prefix, or enter digits0 after
consuming the complete separator. All word premises are produced above. -/
theorem typed_good (i : Fin 6) :
    step (.start (prefixAt i)) (inputBit i) =
      (inputBit i, typedNext i) := by
  by_cases h : i.val + 1 < 6
  · have hs := start_continue (prefixAt i) (inputBit i)
      (valid_candidate i) (extension_mem i h) (valid_written i)
    have hp :
        (⟨(prefixAt i).val ++ [inputBit i], extension_mem i h⟩ :
          Prefix startWords) = prefixAt ⟨i.val + 1, h⟩ := by
      apply Subtype.ext
      exact extension_eq_take i
    rw [hp] at hs
    simpa only [typedNext, dif_pos h] using hs
  · have hs := start_finish (prefixAt i) (inputBit i)
      (valid_candidate i) (extension_not_mem i h) (valid_written i)
    simpa only [typedNext, dif_neg h] using hs

/-- Wrong START input has no candidate, including at the last position. -/
theorem typed_reject (i : Fin 6) :
    step (.start (prefixAt i)) (!(inputBit i)) =
      (!(inputBit i), .bad) := by
  exact start_reject (prefixAt i) (!(inputBit i)) (reject_candidate i)

theorem start_commutes (i : Fin 6) (b : Bool) :
    ((pdelta (numericStart i) b).1,
      sourceState ((pdelta (numericStart i) b).2)) =
    step (sourceState (numericStart i)) b := by
  rw [sourceState_numericStart i]
  by_cases hb : b = inputBit i
  · rw [hb, numeric_good, typed_good]
    exact congrArg (fun s : State => (inputBit i, s))
      (sourceState_numericNext i)
  · have hb' : b = !(inputBit i) := by
      cases b <;> cases hi : inputBit i <;> simp_all
    rw [hb', numeric_reject, typed_reject]
    rfl

end Tile.Construction.Passes.Lift.ProbeStart



end

-- source: Tile.Construction.Passes.Lift.ProbeDigits0
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeDigits0

open Tile.Construction.Prefix.State (Word Prefix prefixes bitWord bitWords)

open Tile.Construction.Prefix.Transition (bitOptions bools emptyProbe)

open Tile.Construction.Prefix.ProbeState (State step symbolStep outputSymbol)

open Tile.Construction.Prefix.Q6serGen (PState pdelta pP)

open Tile.Construction.Passes.Lift.ProbeState (sourceState)

theorem take_snoc_getD (w : Word) (n : Nat) (d : Bool)
    (hn : n < w.length) :
    w.take n ++ [w.getD n d] = w.take (n + 1) := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change a :: (w.take n ++ [w.getD n d]) =
            a :: w.take (n + 1)
          exact congrArg (List.cons a) (ih n (by simpa using hn))

theorem bit_of_snoc_prefix (w : Word) (n : Nat) (b : Bool)
    (hn : n < w.length) (hp : w.take n ++ [b] <+: w) :
    b = w.getD n false := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero =>
          change b = a
          obtain ⟨tail, ht⟩ := hp
          change b :: tail = a :: w at ht
          exact (List.cons.inj ht).1
      | succ n =>
          change b = w.getD n false
          apply ih n (by simpa using hn)
          obtain ⟨tail, ht⟩ := hp
          refine ⟨tail, ?_⟩
          change a :: ((w.take n ++ [b]) ++ tail) = a :: w at ht
          exact (List.cons.inj ht).2

theorem prefix_length_lt {words : Finset Word} {u : Word}
    (hu : u ∈ prefixes words) : u.length < 6 := by
  unfold prefixes at hu
  obtain ⟨w, _, hm⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
  rw [← he, List.length_take]
  exact lt_of_le_of_lt (Nat.min_le_left _ _) (Finset.mem_range.mp hn)

def zeros : Nat → Word
  | 0 => []
  | n + 1 => false :: zeros n

theorem getD_zero_stem (k n : Nat) (tail : Word) (d : Bool)
    (hn : n < k) :
    (zeros k ++ tail).getD n d = false := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change (zeros k ++ tail).getD n d = false
          exact ih n (by omega)

theorem word_before (x : Bool) (n : Nat) (d : Bool)
    (hn : n < 4) : (bitWord x).getD n d = false := by
  change (zeros 4 ++ [x, false]).getD n d = false
  exact getD_zero_stem 4 n [x, false] d hn

theorem take_common (x y : Bool) (n : Nat) (hn : n ≤ 4) :
    (bitWord x).take n = (bitWord y).take n := by
  change (zeros 4 ++ [x, false]).take n =
    (zeros 4 ++ [y, false]).take n
  have hn' : n ≤ (zeros 4).length := hn
  simp only [List.take_append_of_le_length hn']

theorem output_bit (x : Bool) :
    outputSymbol true (bitWord x) = bitWord (!x) := by
  cases x <;> rfl

def prefixAt (x : Bool) (i : Fin 6) : Prefix bitWords :=
  ⟨(bitWord x).take i.val, by
    unfold prefixes
    apply Finset.mem_biUnion.mpr
    refine ⟨bitWord x, by cases x <;> simp [bitWords], ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩

theorem prefixAt_length (x : Bool) (i : Fin 6) :
    (prefixAt x i).val.length = i.val := by
  change ((bitWord x).take i.val).length = i.val
  rw [List.length_take]
  change min i.val 6 = i.val
  exact Nat.min_eq_left (Nat.le_of_lt i.isLt)

theorem fullWord_not_prefix (x : Bool) :
    bitWord x ∉ prefixes bitWords := by
  intro hm
  have h := prefix_length_lt hm
  change 6 < 6 at h
  omega

/-- Five shared nodes, then one node for each input payload bit. -/
abbrev Index := Fin 5 ⊕ Bool

def stemPrefix (i : Fin 5) : Prefix bitWords :=
  prefixAt false ⟨i.val, by have := i.isLt; omega⟩

def stemSucc (i : Fin 5) (hi : i.val < 4) : Fin 5 :=
  ⟨i.val + 1, by omega⟩

def prefixOfIndex : Index → Prefix bitWords
  | .inl i => stemPrefix i
  | .inr x => prefixAt x 5

theorem stemPrefix_length (i : Fin 5) :
    (stemPrefix i).val.length = i.val := by
  exact prefixAt_length false ⟨i.val, by have := i.isLt; omega⟩

def numericStem (i : Fin 5) : PState :=
  match i.val with
  | 0 => .p_P_b1_seen0_p
  | 1 => .p_P_b1_seen0_p0
  | 2 => .p_P_b1_seen0_p00
  | 3 => .p_P_b1_seen0_p000
  | _ => .p_P_b1_seen0_p0000

def numericTail : Bool → PState
  | false => .p_P_b1_seen0_p00000
  | true => .p_P_b1_seen0_p00001

def numeric : Index → PState
  | .inl i => numericStem i
  | .inr x => numericTail x

/-- These reduce the given sourceState; its definition is not changed. -/
theorem sourceState_numericStem (i : Fin 5) :
    sourceState (numericStem i) = .digits0 (stemPrefix i) := by
  fin_cases i <;> rfl

theorem sourceState_numericTail (x : Bool) :
    sourceState (numericTail x) = .digits0 (prefixAt x 5) := by
  cases x <;> rfl

theorem sourceState_numeric (j : Index) :
    sourceState (numeric j) = .digits0 (prefixOfIndex j) := by
  cases j with
  | inl i => exact sourceState_numericStem i
  | inr x => exact sourceState_numericTail x

/-- Only the completion destination is translated; no DIGITS1 step is used. -/
theorem sourceState_finish (x : Bool) :
    sourceState (pP (!x) true) = .digits1 (!x) emptyProbe := by
  cases x <;> rfl

/-- The four original accepted shared-stem clauses. -/
theorem numeric_stem_zero (i : Fin 5) (hi : i.val < 4) :
    pdelta (numericStem i) false =
      (false, numericStem (stemSucc i hi)) := by
  rcases i with ⟨n, hn⟩
  change n < 4 at hi
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

/-- The four original rejecting shared-stem clauses. -/
theorem numeric_stem_one (i : Fin 5) (hi : i.val < 4) :
    pdelta (numericStem i) true = (true, .p_BAD) := by
  rcases i with ⟨n, hn⟩
  change n < 4 at hi
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

/-- Both payload clauses accept; the written bit is not the saved input bit. -/
theorem numeric_payload (b : Bool) :
    pdelta (numericStem 4) b = ((!b : Bool), numericTail b) := by
  cases b <;> rfl

theorem numeric_last_zero (x : Bool) :
    pdelta (numericTail x) false = (false, pP (!x) true) := by
  cases x <;> rfl

theorem numeric_last_one (x : Bool) :
    pdelta (numericTail x) true = (true, .p_BAD) := by
  cases x <;> rfl

theorem digits_continue (p : Prefix bitWords) (b o : Bool) (w : Word)
    (hc : (bitOptions.filter fun u => p.val ++ [b] <+: u).head? = some w)
    (hm : p.val ++ [b] ∈ prefixes bitWords)
    (hw : (outputSymbol true w).getD p.val.length b = o) :
    step (.digits0 p) b = (o, .digits0 ⟨p.val ++ [b], hm⟩) := by
  have hw' : ((outputSymbol true w)[p.val.length]?).getD b = o := hw
  simp [step, symbolStep, hc, hm, hw']

theorem digits_finish (p : Prefix bitWords) (b o x : Bool) (w : Word)
    (hc : (bitOptions.filter fun u => p.val ++ [b] <+: u).head? = some w)
    (hm : p.val ++ [b] ∉ prefixes bitWords)
    (hw : (outputSymbol true w).getD p.val.length b = o)
    (hx : w.getD 4 false = x) :
    step (.digits0 p) b = (o, .digits1 (!x) emptyProbe) := by
  have hw' : ((outputSymbol true w)[p.val.length]?).getD b = o := hw
  have hx' : (w[4]?).getD false = x := hx
  simp [step, symbolStep, hc, hm, hw', hx']

theorem digits_reject (p : Prefix bitWords) (b : Bool)
    (hc : (bitOptions.filter fun u => p.val ++ [b] <+: u).head? = none) :
    step (.digits0 p) b = (b, .bad) := by
  simp [step, symbolStep, hc]

theorem stem_extension (x : Bool) (i : Fin 5) (hi : i.val < 4) :
    (stemPrefix i).val ++ [false] = (bitWord x).take (i.val + 1) := by
  change (bitWord false).take i.val ++ [false] =
    (bitWord x).take (i.val + 1)
  calc
    _ = (bitWord x).take i.val ++ [(bitWord x).getD i.val false] := by
      rw [take_common false x i.val (Nat.le_of_lt hi),
        word_before x i.val false hi]
    _ = _ := take_snoc_getD (bitWord x) i.val false (by
      change i.val < 6
      have := i.isLt
      omega)

theorem stem_candidate (x : Bool) (i : Fin 5) (hi : i.val < 4) :
    (stemPrefix i).val ++ [false] <+: bitWord x := by
  rw [stem_extension x i hi]
  exact ⟨(bitWord x).drop (i.val + 1), List.take_append_drop _ _⟩

theorem stem_reject (x : Bool) (i : Fin 5) (hi : i.val < 4) :
    ¬ ((stemPrefix i).val ++ [true] <+: bitWord x) := by
  intro hp
  change (bitWord false).take i.val ++ [true] <+: bitWord x at hp
  rw [take_common false x i.val (Nat.le_of_lt hi)] at hp
  have he : true = (bitWord x).getD i.val false :=
    bit_of_snoc_prefix (bitWord x) i.val true (by
      change i.val < 6
      have := i.isLt
      omega) hp
  rw [word_before x i.val false hi] at he
  cases he

theorem typed_stem_zero (i : Fin 5) (hi : i.val < 4) :
    step (.digits0 (stemPrefix i)) false =
      (false, .digits0 (stemPrefix (stemSucc i hi))) := by
  have hc :
      (bitOptions.filter fun u => (stemPrefix i).val ++ [false] <+: u).head? =
        some (bitWord false) := by
    have h0 := stem_candidate false i hi
    have h1 := stem_candidate true i hi
    simp [bitOptions, bools, h0, h1]
  have he : (stemPrefix i).val ++ [false] =
      (stemPrefix (stemSucc i hi)).val := stem_extension false i hi
  have hm : (stemPrefix i).val ++ [false] ∈ prefixes bitWords := by
    rw [he]
    exact (stemPrefix (stemSucc i hi)).property
  have hw : (outputSymbol true (bitWord false)).getD
      (stemPrefix i).val.length false = false := by
    rw [output_bit, stemPrefix_length]
    exact word_before true i.val false hi
  have hs := digits_continue (stemPrefix i) false false (bitWord false) hc hm hw
  have hp : (⟨(stemPrefix i).val ++ [false], hm⟩ : Prefix bitWords) =
      stemPrefix (stemSucc i hi) := Subtype.ext he
  rw [hp] at hs
  exact hs

theorem typed_stem_one (i : Fin 5) (hi : i.val < 4) :
    step (.digits0 (stemPrefix i)) true = (true, .bad) := by
  refine digits_reject (stemPrefix i) true ?_
  have h0 := stem_reject false i hi
  have h1 := stem_reject true i hi
  simp [bitOptions, bools, h0, h1]

theorem payload_prefix_iff (b x : Bool) :
    (stemPrefix (4 : Fin 5)).val ++ [b] <+: bitWord x ↔ b = x := by
  constructor
  · intro hp
    exact bit_of_snoc_prefix (bitWord x) 4 b (by
      change 4 < 6
      omega) hp
  · rintro rfl
    exact ⟨[false], rfl⟩

theorem payload_head (b : Bool) :
    (bitOptions.filter fun u => (stemPrefix (4 : Fin 5)).val ++ [b] <+: u).head? =
      some (bitWord b) := by
  cases b <;> simp [bitOptions, bools, payload_prefix_iff]

/-- Both branches are valid, and the next prefix records b, not !b. -/
theorem typed_payload (b : Bool) :
    step (.digits0 (stemPrefix 4)) b =
      ((!b : Bool), .digits0 (prefixAt b 5)) := by
  refine digits_continue (stemPrefix 4) b (!b) (bitWord b)
    (payload_head b) (prefixAt b 5).property ?_
  rw [output_bit, stemPrefix_length]
  rfl

theorem last_prefix_iff (x b y : Bool) :
    (prefixAt x (5 : Fin 6)).val ++ [b] <+: bitWord y ↔
      x = y ∧ b = false := by
  constructor
  · rintro ⟨tail, ht⟩
    change false :: false :: false :: false :: x :: b :: tail =
      false :: false :: false :: false :: y :: false :: [] at ht
    have h1 := (List.cons.inj ht).2
    have h2 := (List.cons.inj h1).2
    have h3 := (List.cons.inj h2).2
    have h4 := (List.cons.inj h3).2
    exact ⟨(List.cons.inj h4).1,
      (List.cons.inj (List.cons.inj h4).2).1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], rfl⟩

theorem last_head_zero (x : Bool) :
    (bitOptions.filter fun u => (prefixAt x (5 : Fin 6)).val ++ [false] <+: u).head? =
      some (bitWord x) := by
  cases x <;> simp [bitOptions, bools, last_prefix_iff]

theorem last_head_one (x : Bool) :
    (bitOptions.filter fun u => (prefixAt x (5 : Fin 6)).val ++ [true] <+: u).head? =
      none := by
  simp [bitOptions, bools, last_prefix_iff]

theorem typed_last_zero (x : Bool) :
    step (.digits0 (prefixAt x 5)) false =
      (false, .digits1 (!x) emptyProbe) := by
  refine digits_finish (prefixAt x 5) false false x (bitWord x)
    (last_head_zero x) ?_ ?_ rfl
  · change bitWord x ∉ prefixes bitWords
    exact fullWord_not_prefix x
  · rw [output_bit, prefixAt_length]
    rfl

theorem typed_last_one (x : Bool) :
    step (.digits0 (prefixAt x 5)) true = (true, .bad) := by
  exact digits_reject (prefixAt x 5) true (last_head_one x)

theorem digits0_commutes (j : Index) (b : Bool) :
    ((pdelta (numeric j) b).1,
      sourceState ((pdelta (numeric j) b).2)) =
    step (sourceState (numeric j)) b := by
  rw [sourceState_numeric j]
  cases j with
  | inl i =>
      change ((pdelta (numericStem i) b).1,
        sourceState ((pdelta (numericStem i) b).2)) =
          step (.digits0 (stemPrefix i)) b
      by_cases hi : i.val < 4
      · cases b with
        | false =>
            rw [numeric_stem_zero i hi, typed_stem_zero i hi]
            exact congrArg (fun s : State => (false, s))
              (sourceState_numericStem (stemSucc i hi))
        | true =>
            rw [numeric_stem_one i hi, typed_stem_one i hi]
            rfl
      · have he : i = (4 : Fin 5) := Fin.ext (by have := i.isLt; omega)
        subst i
        rw [numeric_payload, typed_payload]
        exact congrArg (fun s : State => ((!b : Bool), s))
          (sourceState_numericTail b)
  | inr x =>
      change ((pdelta (numericTail x) b).1,
        sourceState ((pdelta (numericTail x) b).2)) =
          step (.digits0 (prefixAt x 5)) b
      cases b with
      | false =>
          rw [numeric_last_zero, typed_last_zero]
          exact congrArg (fun s : State => (false, s)) (sourceState_finish x)
      | true =>
          rw [numeric_last_one, typed_last_one]
          rfl

end Tile.Construction.Passes.Lift.ProbeDigits0



end

-- source: Tile.Construction.Passes.Lift.ProbeDigits1
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeDigits1

open Tile.Construction.Prefix.State (Word Prefix prefixes bitWord bitWords separatorWord bitOrZeroSeparator)

open Tile.Construction.Prefix.Transition (bitOrZeroSeparatorOptions emptyProbe emptyEnd isBit)

open Tile.Construction.Prefix.ProbeState (State step symbolStep outputSymbol)

open Tile.Construction.Prefix.Q6serGen (PState pdelta pP pE)

open Tile.Construction.Passes.Lift.ProbeState (sourceState sourceState_pE)

theorem take_snoc_getD (w : Word) (n : Nat) (d : Bool)
    (hn : n < w.length) :
    w.take n ++ [w.getD n d] = w.take (n + 1) := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change a :: (w.take n ++ [w.getD n d]) =
            a :: w.take (n + 1)
          exact congrArg (List.cons a) (ih n (by simpa using hn))

theorem bit_of_snoc_prefix (w : Word) (n : Nat) (b : Bool)
    (hn : n < w.length) (hp : w.take n ++ [b] <+: w) :
    b = w.getD n false := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero =>
          change b = a
          obtain ⟨tail, ht⟩ := hp
          change b :: tail = a :: w at ht
          exact (List.cons.inj ht).1
      | succ n =>
          change b = w.getD n false
          apply ih n (by simpa using hn)
          obtain ⟨tail, ht⟩ := hp
          refine ⟨tail, ?_⟩
          change a :: ((w.take n ++ [b]) ++ tail) = a :: w at ht
          exact (List.cons.inj ht).2

theorem prefix_length_lt {words : Finset Word} {u : Word}
    (hu : u ∈ prefixes words) : u.length < 6 := by
  unfold prefixes at hu
  obtain ⟨w, _, hm⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
  rw [← he, List.length_take]
  exact lt_of_le_of_lt (Nat.min_le_left _ _) (Finset.mem_range.mp hn)

theorem fullWord_not_prefix (w : Word) (hw : w.length = 6) :
    w ∉ prefixes bitOrZeroSeparator := by
  intro hm
  have ht := prefix_length_lt hm
  rw [hw] at ht
  omega

def zeros : Nat → Word
  | 0 => []
  | n + 1 => false :: zeros n

theorem getD_zero_stem (k n : Nat) (tail : Word) (d : Bool)
    (hn : n < k) :
    (zeros k ++ tail).getD n d = false := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change (zeros k ++ tail).getD n d = false
          exact ih n (by omega)

/-- A list abbreviation only: bitWord x has tag false, and the permitted
separator has tag true and payload false. -/
def framedWord (tag digit : Bool) : Word :=
  [false, false, false, tag, digit, false]

theorem framed_before (tag digit : Bool) (n : Nat) (d : Bool)
    (hn : n < 3) : (framedWord tag digit).getD n d = false := by
  change (zeros 3 ++ [tag, digit, false]).getD n d = false
  exact getD_zero_stem 3 n [tag, digit, false] d hn

theorem take_common (tag digit otherTag otherDigit : Bool)
    (n : Nat) (hn : n ≤ 3) :
    (framedWord tag digit).take n =
      (framedWord otherTag otherDigit).take n := by
  change (zeros 3 ++ [tag, digit, false]).take n =
    (zeros 3 ++ [otherTag, otherDigit, false]).take n
  have hn' : n ≤ (zeros 3).length := hn
  simp only [List.take_append_of_le_length hn']

theorem output_bit (borrow x : Bool) :
    outputSymbol borrow (bitWord x) = bitWord (x != borrow) := by
  cases borrow <;> cases x <;> rfl

theorem output_separator (borrow : Bool) :
    outputSymbol borrow (separatorWord false) = separatorWord false := rfl

theorem isBit_bit (x : Bool) : isBit (bitWord x) = true := by
  cases x <;> rfl

theorem isBit_separator : isBit (separatorWord false) = false := rfl

def prefixFromWord (w : Word) (hw : w ∈ bitOrZeroSeparator)
    (i : Fin 6) : Prefix bitOrZeroSeparator :=
  ⟨w.take i.val, by
    unfold prefixes
    apply Finset.mem_biUnion.mpr
    refine ⟨w, hw, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩

def digitPrefix (x : Bool) (i : Fin 6) : Prefix bitOrZeroSeparator :=
  prefixFromWord (bitWord x)
    (by cases x <;> simp [bitOrZeroSeparator, bitWords]) i

def separatorPrefix (i : Fin 6) : Prefix bitOrZeroSeparator :=
  prefixFromWord (separatorWord false) (by simp [bitOrZeroSeparator]) i

theorem digitPrefix_length (x : Bool) (i : Fin 6) :
    (digitPrefix x i).val.length = i.val := by
  change ((bitWord x).take i.val).length = i.val
  rw [List.length_take]
  change min i.val 6 = i.val
  exact Nat.min_eq_left (Nat.le_of_lt i.isLt)

theorem separatorPrefix_length (i : Fin 6) :
    (separatorPrefix i).val.length = i.val := by
  change ((separatorWord false).take i.val).length = i.val
  rw [List.length_take]
  change min i.val 6 = i.val
  exact Nat.min_eq_left (Nat.le_of_lt i.isLt)

/-- Four shared nodes; two branch nodes; two digit tails; one separator tail. -/
inductive Index where
  | stem (i : Fin 4)
  | branch (tag : Bool)
  | bitLast (digit : Bool)
  | separatorLast
  deriving DecidableEq

def stemPrefix (i : Fin 4) : Prefix bitOrZeroSeparator :=
  digitPrefix false ⟨i.val, by have := i.isLt; omega⟩

def stemSucc (i : Fin 4) (hi : i.val < 3) : Fin 4 :=
  ⟨i.val + 1, by omega⟩

def branchPrefix : Bool → Prefix bitOrZeroSeparator
  | false => digitPrefix false 4
  | true => separatorPrefix 4

def prefixOfIndex : Index → Prefix bitOrZeroSeparator
  | .stem i => stemPrefix i
  | .branch tag => branchPrefix tag
  | .bitLast x => digitPrefix x 5
  | .separatorLast => separatorPrefix 5

theorem stemPrefix_length (i : Fin 4) :
    (stemPrefix i).val.length = i.val := by
  exact digitPrefix_length false ⟨i.val, by have := i.isLt; omega⟩

theorem branchPrefix_length (tag : Bool) :
    (branchPrefix tag).val.length = 4 := by
  cases tag <;> rfl

def numericStem (borrow : Bool) (i : Fin 4) : PState :=
  match borrow, i.val with
  | false, 0 => .p_P_b0_seen1_p
  | false, 1 => .p_P_b0_seen1_p0
  | false, 2 => .p_P_b0_seen1_p00
  | false, _ => .p_P_b0_seen1_p000
  | true, 0 => .p_P_b1_seen1_p
  | true, 1 => .p_P_b1_seen1_p0
  | true, 2 => .p_P_b1_seen1_p00
  | true, _ => .p_P_b1_seen1_p000

def numericBranch : Bool → Bool → PState
  | false, false => .p_P_b0_seen1_p0000
  | false, true => .p_P_b0_seen1_p0001
  | true, false => .p_P_b1_seen1_p0000
  | true, true => .p_P_b1_seen1_p0001

def numericTail : Bool → Bool → PState
  | false, false => .p_P_b0_seen1_p00000
  | false, true => .p_P_b0_seen1_p00001
  | true, false => .p_P_b1_seen1_p00000
  | true, true => .p_P_b1_seen1_p00001

def numericSeparatorLast : Bool → PState
  | false => .p_P_b0_seen1_p00010
  | true => .p_P_b1_seen1_p00010

def numeric (borrow : Bool) : Index → PState
  | .stem i => numericStem borrow i
  | .branch tag => numericBranch borrow tag
  | .bitLast x => numericTail borrow x
  | .separatorLast => numericSeparatorLast borrow

/-- These equations reduce the imported constructor interpretation itself. -/
theorem sourceState_numericStem (borrow : Bool) (i : Fin 4) :
    sourceState (numericStem borrow i) = .digits1 borrow (stemPrefix i) := by
  cases borrow <;> fin_cases i <;> rfl

theorem sourceState_numericBranch (borrow tag : Bool) :
    sourceState (numericBranch borrow tag) =
      .digits1 borrow (branchPrefix tag) := by
  cases borrow <;> cases tag <;> rfl

theorem sourceState_numericTail (borrow x : Bool) :
    sourceState (numericTail borrow x) = .digits1 borrow (digitPrefix x 5) := by
  cases borrow <;> cases x <;> rfl

theorem sourceState_numericSeparatorLast (borrow : Bool) :
    sourceState (numericSeparatorLast borrow) =
      .digits1 borrow (separatorPrefix 5) := by
  cases borrow <;> rfl

theorem sourceState_numeric (borrow : Bool) (j : Index) :
    sourceState (numeric borrow j) = .digits1 borrow (prefixOfIndex j) := by
  cases j with
  | stem i => exact sourceState_numericStem borrow i
  | branch tag => exact sourceState_numericBranch borrow tag
  | bitLast x => exact sourceState_numericTail borrow x
  | separatorLast => exact sourceState_numericSeparatorLast borrow

/-- Only entry states have an empty prefix. -/
theorem sourceState_finish (borrow : Bool) :
    sourceState (pP borrow true) = .digits1 borrow emptyProbe := by
  cases borrow <;> rfl

theorem numeric_stem_zero (borrow : Bool) (i : Fin 4) (hi : i.val < 3) :
    pdelta (numericStem borrow i) false =
      (false, numericStem borrow (stemSucc i hi)) := by
  rcases i with ⟨n, hn⟩
  change n < 3 at hi
  have hc : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> cases borrow <;> rfl

theorem numeric_stem_one (borrow : Bool) (i : Fin 4) (hi : i.val < 3) :
    pdelta (numericStem borrow i) true = (true, .p_BAD) := by
  rcases i with ⟨n, hn⟩
  change n < 3 at hi
  have hc : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> cases borrow <;> rfl

theorem numeric_branch (borrow b : Bool) :
    pdelta (numericStem borrow 3) b = (b, numericBranch borrow b) := by
  cases borrow <;> cases b <;> rfl

theorem numeric_payload (borrow b : Bool) :
    pdelta (numericBranch borrow false) b =
      ((b != borrow : Bool), numericTail borrow b) := by
  cases borrow <;> cases b <;> rfl

theorem numeric_last_zero (borrow x : Bool) :
    pdelta (numericTail borrow x) false =
      (false, pP (borrow && (!x : Bool)) true) := by
  cases borrow <;> cases x <;> rfl

theorem numeric_last_one (borrow x : Bool) :
    pdelta (numericTail borrow x) true = (true, .p_BAD) := by
  cases borrow <;> cases x <;> rfl

theorem numeric_separator_zero (borrow : Bool) :
    pdelta (numericBranch borrow true) false =
      (false, numericSeparatorLast borrow) := by
  cases borrow <;> rfl

theorem numeric_separator_one (borrow : Bool) :
    pdelta (numericBranch borrow true) true = (true, .p_BAD) := by
  cases borrow <;> rfl

theorem numeric_separator_last_zero (borrow : Bool) :
    pdelta (numericSeparatorLast borrow) false = (false, pE borrow) := by
  cases borrow <;> rfl

theorem numeric_separator_last_one (borrow : Bool) :
    pdelta (numericSeparatorLast borrow) true = (true, .p_BAD) := by
  cases borrow <;> rfl

theorem digits_continue (borrow : Bool) (p : Prefix bitOrZeroSeparator)
    (b o : Bool) (w : Word)
    (hc : (bitOrZeroSeparatorOptions.filter fun u =>
      p.val ++ [b] <+: u).head? = some w)
    (hm : p.val ++ [b] ∈ prefixes bitOrZeroSeparator)
    (hw : (outputSymbol borrow w).getD p.val.length b = o) :
    step (.digits1 borrow p) b =
      (o, .digits1 borrow ⟨p.val ++ [b], hm⟩) := by
  have hw' : ((outputSymbol borrow w)[p.val.length]?).getD b = o := hw
  simp [step, symbolStep, hc, hm, hw']

theorem digits_finish_bit (borrow : Bool)
    (p : Prefix bitOrZeroSeparator) (b o x : Bool) (w : Word)
    (hc : (bitOrZeroSeparatorOptions.filter fun u =>
      p.val ++ [b] <+: u).head? = some w)
    (hm : p.val ++ [b] ∉ prefixes bitOrZeroSeparator)
    (hw : (outputSymbol borrow w).getD p.val.length b = o)
    (hb : isBit w = true) (hx : w.getD 4 false = x) :
    step (.digits1 borrow p) b =
      (o, .digits1 (borrow && (!x : Bool)) emptyProbe) := by
  have hw' : ((outputSymbol borrow w)[p.val.length]?).getD b = o := hw
  have hx' : (w[4]?).getD false = x := hx
  simp [step, symbolStep, hc, hm, hw', hb, hx']

theorem digits_finish_separator (borrow : Bool)
    (p : Prefix bitOrZeroSeparator) (b o : Bool) (w : Word)
    (hc : (bitOrZeroSeparatorOptions.filter fun u =>
      p.val ++ [b] <+: u).head? = some w)
    (hm : p.val ++ [b] ∉ prefixes bitOrZeroSeparator)
    (hw : (outputSymbol borrow w).getD p.val.length b = o)
    (hb : isBit w = false) :
    step (.digits1 borrow p) b = (o, .ending borrow emptyEnd) := by
  have hw' : ((outputSymbol borrow w)[p.val.length]?).getD b = o := hw
  simp [step, symbolStep, hc, hm, hw', hb]

theorem digits_reject (borrow : Bool) (p : Prefix bitOrZeroSeparator)
    (b : Bool)
    (hc : (bitOrZeroSeparatorOptions.filter fun u =>
      p.val ++ [b] <+: u).head? = none) :
    step (.digits1 borrow p) b = (b, .bad) := by
  simp [step, symbolStep, hc]

theorem stem_extension (tag digit : Bool) (i : Fin 4)
    (hi : i.val < 3) :
    (stemPrefix i).val ++ [false] =
      (framedWord tag digit).take (i.val + 1) := by
  change (framedWord false false).take i.val ++ [false] =
    (framedWord tag digit).take (i.val + 1)
  calc
    _ = (framedWord tag digit).take i.val ++
        [(framedWord tag digit).getD i.val false] := by
      rw [take_common false false tag digit i.val (Nat.le_of_lt hi),
        framed_before tag digit i.val false hi]
    _ = _ := take_snoc_getD (framedWord tag digit) i.val false (by
      change i.val < 6
      have := i.isLt
      omega)

theorem stem_candidate (tag digit : Bool) (i : Fin 4)
    (hi : i.val < 3) :
    (stemPrefix i).val ++ [false] <+: framedWord tag digit := by
  rw [stem_extension tag digit i hi]
  exact ⟨(framedWord tag digit).drop (i.val + 1),
    List.take_append_drop _ _⟩

theorem stem_reject (tag digit : Bool) (i : Fin 4)
    (hi : i.val < 3) :
    ¬ ((stemPrefix i).val ++ [true] <+: framedWord tag digit) := by
  intro hp
  change (framedWord false false).take i.val ++ [true] <+:
    framedWord tag digit at hp
  rw [take_common false false tag digit i.val (Nat.le_of_lt hi)] at hp
  have he : true = (framedWord tag digit).getD i.val false :=
    bit_of_snoc_prefix (framedWord tag digit) i.val true (by
      change i.val < 6
      have := i.isLt
      omega) hp
  rw [framed_before tag digit i.val false hi] at he
  cases he

theorem typed_stem_zero (borrow : Bool) (i : Fin 4) (hi : i.val < 3) :
    step (.digits1 borrow (stemPrefix i)) false =
      (false, .digits1 borrow (stemPrefix (stemSucc i hi))) := by
  have hc : (bitOrZeroSeparatorOptions.filter fun u =>
      (stemPrefix i).val ++ [false] <+: u).head? = some (bitWord false) := by
    change (([framedWord false false, framedWord false true,
      framedWord true false] : List Word).filter fun u =>
        (stemPrefix i).val ++ [false] <+: u).head? =
          some (framedWord false false)
    have h0 := stem_candidate false false i hi
    have h1 := stem_candidate false true i hi
    have hs := stem_candidate true false i hi
    simp [h0, h1, hs]
  have he : (stemPrefix i).val ++ [false] =
      (stemPrefix (stemSucc i hi)).val := stem_extension false false i hi
  have hm : (stemPrefix i).val ++ [false] ∈ prefixes bitOrZeroSeparator := by
    rw [he]
    exact (stemPrefix (stemSucc i hi)).property
  have hw : (outputSymbol borrow (bitWord false)).getD
      (stemPrefix i).val.length false = false := by
    rw [output_bit, stemPrefix_length]
    exact framed_before false (false != borrow) i.val false hi
  have hs := digits_continue borrow (stemPrefix i) false false
    (bitWord false) hc hm hw
  have hp : (⟨(stemPrefix i).val ++ [false], hm⟩ :
      Prefix bitOrZeroSeparator) = stemPrefix (stemSucc i hi) := Subtype.ext he
  rw [hp] at hs
  exact hs

theorem typed_stem_one (borrow : Bool) (i : Fin 4) (hi : i.val < 3) :
    step (.digits1 borrow (stemPrefix i)) true = (true, .bad) := by
  refine digits_reject borrow (stemPrefix i) true ?_
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (stemPrefix i).val ++ [true] <+: u).head? = none
  have h0 := stem_reject false false i hi
  have h1 := stem_reject false true i hi
  have hs := stem_reject true false i hi
  simp [h0, h1, hs]

theorem branch_prefix_iff (b tag digit : Bool) :
    (stemPrefix (3 : Fin 4)).val ++ [b] <+: framedWord tag digit ↔
      b = tag := by
  constructor
  · intro hp
    exact bit_of_snoc_prefix (framedWord tag digit) 3 b (by
      change 3 < 6
      omega) hp
  · rintro rfl
    exact ⟨[digit, false], rfl⟩

theorem payload_prefix_iff (tag b otherTag digit : Bool) :
    (framedWord tag false).take 4 ++ [b] <+: framedWord otherTag digit ↔
      tag = otherTag ∧ b = digit := by
  constructor
  · rintro ⟨tail, ht⟩
    change false :: false :: false :: tag :: b :: tail =
      false :: false :: false :: otherTag :: digit :: false :: [] at ht
    have h1 := (List.cons.inj ht).2
    have h2 := (List.cons.inj h1).2
    have h3 := (List.cons.inj h2).2
    exact ⟨(List.cons.inj h3).1,
      (List.cons.inj (List.cons.inj h3).2).1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[false], rfl⟩

theorem last_prefix_iff (tag digit b otherTag otherDigit : Bool) :
    (framedWord tag digit).take 5 ++ [b] <+:
        framedWord otherTag otherDigit ↔
      tag = otherTag ∧ digit = otherDigit ∧ b = false := by
  constructor
  · rintro ⟨tail, ht⟩
    change false :: false :: false :: tag :: digit :: b :: tail =
      false :: false :: false :: otherTag :: otherDigit :: false :: [] at ht
    have h1 := (List.cons.inj ht).2
    have h2 := (List.cons.inj h1).2
    have h3 := (List.cons.inj h2).2
    have h4 := (List.cons.inj h3).2
    have h5 := (List.cons.inj h4).2
    exact ⟨(List.cons.inj h3).1, (List.cons.inj h4).1,
      (List.cons.inj h5).1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl⟩

theorem branch_head (b : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (stemPrefix (3 : Fin 4)).val ++ [b] <+: u).head? =
        some (if b then separatorWord false else bitWord false) := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (stemPrefix (3 : Fin 4)).val ++ [b] <+: u).head? =
        some (if b then framedWord true false else framedWord false false)
  cases b <;> simp [branch_prefix_iff]

theorem payload_head (b : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (branchPrefix false).val ++ [b] <+: u).head? = some (bitWord b) := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (framedWord false false).take 4 ++ [b] <+: u).head? =
        some (framedWord false b)
  cases b <;> simp [payload_prefix_iff]

theorem last_head_zero (x : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (digitPrefix x (5 : Fin 6)).val ++ [false] <+: u).head? =
        some (bitWord x) := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (framedWord false x).take 5 ++ [false] <+: u).head? =
        some (framedWord false x)
  cases x <;> simp [last_prefix_iff]

theorem last_head_one (x : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (digitPrefix x (5 : Fin 6)).val ++ [true] <+: u).head? = none := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (framedWord false x).take 5 ++ [true] <+: u).head? = none
  simp [last_prefix_iff]

theorem separator_payload_head (b : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (branchPrefix true).val ++ [b] <+: u).head? =
        (if b then none else some (separatorWord false)) := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (framedWord true false).take 4 ++ [b] <+: u).head? =
        (if b then none else some (framedWord true false))
  cases b <;> simp [payload_prefix_iff]

theorem separator_last_head (b : Bool) :
    (bitOrZeroSeparatorOptions.filter fun u =>
      (separatorPrefix (5 : Fin 6)).val ++ [b] <+: u).head? =
        (if b then none else some (separatorWord false)) := by
  change (([framedWord false false, framedWord false true,
    framedWord true false] : List Word).filter fun u =>
      (framedWord true false).take 5 ++ [b] <+: u).head? =
        (if b then none else some (framedWord true false))
  cases b <;> simp [last_prefix_iff]

/-- The fourth input bit is copied and selects the branch. -/
theorem typed_branch (borrow b : Bool) :
    step (.digits1 borrow (stemPrefix 3)) b =
      (b, .digits1 borrow (branchPrefix b)) := by
  cases b with
  | false =>
      refine digits_continue borrow (stemPrefix 3) false false (bitWord false)
        (branch_head false) (branchPrefix false).property ?_
      rw [output_bit, stemPrefix_length]
      rfl
  | true =>
      refine digits_continue borrow (stemPrefix 3) true true (separatorWord false)
        (branch_head true) (branchPrefix true).property ?_
      rw [output_separator, stemPrefix_length]
      rfl

/-- The output is XOR with borrow; the prefix saves the original input. -/
theorem typed_payload (borrow b : Bool) :
    step (.digits1 borrow (branchPrefix false)) b =
      ((b != borrow : Bool), .digits1 borrow (digitPrefix b 5)) := by
  refine digits_continue borrow (branchPrefix false) b (b != borrow) (bitWord b)
    (payload_head b) (digitPrefix b 5).property ?_
  rw [output_bit, branchPrefix_length]
  rfl

/-- Completing a digit resets the prefix and updates the pending borrow. -/
theorem typed_last_zero (borrow x : Bool) :
    step (.digits1 borrow (digitPrefix x 5)) false =
      (false, .digits1 (borrow && (!x : Bool)) emptyProbe) := by
  refine digits_finish_bit borrow (digitPrefix x 5) false false x (bitWord x)
    (last_head_zero x) ?_ ?_ (isBit_bit x) rfl
  · change bitWord x ∉ prefixes bitOrZeroSeparator
    exact fullWord_not_prefix (bitWord x) rfl
  · rw [output_bit, digitPrefix_length]
    rfl

theorem typed_last_one (borrow x : Bool) :
    step (.digits1 borrow (digitPrefix x 5)) true = (true, .bad) := by
  exact digits_reject borrow (digitPrefix x 5) true (last_head_one x)

theorem typed_separator_zero (borrow : Bool) :
    step (.digits1 borrow (branchPrefix true)) false =
      (false, .digits1 borrow (separatorPrefix 5)) := by
  refine digits_continue borrow (branchPrefix true) false false
    (separatorWord false) (separator_payload_head false)
    (separatorPrefix 5).property ?_
  rw [output_separator, branchPrefix_length]
  rfl

theorem typed_separator_one (borrow : Bool) :
    step (.digits1 borrow (branchPrefix true)) true = (true, .bad) := by
  exact digits_reject borrow (branchPrefix true) true (separator_payload_head true)

/-- Completing the separator enters END with the same borrow. -/
theorem typed_separator_last_zero (borrow : Bool) :
    step (.digits1 borrow (separatorPrefix 5)) false =
      (false, .ending borrow emptyEnd) := by
  refine digits_finish_separator borrow (separatorPrefix 5) false false
    (separatorWord false) (separator_last_head false) ?_ ?_ isBit_separator
  · change separatorWord false ∉ prefixes bitOrZeroSeparator
    exact fullWord_not_prefix (separatorWord false) rfl
  · rw [output_separator, separatorPrefix_length]
    rfl

theorem typed_separator_last_one (borrow : Bool) :
    step (.digits1 borrow (separatorPrefix 5)) true = (true, .bad) := by
  exact digits_reject borrow (separatorPrefix 5) true (separator_last_head true)

theorem digits1_commutes (borrow : Bool) (j : Index) (b : Bool) :
    ((pdelta (numeric borrow j) b).1,
      sourceState ((pdelta (numeric borrow j) b).2)) =
    step (sourceState (numeric borrow j)) b := by
  rw [sourceState_numeric borrow j]
  cases j with
  | stem i =>
      change ((pdelta (numericStem borrow i) b).1,
        sourceState ((pdelta (numericStem borrow i) b).2)) =
          step (.digits1 borrow (stemPrefix i)) b
      by_cases hi : i.val < 3
      · cases b with
        | false =>
            rw [numeric_stem_zero borrow i hi, typed_stem_zero borrow i hi]
            exact congrArg (fun s : State => (false, s))
              (sourceState_numericStem borrow (stemSucc i hi))
        | true =>
            rw [numeric_stem_one borrow i hi, typed_stem_one borrow i hi]
            rfl
      · have he : i = (3 : Fin 4) := Fin.ext (by have := i.isLt; omega)
        subst i
        rw [numeric_branch, typed_branch]
        exact congrArg (fun s : State => (b, s))
          (sourceState_numericBranch borrow b)
  | branch tag =>
      change ((pdelta (numericBranch borrow tag) b).1,
        sourceState ((pdelta (numericBranch borrow tag) b).2)) =
          step (.digits1 borrow (branchPrefix tag)) b
      cases tag with
      | false =>
          rw [numeric_payload, typed_payload]
          exact congrArg (fun s : State => ((b != borrow : Bool), s))
            (sourceState_numericTail borrow b)
      | true =>
          cases b with
          | false =>
              rw [numeric_separator_zero, typed_separator_zero]
              exact congrArg (fun s : State => (false, s))
                (sourceState_numericSeparatorLast borrow)
          | true =>
              rw [numeric_separator_one, typed_separator_one]
              rfl
  | bitLast x =>
      change ((pdelta (numericTail borrow x) b).1,
        sourceState ((pdelta (numericTail borrow x) b).2)) =
          step (.digits1 borrow (digitPrefix x 5)) b
      cases b with
      | false =>
          rw [numeric_last_zero, typed_last_zero]
          exact congrArg (fun s : State => (false, s))
            (sourceState_finish (borrow && (!x : Bool)))
      | true =>
          rw [numeric_last_one, typed_last_one]
          rfl
  | separatorLast =>
      change ((pdelta (numericSeparatorLast borrow) b).1,
        sourceState ((pdelta (numericSeparatorLast borrow) b).2)) =
          step (.digits1 borrow (separatorPrefix 5)) b
      cases b with
      | false =>
          rw [numeric_separator_last_zero, typed_separator_last_zero]
          exact congrArg (fun s : State => (false, s)) (sourceState_pE borrow)
      | true =>
          rw [numeric_separator_last_one, typed_separator_last_one]
          rfl

end Tile.Construction.Passes.Lift.ProbeDigits1



end

-- source: Tile.Construction.Passes.Lift.ProbeControl
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeControl

open ProbeState (sourceState)

/-- The original header step agrees on both emitted bit and next state. -/
theorem initial_step (b : Bool) :
    ((Tile.Construction.Prefix.Q6serGen.pdelta Tile.Construction.Prefix.Q6serGen.pInitial b).1,
      sourceState (Tile.Construction.Prefix.Q6serGen.pdelta
          Tile.Construction.Prefix.Q6serGen.pInitial b).2) =
    Tile.Construction.Prefix.ProbeState.step (sourceState
        Tile.Construction.Prefix.Q6serGen.pInitial) b := by
  cases b <;> rfl

/-- The original rejecting control state copies its bit and stays BAD. -/
theorem bad_step (b : Bool) :
    ((Tile.Construction.Prefix.Q6serGen.pdelta .p_BAD b).1,
        sourceState (Tile.Construction.Prefix.Q6serGen.pdelta .p_BAD b).2) =
    Tile.Construction.Prefix.ProbeState.step (sourceState .p_BAD) b := by
  cases b <;> rfl

/-- Both completed PROBE controls reject another bit in the same way as the
unchanged typed source driver. -/
theorem done_step (borrow b : Bool) :
    ((Tile.Construction.Prefix.Q6serGen.pdelta (Tile.Construction.Prefix.Q6serGen.pDone borrow)
        b).1,
      sourceState (Tile.Construction.Prefix.Q6serGen.pdelta
          (Tile.Construction.Prefix.Q6serGen.pDone borrow) b).2) =
    Tile.Construction.Prefix.ProbeState.step (sourceState
        (Tile.Construction.Prefix.Q6serGen.pDone borrow)) b := by
  cases borrow <;> cases b <;> rfl

end Tile.Construction.Passes.Lift.ProbeControl



end

-- source: Tile.Construction.Passes.Lift.ProbeEnd
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeEnd

open Tile.Construction.Prefix.State (Word Prefix prefixes endWord endWords)

open Tile.Construction.Prefix.ProbeState (State step symbolStep)

open Tile.Construction.Prefix.Q6serGen (PState pdelta pDone)

open Tile.Construction.Passes.Lift.ProbeState (sourceState sourceState_pDone)

theorem take_snoc_getD (w : Word) (n : Nat) (d : Bool)
    (hn : n < w.length) :
    w.take n ++ [w.getD n d] = w.take (n + 1) := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change a :: (w.take n ++ [w.getD n d]) =
            a :: w.take (n + 1)
          exact congrArg (List.cons a) (ih n (by simpa using hn))

theorem getD_default_irrelevant (w : Word) (n : Nat)
    (d e : Bool) (hn : n < w.length) :
    w.getD n d = w.getD n e := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero => rfl
      | succ n =>
          change w.getD n d = w.getD n e
          exact ih n (by simpa using hn)

theorem bit_of_snoc_prefix (w : Word) (n : Nat) (b : Bool)
    (hn : n < w.length) (hp : w.take n ++ [b] <+: w) :
    b = w.getD n false := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a w ih =>
      cases n with
      | zero =>
          change b = a
          obtain ⟨tail, ht⟩ := hp
          change b :: tail = a :: w at ht
          exact (List.cons.inj ht).1
      | succ n =>
          change b = w.getD n false
          apply ih n (by simpa using hn)
          obtain ⟨tail, ht⟩ := hp
          refine ⟨tail, ?_⟩
          change a :: ((w.take n ++ [b]) ++ tail) = a :: w at ht
          exact (List.cons.inj ht).2

theorem prefix_length_lt {words : Finset Word} {u : Word}
    (hu : u ∈ prefixes words) : u.length < 6 := by
  unfold prefixes at hu
  obtain ⟨w, _, hm⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hm
  rw [← he, List.length_take]
  exact lt_of_le_of_lt (Nat.min_le_left _ _) (Finset.mem_range.mp hn)

theorem singleton_copy_continue
    (words : Finset Word) (w : Word) (p : Prefix words) (b : Bool)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hp : p.val ++ [b] <+: w)
    (hm : p.val ++ [b] ∈ prefixes words)
    (hw : w.getD p.val.length b = b) :
    symbolStep words [w] p b id continueState finishState =
      (b, continueState ⟨p.val ++ [b], hm⟩) := by
  have hw' : (w[p.val.length]?).getD b = b := hw
  simp [symbolStep, hp, hm, hw']

theorem singleton_copy_finish
    (words : Finset Word) (w : Word) (p : Prefix words) (b : Bool)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hp : p.val ++ [b] <+: w)
    (hm : p.val ++ [b] ∉ prefixes words)
    (hw : w.getD p.val.length b = b) :
    symbolStep words [w] p b id continueState finishState =
      (b, finishState w) := by
  have hw' : (w[p.val.length]?).getD b = b := hw
  simp [symbolStep, hp, hm, hw']

theorem singleton_copy_reject
    (words : Finset Word) (w : Word) (p : Prefix words) (b : Bool)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hp : ¬ (p.val ++ [b] <+: w)) :
    symbolStep words [w] p b id continueState finishState =
      (b, .bad) := by
  simp [symbolStep, hp]

/-- Membership is constructed from endWord and the defining take witness. -/
def prefixAt (i : Fin 6) : Prefix endWords :=
  ⟨endWord.take i.val, by
    unfold prefixes
    apply Finset.mem_biUnion.mpr
    refine ⟨endWord, by simp [endWords], ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩⟩

theorem prefixAt_length (i : Fin 6) :
    (prefixAt i).val.length = i.val := by
  change (endWord.take i.val).length = i.val
  rw [List.length_take]
  change min i.val 6 = i.val
  exact Nat.min_eq_left (Nat.le_of_lt i.isLt)

/-- The next bit is read from the actual endWord = 001000. -/
def inputBit (i : Fin 6) : Bool :=
  endWord.getD i.val false

def numericEnd (borrow : Bool) (i : Fin 6) : PState :=
  match i.val with
  | 0 => if borrow then .p_E_b1_seen1_p else .p_E_b0_seen1_p
  | 1 => if borrow then .p_E_b1_seen1_p0 else .p_E_b0_seen1_p0
  | 2 => if borrow then .p_E_b1_seen1_p00 else .p_E_b0_seen1_p00
  | 3 => if borrow then .p_E_b1_seen1_p001 else .p_E_b0_seen1_p001
  | 4 => if borrow then .p_E_b1_seen1_p0010 else .p_E_b0_seen1_p0010
  | _ => if borrow then .p_E_b1_seen1_p00100 else .p_E_b0_seen1_p00100

/-- Accepted successor in the original constructor family. -/
def numericNext (borrow : Bool) (i : Fin 6) : PState :=
  if h : i.val + 1 < 6 then numericEnd borrow ⟨i.val + 1, h⟩
  else pDone borrow

/-- Accepted successor in the existing typed state type. -/
def typedNext (borrow : Bool) (i : Fin 6) : State :=
  if h : i.val + 1 < 6 then .ending borrow (prefixAt ⟨i.val + 1, h⟩)
  else .done borrow

/-- The imported sourceState is used unchanged; its private definitions
are reduced by conversion, never referenced by private names. -/
theorem sourceState_numericEnd (borrow : Bool) (i : Fin 6) :
    sourceState (numericEnd borrow i) = .ending borrow (prefixAt i) := by
  fin_cases i <;> cases borrow <;> rfl

theorem sourceState_numericNext (borrow : Bool) (i : Fin 6) :
    sourceState (numericNext borrow i) = typedNext borrow i := by
  by_cases h : i.val + 1 < 6
  · simpa only [numericNext, typedNext, dif_pos h] using
      sourceState_numericEnd borrow (⟨i.val + 1, h⟩ : Fin 6)
  · simp only [numericNext, typedNext, dif_neg h]
    exact sourceState_pDone borrow

/-- Exactly the accepted END clauses of the original pdelta.
The finite split is on symbol position; borrow only selects its spelling. -/
theorem numeric_good (borrow : Bool) (i : Fin 6) :
    pdelta (numericEnd borrow i) (inputBit i) =
      (inputBit i, numericNext borrow i) := by
  fin_cases i <;> cases borrow <;> rfl

/-- Exactly the rejecting END clauses of the original pdelta. -/
theorem numeric_reject (borrow : Bool) (i : Fin 6) :
    pdelta (numericEnd borrow i) (!(inputBit i)) =
      (!(inputBit i), .p_BAD) := by
  fin_cases i <;> cases borrow <;> rfl

theorem extension_eq_take (i : Fin 6) :
    (prefixAt i).val ++ [inputBit i] = endWord.take (i.val + 1) := by
  exact take_snoc_getD endWord i.val false (by
    change i.val < 6
    exact i.isLt)

theorem valid_candidate (i : Fin 6) :
    (prefixAt i).val ++ [inputBit i] <+: endWord := by
  rw [extension_eq_take]
  exact ⟨endWord.drop (i.val + 1), List.take_append_drop _ _⟩

theorem valid_written (i : Fin 6) :
    endWord.getD (prefixAt i).val.length (inputBit i) = inputBit i := by
  rw [prefixAt_length]
  exact getD_default_irrelevant endWord i.val (inputBit i) false (by
    change i.val < 6
    exact i.isLt)

theorem extension_mem (i : Fin 6) (h : i.val + 1 < 6) :
    (prefixAt i).val ++ [inputBit i] ∈ prefixes endWords := by
  rw [extension_eq_take]
  exact (prefixAt ⟨i.val + 1, h⟩).property

theorem extension_not_mem (i : Fin 6)
    (h : ¬ i.val + 1 < 6) :
    (prefixAt i).val ++ [inputBit i] ∉ prefixes endWords := by
  intro hm
  have hlen := prefix_length_lt hm
  have hlen' : i.val + 1 < 6 := by
    simpa only [List.length_append, List.length_cons,
      List.length_nil, prefixAt_length] using hlen
  exact h hlen'

theorem reject_candidate (i : Fin 6) :
    ¬ ((prefixAt i).val ++ [!(inputBit i)] <+: endWord) := by
  intro hp
  have he : (!(inputBit i) : Bool) = inputBit i :=
    bit_of_snoc_prefix endWord i.val (!(inputBit i))
      (by
        change i.val < 6
        exact i.isLt) hp
  cases hb : inputBit i <;> simp [hb] at he

/-- Accepted END input advances the proper prefix or finishes in done.
The singleton semantics keeps borrow as an arbitrary parameter. -/
theorem typed_good (borrow : Bool) (i : Fin 6) :
    step (.ending borrow (prefixAt i)) (inputBit i) =
      (inputBit i, typedNext borrow i) := by
  change symbolStep endWords [endWord] (prefixAt i) (inputBit i) id
      (State.ending borrow) (fun _ => State.done borrow) =
    (inputBit i, typedNext borrow i)
  by_cases h : i.val + 1 < 6
  · have hs := singleton_copy_continue endWords endWord
      (prefixAt i) (inputBit i)
      (State.ending borrow) (fun _ => State.done borrow)
      (valid_candidate i) (extension_mem i h) (valid_written i)
    have hp :
        (⟨(prefixAt i).val ++ [inputBit i], extension_mem i h⟩ :
          Prefix endWords) = prefixAt ⟨i.val + 1, h⟩ := by
      apply Subtype.ext
      exact extension_eq_take i
    rw [hp] at hs
    simpa only [typedNext, dif_pos h] using hs
  · have hs := singleton_copy_finish endWords endWord
      (prefixAt i) (inputBit i)
      (State.ending borrow) (fun _ => State.done borrow)
      (valid_candidate i) (extension_not_mem i h) (valid_written i)
    simpa only [typedNext, dif_neg h] using hs

/-- A wrong END bit has no candidate, including at the last position. -/
theorem typed_reject (borrow : Bool) (i : Fin 6) :
    step (.ending borrow (prefixAt i)) (!(inputBit i)) =
      (!(inputBit i), .bad) := by
  change symbolStep endWords [endWord] (prefixAt i) (!(inputBit i)) id
      (State.ending borrow) (fun _ => State.done borrow) =
    (!(inputBit i), .bad)
  exact singleton_copy_reject endWords endWord
    (prefixAt i) (!(inputBit i))
    (State.ending borrow) (fun _ => State.done borrow)
    (reject_candidate i)

theorem end_commutes (borrow : Bool) (i : Fin 6) (b : Bool) :
    ((pdelta (numericEnd borrow i) b).1,
      sourceState ((pdelta (numericEnd borrow i) b).2)) =
    step (sourceState (numericEnd borrow i)) b := by
  rw [sourceState_numericEnd borrow i]
  by_cases hb : b = inputBit i
  · rw [hb, numeric_good, typed_good]
    exact congrArg (fun s : State => (inputBit i, s))
      (sourceState_numericNext borrow i)
  · have hb' : b = !(inputBit i) := by
      cases b <;> cases hi : inputBit i <;> simp_all
    rw [hb', numeric_reject, typed_reject]
    rfl

end Tile.Construction.Passes.Lift.ProbeEnd



end

-- source: Tile.Construction.Passes.Lift.ProbeTransition
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeTransition

open Tile.Construction.Prefix.Q6serGen (PState pdelta pInitial pDone)

open Tile.Construction.Passes.Lift.ProbeState (sourceState)

/-- A phase and the index expected by its existing correspondence theorem.
No phase transition or replacement interpretation is attached to this type. -/
inductive PhaseView where
  | head
  | bad
  | done (borrow : Bool)
  | start (i : Fin 6)
  | ending (borrow : Bool) (i : Fin 6)
  | digits0 (j : ProbeDigits0.Index)
  | digits1 (borrow : Bool) (j : ProbeDigits1.Index)

/-- Reconstruct an original constructor through the supplied phase APIs. -/
def numericOfPhase : PhaseView → PState
  | .head => pInitial
  | .bad => .p_BAD
  | .done borrow => pDone borrow
  | .start i => ProbeStart.numericStart i
  | .ending borrow i => Tile.Construction.Passes.Lift.ProbeEnd.numericEnd borrow i
  | .digits0 j => ProbeDigits0.numeric j
  | .digits1 borrow j => ProbeDigits1.numeric borrow j

/-- Transparent classification of every literal original constructor.
The DIGITS0 sum index and DIGITS1 trie index are the imported indices;
nonempty prefixes are not collapsed to phase-entry states. -/
def phaseOfState : PState → PhaseView
  | .p_BAD => .bad
  | .p_DONE_b0_seen1_p => .done false
  | .p_DONE_b1_seen1_p => .done true
  | .p_E_b0_seen1_p => .ending false 0
  | .p_E_b0_seen1_p0 => .ending false 1
  | .p_E_b0_seen1_p00 => .ending false 2
  | .p_E_b0_seen1_p001 => .ending false 3
  | .p_E_b0_seen1_p0010 => .ending false 4
  | .p_E_b0_seen1_p00100 => .ending false 5
  | .p_E_b1_seen1_p => .ending true 0
  | .p_E_b1_seen1_p0 => .ending true 1
  | .p_E_b1_seen1_p00 => .ending true 2
  | .p_E_b1_seen1_p001 => .ending true 3
  | .p_E_b1_seen1_p0010 => .ending true 4
  | .p_E_b1_seen1_p00100 => .ending true 5
  | .p_HEAD => .head
  | .p_P_b0_seen1_p => .digits1 false (.stem 0)
  | .p_P_b0_seen1_p0 => .digits1 false (.stem 1)
  | .p_P_b0_seen1_p00 => .digits1 false (.stem 2)
  | .p_P_b0_seen1_p000 => .digits1 false (.stem 3)
  | .p_P_b0_seen1_p0000 => .digits1 false (.branch false)
  | .p_P_b0_seen1_p00000 => .digits1 false (.bitLast false)
  | .p_P_b0_seen1_p00001 => .digits1 false (.bitLast true)
  | .p_P_b0_seen1_p0001 => .digits1 false (.branch true)
  | .p_P_b0_seen1_p00010 => .digits1 false .separatorLast
  | .p_P_b1_seen0_p => .digits0 (Sum.inl 0)
  | .p_P_b1_seen0_p0 => .digits0 (Sum.inl 1)
  | .p_P_b1_seen0_p00 => .digits0 (Sum.inl 2)
  | .p_P_b1_seen0_p000 => .digits0 (Sum.inl 3)
  | .p_P_b1_seen0_p0000 => .digits0 (Sum.inl 4)
  | .p_P_b1_seen0_p00000 => .digits0 (Sum.inr false)
  | .p_P_b1_seen0_p00001 => .digits0 (Sum.inr true)
  | .p_P_b1_seen1_p => .digits1 true (.stem 0)
  | .p_P_b1_seen1_p0 => .digits1 true (.stem 1)
  | .p_P_b1_seen1_p00 => .digits1 true (.stem 2)
  | .p_P_b1_seen1_p000 => .digits1 true (.stem 3)
  | .p_P_b1_seen1_p0000 => .digits1 true (.branch false)
  | .p_P_b1_seen1_p00000 => .digits1 true (.bitLast false)
  | .p_P_b1_seen1_p00001 => .digits1 true (.bitLast true)
  | .p_P_b1_seen1_p0001 => .digits1 true (.branch true)
  | .p_P_b1_seen1_p00010 => .digits1 true .separatorLast
  | .p_S_b1_seen0_p => .start 0
  | .p_S_b1_seen0_p0 => .start 1
  | .p_S_b1_seen0_p00 => .start 2
  | .p_S_b1_seen0_p000 => .start 3
  | .p_S_b1_seen0_p0001 => .start 4
  | .p_S_b1_seen0_p00010 => .start 5

/-- Constructor coverage by exact reconstruction. Neither driver transition
nor `sourceState` occurs in this proof obligation. -/
theorem numericOfPhase_phaseOfState (s : PState) :
    numericOfPhase (phaseOfState s) = s := by
  cases s <;> rfl

/-- Correspondence at an arbitrary phase index, using only existing phase
results. The input bit stays symbolic; no transition definition is unfolded. -/
theorem phase_commutes (v : PhaseView) (b : Bool) :
    ((pdelta (numericOfPhase v) b).1,
      sourceState ((pdelta (numericOfPhase v) b).2)) =
    Tile.Construction.Prefix.ProbeState.step (sourceState (numericOfPhase v)) b := by
  cases v with
  | head =>
      exact Tile.Construction.Passes.Lift.ProbeControl.initial_step b
  | bad =>
      exact Tile.Construction.Passes.Lift.ProbeControl.bad_step b
  | done borrow =>
      exact Tile.Construction.Passes.Lift.ProbeControl.done_step borrow b
  | start i =>
      exact ProbeStart.start_commutes i b
  | ending borrow i =>
      exact Tile.Construction.Passes.Lift.ProbeEnd.end_commutes borrow i b
  | digits0 j =>
      exact ProbeDigits0.digits0_commutes j b
  | digits1 borrow j =>
      exact ProbeDigits1.digits1_commutes borrow j b

/-- Global D for the original numeric PROBE6 driver and unchanged sourceState.
There is no commuting hypothesis and no stock or role hypothesis. -/
theorem pdelta_commutes (s : PState) (b : Bool) :
    ((pdelta s b).1, sourceState ((pdelta s b).2)) =
    Tile.Construction.Prefix.ProbeState.step (sourceState s) b := by
  simpa only [numericOfPhase_phaseOfState] using
    phase_commutes (phaseOfState s) b

/-- Emitted-Bool projection of global D. -/
theorem pdelta_written (s : PState) (b : Bool) :
    (pdelta s b).1 =
      (Tile.Construction.Prefix.ProbeState.step (sourceState s) b).1 :=
  congrArg Prod.fst (pdelta_commutes s b)

/-- Translated-successor projection of global D. -/
theorem pdelta_next (s : PState) (b : Bool) :
    sourceState ((pdelta s b).2) =
      (Tile.Construction.Prefix.ProbeState.step (sourceState s) b).2 :=
  congrArg Prod.snd (pdelta_commutes s b)

end Tile.Construction.Passes.Lift.ProbeTransition



end

-- source: Tile.Construction.Passes.Cbp.RawCbp
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.RawCbp

open Tile.Construction.Passes.Lift.SourceBits

open Tile.Construction.Platform.StaticContracts.InstalledCbp (Header)

inductive FinalKey where
  | align | pace | out | bterm | halt | dormantAlign | dormantPace

/-- Stage-tagged source B controls, before the strip parser is added.
The fields are the Python tuples, including OUT's actual digit prefix. -/
inductive BState : Header → Type
  | select (firstRecord live taken firstFlag : Bool) : BState .select
  | align (walker effect : Nat) (live : Bool) : BState .align
  | pace (dagger : Bool) (walker : Nat) : BState .pace
  | out (digits : List Bool) (selected : Bool) (segment : Nat)
      (target good : Bool) : BState .out

def initialB : (stage : Header) → BState stage
  | .select => .select false false false false
  | .align => .align 0 0 false
  | .pace => .pace false 0
  | .out => .out [] false 0 false false

inductive BNext (stage : Header) where
  | state (control : BState stage)
  | terminal (key : FinalKey)

/-- Exact bounded OUT tuple operation. Rejected cases have no nonbad
successor. Adding four implements Python's signed modulo-four turn. -/
def outChoices (side : Fin 4) (ds : List Bool) (selected : Bool)
    (segmentIndex : Nat) (target good : Bool) (x : Bit6) :
    List (Bit6 × BNext .out) :=
  match bKind x with
  | .digit =>
      if ds.length ≥ 2 then []
      else [(x,.state (.out (ds ++ [x 4]) selected segmentIndex false good))]
  | kind =>
      if ds.length ≠ 2 then []
      else
        let absolute :=
          (2 * (ds.getD 0 false).toNat + (ds.getD 1 false).toNat + 4 - side.val) % 4
        match kind with
        | .record => [(record false false,.state (.out ds (x 5) 0 false good))]
        | .segment =>
            let marked := selected && decide (segmentIndex = absolute)
            [(segment marked,.state (.out ds selected
              (if selected then min (segmentIndex + 1) 4 else 0) marked good))]
        | .flag => [(make true (x 1) (x 2) false false false,
            .state (.out ds selected segmentIndex target (good || (target && x 1))))]
        | .terminal => [(x,.terminal (if good then .bterm else .halt))]
        | _ => []

/-- Literal B-machine options on all six-bit patterns. Rejected options
are omitted; nondeterministic SELECT retains both actual output options. -/
def bChoices (side : Fin 4) {stage : Header} :
    BState stage → Bit6 → List (Bit6 × BNext stage)
  | .select firstRecord live taken firstFlag, x =>
      match bKind x with
      | .digit => [(x,.state (.select firstRecord live taken firstFlag))]
      | .record =>
          if x 4 || x 5 then []
          else [(if firstRecord then x else record true false,
            .state (.select true false taken false))]
      | .segment => [(x,.state (.select firstRecord (x 4) taken (x 4)))]
      | .flag =>
          if x 3 || x 4 || (x 2 && !x 1) then []
          else if !live then [(x,.state (.select firstRecord live taken firstFlag))]
          else if taken || !x 1 then
            [(make true (x 1) (x 2) firstFlag false false,
              .state (.select firstRecord live taken false))]
          else if x 2 then
            [(make true true true firstFlag true false,
              .state (.select firstRecord live true false))]
          else
            [(make true true false firstFlag true false,
              .state (.select firstRecord live true false)),
             (make true true false firstFlag false false,
              .state (.select firstRecord live false false))]
      | .terminal => [(x,.terminal (if taken then .align else .halt))]
      | _ => []
  | .align walker effect live, x =>
      match bKind x with
      | .digit => [(x,.state (.align walker effect live))]
      | .record =>
          if x 5 then []
          else if x 4 then
            if walker ≠ 0 then []
            else [(record false false,.state (.align 1 effect false))]
          else if walker = 1 then [(record true false,.state (.align 2 effect false))]
          else [(x,.state (.align walker effect false))]
      | .segment => [(x,.state (.align walker effect (x 4)))]
      | .flag =>
          if !live then [(x,.state (.align walker effect live))]
          else if x 3 then
            if effect ≠ 0 then []
            else [(make true (x 1) (x 2) false (x 4) false,
              .state (.align walker (if x 4 then 2 else 1) live))]
          else if effect = 1 then
            [(make true (x 1) (x 2) true (x 4) false,.state (.align walker 3 live))]
          else [(x,.state (.align walker effect live))]
      | .terminal => [(x,.terminal
          (if walker = 2 ∧ effect = 2 then .pace
           else if walker = 2 ∧ effect = 3 then .align else .dormantAlign))]
      | _ => []
  | .pace dagger walker, x =>
      match bKind x with
      | .digit | .segment | .flag => [(x,.state (.pace dagger walker))]
      | .record =>
          if x 4 then
            if walker ≠ 0 then []
            else [(record false (if dagger then x 5 else true),.state (.pace true 1))]
          else if walker = 1 then [(record true (x 5),.state (.pace (dagger || x 5) 2))]
          else [(x,.state (.pace (dagger || x 5) walker))]
      | .terminal => [(x,.terminal
          (if walker = 1 then .out else if walker = 2 then .pace else .dormantPace))]
      | _ => []
  | .out ds selected segmentIndex target good, x =>
      outChoices side ds selected segmentIndex target good x

/-- The six live strip-parser phases. END is a separate result, and BAD
has no source-graph successor. Counter parity counts individual BITs. -/
inductive Phase (stage : Header) where
  | digits (control : BState stage) (count : Nat)
  | counterSep (control : BState stage)
  | counter (control : BState stage) (field : Nat) (parity seen : Bool)
  | body (control : BState stage)
  | tail (key : FinalKey) (seen : Bool)
  | final (key : FinalKey)

def initial (stage : Header) : Phase stage := .digits (initialB stage) 0

inductive Next (stage : Header) where
  | live (phase : Phase stage)
  | terminal (key : FinalKey)

/-- `strip_grammar.step` with BAD successors removed as in symbol_graph.
In particular BODY's separator runs the B controller on E before TAIL. -/
def sourceChoices (side : Fin 4) {stage : Header} :
    Phase stage → Bit6 → List (Bit6 × Next stage)
  | .digits control count, x =>
      if travelKind x ≠ .digit then []
      else (bChoices side control x).filterMap fun (y,next) =>
        match next with
        | .state control' => some (y,.live
            (if count + 1 < 2 then .digits control' (count + 1) else .counterSep control'))
        | .terminal _ => none
  | .counterSep control, x =>
      if x = separator false then [(x,.live (.counter control 1 false false))] else []
  | .counter control field parity seen, x =>
      if travelKind x = .bit then [(x,.live (.counter control field (!parity) true))]
      else if x ≠ separator false ∨ parity = true ∨ seen = false then []
      else [(x,.live (if field < 15 then .counter control (field + 1) false false
        else .body control))]
  | .body control, x =>
      if travelKind x = .terminal then []
      else if x = separator false then
        (bChoices side control endSymbol).filterMap fun (_,next) =>
          match next with
          | .terminal key => some (x,.live (.tail key false))
          | .state _ => none
      else (bChoices side control x).filterMap fun (y,next) =>
        match next with
        | .state control' => some (y,.live (.body control'))
        | .terminal _ => none
  | .tail key seen, x =>
      if travelKind x = .bit then [(x,.live (.tail key true))]
      else if seen = true ∧ x = separator false then [(x,.live (.final key))] else []
  | .final key, x => if x = endSymbol then [(x,.terminal key)] else []

inductive Effect where
  | plain | take

/-- Exactly cbp_driver.take_effect: only SELECT BODY, leading 11 flag,
read bit4 zero and written bit4 one. -/
def sourceEffect {stage : Header} (phase : Phase stage) (input output : Bit6) : Effect :=
  match stage,phase with
  | .select,.body _ =>
      if input 0 && input 1 && !input 4 && output 4 then .take else .plain
  | _,_ => .plain

def sourceOptions (side : Fin 4) {stage : Header} (phase : Phase stage) (input : Bit6) :
    List (Bit6 × Next stage × Effect) :=
  (sourceChoices side phase input).map fun (output,next) =>
    (output,next,sourceEffect phase input output)

/-- A raw Q prefix always has matching input/output lengths, below six. -/
structure Prefix where
  input : List Bool
  output : List Bool
  same : input.length = output.length
  short : input.length < 6

def Prefix.empty : Prefix := ⟨[],[],rfl,by decide⟩

def Prefix.extend (seenPrefix : Prefix) (read written : Bool)
    (proper : seenPrefix.input.length < 5) : Prefix :=
  ⟨seenPrefix.input ++ [read],seenPrefix.output ++ [written],by
    simp only [List.length_append,List.length_singleton]
    exact congrArg (fun n => n + 1) seenPrefix.same,by
    simp only [List.length_append,List.length_singleton]
    omega⟩

inductive RawState where
  | header (stage : Header)
  | q (stage : Header) (phase : Phase stage) (seenPrefix : Prefix)
  | terminal (stage : Header) (key : FinalKey)
  | bad

def boundary {stage : Header} : Next stage → RawState
  | .live phase => .q stage phase Prefix.empty
  | .terminal key => .terminal stage key

def outputBit (symbol : Bit6) (index : Nat) : Bool := (bits symbol).getD index false

/-- Concrete finite-alphabet completion, including the already written
output prefix. No choices are obtained from the installed table. -/
def Candidate (side : Fin 4) {stage : Header} (phase : Phase stage)
    (seenPrefix : Prefix) (read : Bool) (input output : Bit6)
    (next : Next stage) (effect : Effect) : Prop :=
  (bits input).take (seenPrefix.input.length + 1) = seenPrefix.input ++ [read] ∧
  (output,next,effect) ∈ sourceOptions side phase input ∧
  (bits output).take seenPrefix.input.length = seenPrefix.output

def HasCandidate (side : Fin 4) {stage : Header} (phase : Phase stage)
    (seenPrefix : Prefix) (read : Bool) : Prop :=
  ∃ input output next effect, Candidate side phase seenPrefix read input output next effect

/-- The literal raw bit rules. At partial bit4 every candidate contributes
its effect; the separate effect-uniqueness contract asserts agreement.
At bit5 the actual completed source successor is retained. -/
inductive RawEdge (side : Fin 4) : RawState → Bool → Bool → RawState → Effect → Prop
  | headerFalse (stage : Header) : RawEdge side (.header stage) false false .bad .plain
  | headerTrue (stage : Header) :
      RawEdge side (.header stage) true true (.q stage (initial stage) Prefix.empty) .plain
  | terminal (stage : Header) (key : FinalKey) (read : Bool) :
      RawEdge side (.terminal stage key) read read (.terminal stage key) .plain
  | bad (read : Bool) : RawEdge side .bad read read .bad .plain
  | missing {stage : Header} (phase : Phase stage) (seenPrefix : Prefix) (read : Bool)
      (missing : ¬ HasCandidate side phase seenPrefix read) :
      RawEdge side (.q stage phase seenPrefix) read read .bad .plain
  | prefixStep {stage : Header} (phase : Phase stage) (seenPrefix : Prefix) (read : Bool)
      (input output : Bit6) (next : Next stage) (effect : Effect)
      (proper : seenPrefix.input.length < 5)
      (candidate : Candidate side phase seenPrefix read input output next effect) :
      RawEdge side (.q stage phase seenPrefix) read (outputBit output seenPrefix.input.length)
        (.q stage phase (seenPrefix.extend read (outputBit output seenPrefix.input.length) proper))
        (if seenPrefix.input.length = 4 then effect else .plain)
  | complete {stage : Header} (phase : Phase stage) (seenPrefix : Prefix) (read : Bool)
      (input output : Bit6) (next : Next stage) (effect : Effect)
      (last : seenPrefix.input.length = 5)
      (candidate : Candidate side phase seenPrefix read input output next effect) :
      RawEdge side (.q stage phase seenPrefix) read (outputBit output 5) (boundary next) .plain

inductive RawReach (side : Fin 4) : RawState → Prop
  | header (stage : Header) : RawReach side (.header stage)
  | next {state target : RawState} {read written : Bool} {effect : Effect}
      (prior : RawReach side state) (edge : RawEdge side state read written target effect) :
      RawReach side target

inductive RawPath (side : Fin 4) :
    RawState → List Bool → List Bool → List Effect → RawState → Prop
  | nil (state : RawState) : RawPath side state [] [] [] state
  | cons {state next finish : RawState} {read written : Bool} {effect : Effect}
      {input output : List Bool} {effects : List Effect}
      (edge : RawEdge side state read written next effect)
      (tail : RawPath side next input output effects finish) :
      RawPath side state (read :: input) (written :: output) (effect :: effects) finish

def symbolEffects (effect : Effect) : List Effect :=
  [.plain,.plain,.plain,.plain,effect,.plain]

/-- The source's conditional progressivity assertion. Two input-symbol
completion sets are compared only when both are nonempty. -/
def Progressive (side : Fin 4) : Prop :=
  ∀ (stage : Header) (phase : Phase stage) (seenPrefix : Prefix) (read : Bool),
    RawReach side (.q stage phase seenPrefix) → seenPrefix.input.length < 5 →
    ∀ input input' : Bit6,
      (∃ output next effect, Candidate side phase seenPrefix read input output next effect) →
      (∃ output next effect, Candidate side phase seenPrefix read input' output next effect) →
      ∀ written : Bool,
        (∃ output next effect, Candidate side phase seenPrefix read input output next effect ∧
          outputBit output seenPrefix.input.length = written) ↔
        (∃ output next effect, Candidate side phase seenPrefix read input' output next effect ∧
          outputBit output seenPrefix.input.length = written)

def PrefixEffectsAgree (side : Fin 4) : Prop :=
  ∀ (stage : Header) (phase : Phase stage) (seenPrefix : Prefix) (read : Bool),
    RawReach side (.q stage phase seenPrefix) → seenPrefix.input.length = 4 →
    ∀ (input output input' output' : Bit6) (next next' : Next stage) (effect effect' : Effect),
      Candidate side phase seenPrefix read input output next effect →
      Candidate side phase seenPrefix read input' output' next' effect' →
      outputBit output 4 = outputBit output' 4 → effect = effect'

/-- Exact two-way six-bit correspondence, including outputs, actual
successors and the unique possible TAKE position. BADBIT paths are excluded. -/
def SixBitCorrect (side : Fin 4) : Prop :=
  ∀ (stage : Header) (phase : Phase stage),
    RawReach side (.q stage phase Prefix.empty) →
    ∀ (input : Bit6) (output : List Bool) (effects : List Effect) (finish : RawState),
      (RawPath side (.q stage phase Prefix.empty) (bits input) output effects finish ∧
        finish ≠ .bad) ↔
      ∃ (written : Bit6) (next : Next stage) (effect : Effect),
        (written,next,effect) ∈ sourceOptions side phase input ∧
        output = bits written ∧ finish = boundary next ∧ effects = symbolEffects effect

/-- C13(a), separately exposed from the quotient correspondence. -/
def SourcePrefixCorrect : Prop :=
  ∀ side : Fin 4, Progressive side ∧ PrefixEffectsAgree side ∧ SixBitCorrect side

end Tile.Construction.Passes.Cbp.RawCbp



end


