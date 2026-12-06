-- Prove2me | Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp
-- name    : Tile_Construction_Passes_Delay_StationParents_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-24T22:56:42.724552+00:00
-- url     : https://prove2.me/theorems/c7f8e5ca-f47a-4074-a81b-c1d989a5f38a
-- title:
--   Passes.Delay.StationParents and 7 more modules
-- statement:
--   Definition layer of 8 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Out.OutgoingDispatch`, `Tile.Construction.Passes.Tdn.StationRegistration`, `Tile.Construction.Passes.Fan.StationRegistration`, `Tile.Construction.Passes.Cbp.StationLinks`, `Tile.Construction.Passes.Fup.StationRegistration`, `Tile.Construction.Passes.Fup.FanExitCapCover`, `Tile.Construction.Passes.Fan.HeadRegistration`, `Tile.Construction.Passes.Delay.StationParents`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/OutgoingDispatch.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/StationRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/StationRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/StationLinks.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/StationRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/FanExitCapCover.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/HeadRegistration.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/StationParents.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f5.hex_cf.Def_Tile_Construction_Passes_Fup_Stage
import Definitions.hex_c9.hex_1e.Def_Tile_Construction_Passes_Fan_Driver
import Definitions.hex_a6.hex_67.Def_Tile_Construction_Intake_MigratedCore_grp
import Definitions.hex_29.hex_08.Def_Tile_Construction_Passes_Fup_StockCodes_grp
import Definitions.hex_19.hex_88.Def_Tile_Construction_Passes_Fup_All
import Definitions.hex_19.hex_42.Def_Tile_Construction_Align_ChainTables_grp
import Definitions.hex_bb.hex_15.Def_Tile_Construction_Passes_Delay_DepositRepairLabels
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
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
import Init.Data.String.Lemmas.Splits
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
import Init.System.IO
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
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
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
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Batteries.Data.Fin.Lemmas
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.Tactic
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Nonempty
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Lex
import Mathlib.Order.Nat
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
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

-- source: Tile.Construction.Passes.Out.OutgoingDispatch
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- A reference to an actual initial site or an actual placement rank.
The history interpretation must bind this reference to the exact atom. -/
inductive EntryRef where
  | seed (position : Position 3)
  | birth (rank : Nat)

/-- The immutable word-version metadata of the paper's source tuple.
`anchor` is interpreted at an actual initial atom or earlier occurrence;
the natural-number job/version names alone assert no registration. -/
structure WordVersion where
  sender : Position 2
  anchor : EntryRef
  job : Nat
  version : Nat
  bits : List Bool

/-- Native coordinates, with the same quarter turn as the installed
standard frame action.  The source component chooses its label renderer. -/
structure NativeFrame where
  origin : Position 3
  turn : Fin 4

def NativeFrame.place (f : NativeFrame) (p : Position 3) : Position 3 :=
  Position.translate f.origin (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow f.turn.val) p)

def NativeFrame.direction (f : NativeFrame) (e : Direction 3) : Direction 3 :=
  QuarterTurn.rotateDirection (Tile.Construction.Native.QT.rhoPow f.turn.val) e

/-- Binding uses actual seed lookup and actual placement lookup, rather
than a parameter saying which source interpretations should be valid. -/
def HistoryBinding (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String))
    (ref : EntryRef) (p : Position 3) (t : PhysicalTile 3 String) : Prop :=
  match ref with
  | .seed q => q = p ∧ seed q = some t
  | .birth n => event n = some (p,t)

/-- Literal bit-level source iteration.  The unexecuted suffix of this
mathematical function is not a completed native pass. -/
def bitRun {State : Type} (delta : State → Bool → Bool × State) :
    State → List Bool → List Bool × State
  | s, [] => ([],s)
  | s, b :: bs =>
      let q := delta s b
      let rest := bitRun delta q.2 bs
      (q.1 :: rest.1,rest.2)

/-- The four-bit fields of every deterministic outgoing source transition
come from the actual installed source control functions. -/
inductive Engine where
  | lift1
  | copy (pass : Tile.Construction.Passes.Lift.CopyFamily.Pass)
  | travel (mode : Tile.Construction.Travel.TrvKey.Mode)
  | delay (initial : Tile.Construction.Passes.Delay.Control.DState)
  | tdm (pass : Tile.Construction.Passes.Tdm.Core.Pass)
  | tdn (pass : Tile.Construction.Passes.Tdn.Core.Pass)

def Engine.State : Engine → Type
  | .lift1 => Tile.Construction.Passes.Lift.Lft1Control.State
  | .copy _ => Unit
  | .travel _ => Tile.Construction.Travel.TrvControl.State
  | .delay _ => Tile.Construction.Passes.Delay.Control.DState
  | .tdm _ => Unit
  | .tdn _ => Unit

def Engine.initial : (m : Engine) → m.State
  | .lift1 => Tile.Construction.Passes.Lift.Lft1Control.initial
  | .copy _ => ()
  | .travel mode => Tile.Construction.Travel.TrvControl.initial mode
  | .delay s => s
  | .tdm _ => ()
  | .tdn _ => ()

def Engine.delta : (m : Engine) → m.State → Bool → Bool × m.State
  | .lift1, s, b => (Tile.Construction.Passes.Lift.Lft1Control.written s b,
                      Tile.Construction.Passes.Lift.Lft1Control.step s b)
  | .copy _, _, b => (b,())
  | .travel _, s, b => (Tile.Construction.Travel.TrvControl.written s b,
                          Tile.Construction.Travel.TrvControl.step s b)
  | .delay _, s, b => Tile.Construction.Passes.Delay.Control.delta s b
  | .tdm _, _, b => (b,())
  | .tdn _, _, b => (b,())

def Engine.output (m : Engine) (word : List Bool) : List Bool :=
  (bitRun m.delta m.initial word).1

structure CbpStationRole where
  side : Fin 4
  odd : Bool
  row : Tile.Construction.Select.Select.Row
  row_mem : row ∈ (cbpData side odd).rows
  slot : Fin ((cbpData side odd).slots row.b row.bp).length

def CbpStationRole.sourceSlot (r : CbpStationRole) : Tile.Construction.Select.Select.Slot :=
  ((cbpData r.side r.odd).slots r.row.b r.row.bp)[r.slot.val]'r.slot.isLt

def CbpStationRole.localPosition (r : CbpStationRole) : Position 3 :=
  r.sourceSlot.1

/-- The preceding slot belongs to this very read/write source shape.
At LU the predecessor is the preceding station fork or entry gate. -/
def CbpStationRole.predecessorPosition (r : CbpStationRole) : Position 3 :=
  if h : r.slot.val = 0 then pos (-1) 1 0
  else (((cbpData r.side r.odd).slots r.row.b r.row.bp)[r.slot.val-1]'(by omega)).1

/-- The option path retains every written prefix bit as well as its final
control.  No selected row is authenticated by its output bit alone. -/
structure CbpColumn (side : Fin 4) (odd : Bool) (start : Nat)
    (word : List Bool) (column : Fin word.length) where
  writtenPrefix : List Bool
  state : Nat
  path : Tile.Construction.Select.PrefixEffect.OutputPath (cbpData side odd) start
    (word.take column.val) writtenPrefix state
  /-- Prospective physical alias before Mode.choice; committed only with
  an actual choice reference after that cut. -/
  row : Tile.Construction.Select.Select.Row
  row_mem : row ∈ (cbpData side odd).rows
  source_eq : row.s = state
  read_eq : row.b = word[column.val]'column.isLt

/-- Positioned source tiles before the component's outer frame action. -/
abbrev StringMove := Position 3 × PhysicalTile 3 String

/-- Rebase the source driver's suffix-indexed origin at its first station.
This calls `Driver.origin`; no forward-column pitch is guessed. -/
def stationOrigin {L : Type} (driver : Tile.Construction.Passes.Driver.Driver 3 L)
    (length column : Nat) : Position 3 :=
  Position.translate (-(driver.origin (length-1)))
    (driver.origin (length-1-column))

/-- The choice driver has its own source-origin API. -/
def cbpStationOrigin (side : Fin 4) (odd : Bool) (length column : Nat) : Position 3 :=
  let D := (cbpData side odd).driver
  Position.translate (-(D.origin (length-1))) (D.origin (length-1-column))

/-- All deterministic native drivers have the source's common pitch.
This geometric helper retains the actual DELAY driver definition; it is
independent of the source control used to construct a station's tiles. -/
def columnOrigin (length column : Nat) : Position 3 :=
  stationOrigin (Tile.Construction.Passes.Delay.Driver.driver .D .even) length column

def NativeFrame.shift (f : NativeFrame) (v : Position 3) : NativeFrame :=
  ⟨f.place v,f.turn⟩

/-- A new produced version keeps its rooted sender/job reference. -/
def WordVersion.write (w : WordVersion) (bits : List Bool) : WordVersion :=
  { w with version := w.version+1, bits := bits }

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- The actual BF key numbers, shared by all installed side/parity data. -/
def keyId : Tile.Construction.Family.SelectKeyedRoute.Key → Nat
  | .align => 0 | .pace => 2 | .fup => 1 | .bterm => 3

/-- A generic final CBP row, for SELECT, AL/PA and OUT alike. The source
start is an explicit parameter, never reconstructed from a public key. -/
structure CbpExit (word : WordVersion) (side : Fin 4) (odd : Bool) (start : Nat) where
  column : Fin word.bits.length
  final : column.val+1 = word.bits.length
  trace : CbpColumn side odd start word.bits column
  key : Tile.Construction.Family.SelectKeyedRoute.Key
  live : (cbpData side odd).keyOf trace.row.t = keyId key

def CbpExit.output {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) : List Bool :=
  exit.trace.writtenPrefix ++ [exit.trace.row.bp]

def CbpExit.extraMoves {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) : List StringMove :=
  [(Position.translate (cbpStationOrigin side odd word.bits.length exit.column.val) (pos 31 2 0),
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
        ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t))))]

def CbpExit.returnMoves {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) : List StringMove :=
  (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length-1)).map fun m =>
    (m.1,Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key) m.2))

/-- Authentication of this root is an actual-history theorem. The static
root begins AFTER the selected choice, and so may retain the chosen record
and canonical output. It is not a pending SELECT-reader record. -/
structure Root where
  selected : EntryRef
  word : WordVersion
  side : Fin 4
  parity : Bool
  frame : NativeFrame
  frame_eq : frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side
  content : Tile.Construction.Passes.Out.CarriedWord.Content
  live : Nat × Fin 4
  chosen : Fin content.n
  firstLive : 1 ≤ live.1
  lastLive : live.1 ≤ content.n
  framed : Tile.Construction.Select.Select.Framed content
  wellFormed : content.WF
  word_eq : word.bits = true :: Tile.Construction.Select.SiteIndex.bits
    (Tile.Construction.Passes.Out.CarriedWord.render content
        (Tile.Construction.Passes.Out.CarriedWord.stage live chosen.val content.n 0))

def Root.rawPhaseWord (root : Root) (phase : Nat) : List Bool :=
  true :: Tile.Construction.Select.SiteIndex.bits (Tile.Construction.Passes.Out.CarriedWord.render
      root.content
    (Tile.Construction.Passes.Out.CarriedWord.stage root.live root.chosen.val root.content.n phase))

def Root.phaseWord (root : Root) (phase : Nat) : WordVersion :=
  { root.word with version := root.word.version+phase, bits := root.rawPhaseWord phase }

def Root.phaseParity (root : Root) (phase : Nat) : Bool :=
  Tile.Construction.Align.PaceJ.passParity root.parity phase

def Root.phaseFrame (root : Root) (phase : Nat) : NativeFrame :=
  root.frame.shift (pos 0 (17*((phase+1 : Nat) : Int)) 0)

def Root.phaseStart (root : Root) (phase : Nat) : Nat :=
  ((Tile.Construction.Align.Chain.phaseT root.side root.parity phase).phaseStart root.chosen.val
      phase).val

def Root.phaseKey (root : Root) (phase : Nat) : Tile.Construction.Family.SelectKeyedRoute.Key :=
  if phase+1 ≤ root.chosen.val then .align
  else if phase+1 ≤ root.content.n then .pace else .fup

def Root.fupWord (root : Root) (pass : Fin 9) : WordVersion :=
  { root.word with version := root.word.version+(root.content.n+1)+pass.val,
                   bits := root.rawPhaseWord (root.content.n+1) }

def Root.fupFirstParity (root : Root) : Bool :=
  Tile.Construction.Passes.Fup.Stage.parAt root.parity (root.content.n+2)

def Root.fupParity (root : Root) (pass : Fin 9) : Bool :=
  Tile.Construction.Passes.Fup.Stage.parAt root.fupFirstParity pass.val

def Root.fupFirstFrame (root : Root) : NativeFrame :=
  root.frame.shift (pos 0 (17*((root.content.n+2 : Nat) : Int)) 0)

def Root.fupFrame (root : Root) (pass : Fin 9) : NativeFrame :=
  root.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 pass.val)

def Root.fanWord (root : Root) : WordVersion :=
  { root.word with version := root.word.version+(root.content.n+1)+9,
                   bits := root.rawPhaseWord (root.content.n+1) }

def Root.fanParity (root : Root) : Bool := Tile.Construction.Passes.Fup.Stage.parAt
    root.fupFirstParity 9

def Root.fanFrame (root : Root) : NativeFrame :=
  root.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 9)

def Root.fanStateAt (root : Root) (column : Nat) : Tile.Construction.Passes.Fan.Core.State :=
  (Tile.Construction.Passes.Fan.StructuralWord.fanRun
      Tile.Construction.Passes.Fan.StructuralWord.fanInit (root.fanWord.bits.take column)).2

def Root.fanFinalState (root : Root) : Tile.Construction.Passes.Fan.Core.State :=
  (Tile.Construction.Passes.Fan.StructuralWord.fanRun
      Tile.Construction.Passes.Fan.StructuralWord.fanInit root.fanWord.bits).2

def Root.bayWord (root : Root) (bay : Fin 3) (fork : EntryRef) : WordVersion :=
  { root.fanWord.write ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
      Tile.Construction.Passes.Fan.StructuralWord.fanInit root.fanWord.bits).1.map
      (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay)) with anchor := fork }

def Root.bayFrame (root : Root) (bay : Fin 3) : NativeFrame :=
  root.fanFrame.shift (pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay))

/-- FUP's own decoded entries are rendered by its installed label map.
The two old bonus FAN receivers are not used by any piece below. -/
def fupTile (side : Fin 4)
    (t : Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fup.String.outerFrame side)
      (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side) t)

def fanTile (side : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side)
      (GlueLift.liftTile (Tile.Construction.Passes.Fan.String.labelName side) t)

def fupMoves (side : Fin 4) (offset : Position 3)
    (entries : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) : List StringMove :=
  entries.map fun e =>
    let m := Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry e
    (Position.translate offset m.1,fupTile side m.2)

/-- The serial FAN trunk excludes its separate gate children. In the
installed `headPiece` those children are interleaved with these points,
so that flattened list's preceding element is not the trunk predecessor. -/
def fanHead (side : Fin 4) (parity : Bool) : List StringMove :=
  (List.finRange (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length).map fun i =>
    let q := Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
        (-1)) i
    (pos q.1 q.2.1 q.2.2,fanTile side (Tile.Construction.Passes.Fan.Route.headTile parity (-1) i))

def fanReset (side : Fin 4) (parity : Bool) (length : Nat) : List StringMove :=
  let x : Int := 32*((length-1 : Nat) : Int)+31
  let raw := Tile.Construction.Passes.Fan.Route.tailPiece parity x ++
    [(pos x 8 5,Tile.Construction.Passes.Fan.Route.tailForkTile parity)] ++
    ((List.range length).reverse.flatMap fun i =>
      Tile.Construction.Passes.Fan.Route.segmentPiece parity (decide (i+1 = length)) (i+1))
  raw.map fun m => (m.1,fanTile side m.2)

inductive SourcePiece where
  | cbpStation (root : Root) (phase : Fin (root.content.n+1))
      (column : Fin (root.phaseWord phase.val).bits.length)
      (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits column)
  | cbpExtra (root : Root) (phase : Fin (root.content.n+1))
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val)
  | cbpReturn (root : Root) (phase : Fin (root.content.n+1))
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val)
  | fupStation (root : Root) (pass : Fin 9) (column : Fin (root.fupWord pass).bits.length)
  | fupPrefix (root : Root) (pass : Fin 9)
  | fupSegment (root : Root) (pass : Fin 9) (segment : Fin (root.fupWord pass).bits.length)
  | fupHead (root : Root) (pass : Fin 9)
  | fanStation (root : Root) (column : Fin root.fanWord.bits.length)
  | fanReset (root : Root) (live : root.fanFinalState = .done)
  | fanHead (root : Root) (live : root.fanFinalState = .done)
  | fanGate (root : Root) (live : root.fanFinalState = .done) (bay : Fin 3)

def SourcePiece.root : SourcePiece → Root
  | .cbpStation root _ _ _ | .cbpExtra root _ _ _ | .cbpReturn root _ _ _
  | .fupStation root _ _ | .fupPrefix root _ | .fupSegment root _ _ | .fupHead root _
  | .fanStation root _ | .fanReset root _ | .fanHead root _ | .fanGate root _ _ => root

def SourcePiece.word : SourcePiece → WordVersion
  | .cbpStation root phase _ _ | .cbpExtra root phase _ _ | .cbpReturn root phase _ _ =>
      root.phaseWord phase.val
  | .fupStation root pass _ | .fupPrefix root pass | .fupSegment root pass _
  | .fupHead root pass => root.fupWord pass
  | .fanStation root _ | .fanReset root _ | .fanHead root _ | .fanGate root _ _ => root.fanWord

def SourcePiece.frame : SourcePiece → NativeFrame
  | .cbpStation root phase _ _ | .cbpExtra root phase _ _ | .cbpReturn root phase _ _ =>
      root.phaseFrame phase.val
  | .fupStation root pass _ | .fupPrefix root pass | .fupSegment root pass _
  | .fupHead root pass => root.fupFrame pass
  | .fanStation root _ | .fanReset root _ | .fanHead root _ | .fanGate root _ _ => root.fanFrame

def SourcePiece.moves : SourcePiece → List StringMove
  | .cbpStation root phase c trace =>
      let D := cbpData root.side (root.phaseParity phase.val)
      let offset := cbpStationOrigin root.side (root.phaseParity phase.val)
        (root.phaseWord phase.val).bits.length c.val
      (D.slots trace.row.b trace.row.bp).map fun slot =>
        (Position.translate offset slot.1,
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              root.side)
            (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
              (root.phaseParity phase.val,l)) (D.tile slot.2.1 trace.row)))
  | .cbpExtra _ _ exit _ => exit.extraMoves
  | .cbpReturn _ _ exit _ => exit.returnMoves
  | .fupStation root pass c =>
      fupMoves root.side
        (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
          (root.fupWord pass).bits.length c.val)
        (Tile.Construction.Passes.Fup.Tables.stationTable pass (root.fupParity pass)
          ((root.fupWord pass).bits[c.val]'c.isLt))
  | .fupPrefix root pass =>
      fupMoves root.side
        (columnOrigin (root.fupWord pass).bits.length ((root.fupWord pass).bits.length-1))
        (Tile.Construction.Passes.Fup.RouteTables.prefixTable pass (root.fupParity pass))
  | .fupSegment root pass segment =>
      fupMoves root.side
        ((Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).origin
          ((root.fupWord pass).bits.length-1-segment.val))
        (Tile.Construction.Passes.Fup.RouteTables.segTable pass (root.fupParity pass)
            (decide (segment.val = 0)))
  | .fupHead root pass =>
      fupMoves root.side 0 (Tile.Construction.Passes.Fup.RouteTables.headTable pass
          (root.fupParity pass))
  | .fanStation root c =>
      let offset := stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity)
        root.fanWord.bits.length c.val
      (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
        (root.fanWord.bits[c.val]'c.isLt)).map fun m =>
          (Position.translate offset m.1,fanTile root.side m.2)
  | .fanReset root _ =>
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset root.side root.fanParity
        root.fanWord.bits.length
  | .fanHead root _ =>
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead root.side root.fanParity
  | .fanGate root _ bay =>
      [(pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay),
        fanTile root.side (Tile.Construction.Passes.Fan.Core.gateTile root.fanParity bay))]

def SourcePiece.producer : SourcePiece → Position 3
  | .cbpStation root phase c _ =>
      Position.translate (cbpStationOrigin root.side (root.phaseParity phase.val)
        (root.phaseWord phase.val).bits.length c.val) (pos (-1) 1 0)
  | .cbpExtra root phase exit _ =>
      Position.translate (cbpStationOrigin root.side (root.phaseParity phase.val)
        (root.phaseWord phase.val).bits.length exit.column.val) (pos 31 1 0)
  | .cbpReturn root phase exit _ =>
      Position.translate (cbpStationOrigin root.side (root.phaseParity phase.val)
        (root.phaseWord phase.val).bits.length exit.column.val) (pos 31 2 0)
  | .fupStation root pass c =>
      Position.translate (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver
          (root.fupParity pass))
        (root.fupWord pass).bits.length c.val) (pos (-1) 1 0)
  | .fupPrefix root pass =>
      Position.translate
        (columnOrigin (root.fupWord pass).bits.length ((root.fupWord pass).bits.length-1))
            (pos 31 1 0)
  | .fupSegment root pass segment =>
      Position.translate ((Tile.Construction.Passes.Fup.Route.routeDriver pass
          (root.fupParity pass)).origin
        ((root.fupWord pass).bits.length-1-segment.val)) (pos 31 8 5)
  | .fupHead _ _ | .fanHead _ _ => pos (-1) 8 5
  | .fanStation root c =>
      Position.translate (stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver
          root.fanParity)
        root.fanWord.bits.length c.val) (pos (-1) 1 0)
  | .fanReset root _ =>
      Position.translate (columnOrigin root.fanWord.bits.length (root.fanWord.bits.length-1))
        (pos 31 1 0)
  | .fanGate _ _ bay => pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ bay-1)

def SourcePiece.choiceReached : SourcePiece → Nat → Bool
  | .cbpStation root phase _ trace,i =>
      (((cbpData root.side (root.phaseParity phase.val)).slots trace.row.b trace.row.bp).take
          (i+1)).any
        (fun slot => decide (slot.2.2 = Tile.Construction.Select.Select.Mode.choice))
  | .cbpExtra ..,_ | .cbpReturn ..,_ => true
  | _,_ => false

structure Occurrence where
  ref : EntryRef
  parent : EntryRef
  source : SourcePiece
  index : Fin source.moves.length
  choice : Option EntryRef
  choice_eq : choice.isSome = source.choiceReached index.val

def Occurrence.frame (r : Occurrence) : NativeFrame := r.source.frame

def Occurrence.word (r : Occurrence) : WordVersion := r.source.word

def Occurrence.owner (r : Occurrence) : Position 2 := r.word.sender

def Occurrence.localMove (r : Occurrence) : StringMove := r.source.moves[r.index.val]'r.index.isLt

def Occurrence.position (r : Occurrence) : Position 3 := r.frame.place r.localMove.1

def Occurrence.tile (r : Occurrence) : PhysicalTile 3 String := r.localMove.2

def Occurrence.predecessorLocal (r : Occurrence) : Position 3 :=
  if h : r.index.val = 0 then r.source.producer
  else (r.source.moves[r.index.val-1]'(by omega)).1

def Occurrence.predecessorPosition (r : Occurrence) : Position 3 :=
  r.frame.place r.predecessorLocal

def Occurrence.inputFace (r : Occurrence) : Direction 3 :=
  r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)

/-- The choice interpretation is generic in the source header. -/
def choiceBinding (word : WordVersion) (side : Fin 4) (odd : Bool) (start : Nat)
    (column : Fin word.bits.length) (trace : CbpColumn side odd start word.bits column)
    (frame : NativeFrame) (upto : Nat) (ref : EntryRef)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∃ (i : Fin ((cbpData side odd).slots trace.row.b trace.row.bp).length),
    i.val ≤ upto ∧
    let slot := ((cbpData side odd).slots trace.row.b trace.row.bp)[i.val]'i.isLt
    slot.2.2 = Tile.Construction.Select.Select.Mode.choice ∧
    HistoryBinding seed event ref
      (frame.place (Position.translate (cbpStationOrigin side odd word.bits.length column.val)
          slot.1))
      (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
          ((cbpData side odd).tile slot.2.1 trace.row)))

def CbpExit.choiceBinding {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) (frame : NativeFrame) (ref : EntryRef)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  Dispatch.choiceBinding word side odd start exit.column exit.trace frame
    ((cbpData side odd).slots exit.trace.row.b exit.trace.row.bp).length ref seed event

def Occurrence.ChoiceBinding (r : Occurrence) (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  match r.source,r.choice with
  | .cbpStation root phase column trace,some ref =>
      Dispatch.choiceBinding (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val) column trace r.frame r.index.val ref seed event
  | .cbpExtra _ _ exit _,some ref | .cbpReturn _ _ exit _,some ref =>
      exit.choiceBinding r.frame ref seed event
  | _,none => True
  | _,some _ => False

/-- Fork/reset edges and whole-pass seams are distinct from a serial
source subpath. The final-row output equation retains the actual selected
CBP row rather than reconstructing it from a public reset label. -/
inductive PieceJoin : SourcePiece → SourcePiece → Prop
  | cbpNext (root : Root) (phase : Fin (root.content.n+1))
      (c d : Fin (root.phaseWord phase.val).bits.length)
      (before : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits c)
      (after : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits d)
      (column : d.val = c.val+1) (control : after.state = before.row.t)
      (written : after.writtenPrefix = before.writtenPrefix ++ [before.row.bp]) :
      PieceJoin (.cbpStation root phase c before) (.cbpStation root phase d after)
  | cbpReset (root : Root) (phase : Fin (root.content.n+1))
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val) :
      PieceJoin (.cbpStation root phase exit.column exit.trace) (.cbpExtra root phase exit key)
  | cbpBody (root : Root) (phase : Fin (root.content.n+1))
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val) :
      PieceJoin (.cbpExtra root phase exit key) (.cbpReturn root phase exit key)
  | cbpPhase (root : Root) (phase next : Fin (root.content.n+1))
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val)
      (step : next.val = phase.val+1)
      (output : exit.output = (root.phaseWord next.val).bits)
      (c : Fin (root.phaseWord next.val).bits.length) (first : c.val = 0)
      (trace : CbpColumn root.side (root.phaseParity next.val) (root.phaseStart next.val)
        (root.phaseWord next.val).bits c) :
      PieceJoin (.cbpReturn root phase exit key) (.cbpStation root next c trace)
  | cbpFup (root : Root) (phase : Fin (root.content.n+1))
      (last : phase.val = root.content.n)
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val)
      (output : exit.output = (root.fupWord 0).bits)
      (c : Fin (root.fupWord 0).bits.length) (first : c.val = 0) :
      PieceJoin (.cbpReturn root phase exit key) (.fupStation root 0 c)
  | fupNext (root : Root) (pass : Fin 9)
      (c d : Fin (root.fupWord pass).bits.length) (column : d.val = c.val+1) :
      PieceJoin (.fupStation root pass c) (.fupStation root pass d)
  | fupReset (root : Root) (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length)
      (last : c.val+1 = (root.fupWord pass).bits.length) :
      PieceJoin (.fupStation root pass c) (.fupPrefix root pass)
  | fupFirstSegment (root : Root) (pass : Fin 9)
      (segment : Fin (root.fupWord pass).bits.length) (first : segment.val = 0) :
      PieceJoin (.fupPrefix root pass) (.fupSegment root pass segment)
  | fupSegment (root : Root) (pass : Fin 9)
      (segment next : Fin (root.fupWord pass).bits.length) (step : next.val = segment.val+1) :
      PieceJoin (.fupSegment root pass segment) (.fupSegment root pass next)
  | fupHead (root : Root) (pass : Fin 9) (segment : Fin (root.fupWord pass).bits.length)
      (last : segment.val+1 = (root.fupWord pass).bits.length) :
      PieceJoin (.fupSegment root pass segment) (.fupHead root pass)
  | fupPass (root : Root) (pass next : Fin 9) (step : next.val = pass.val+1)
      (c : Fin (root.fupWord next).bits.length) (first : c.val = 0) :
      PieceJoin (.fupHead root pass) (.fupStation root next c)
  | fupFan (root : Root) (pass : Fin 9) (last : pass.val = 8)
      (c : Fin root.fanWord.bits.length) (first : c.val = 0) :
      PieceJoin (.fupHead root pass) (.fanStation root c)
  | fanNext (root : Root) (c d : Fin root.fanWord.bits.length) (column : d.val = c.val+1) :
      PieceJoin (.fanStation root c) (.fanStation root d)
  | fanReset (root : Root) (c : Fin root.fanWord.bits.length)
      (last : c.val+1 = root.fanWord.bits.length) (live : root.fanFinalState = .done) :
      PieceJoin (.fanStation root c) (.fanReset root live)
  | fanHead (root : Root) (live : root.fanFinalState = .done) :
      PieceJoin (.fanReset root live) (.fanHead root live)

def ChoiceStep (parent child : Occurrence) : Prop :=
  match parent.choice with
  | some ref => child.choice = some ref
  | none => child.choice = none ∨ child.choice = some child.ref

/-- A pending CBP physical presentation may refine to a different actual
row only with its complete previously held source prefix unchanged. -/
def PendingRefinement (parent child : Occurrence) : Prop :=
  match parent.source,child.source with
  | .cbpStation root phase c before,.cbpStation root' phase' c' after =>
      root = root' ∧ phase.val = phase'.val ∧ c.val = c'.val ∧
      before.state = after.state ∧ before.writtenPrefix = after.writtenPrefix ∧
      parent.choice = none ∧
      parent.source.moves.take (parent.index.val+1) =
        child.source.moves.take (parent.index.val+1)
  | _,_ => False

/-- The final row stays bound through its extra and keyed return. A new
column/pass starts with no choice reference. -/
def JoinChoice (parent child : Occurrence) : Prop :=
  match parent.source,child.source with
  | .cbpStation ..,.cbpExtra .. | .cbpExtra ..,.cbpReturn .. =>
      child.choice = parent.choice
  | _,_ => child.choice = none

/-- The actual FAN fork position, from the structural trunk's source
function. The gate is a branch child and is never the trunk's predecessor. -/
def FanBranch (parent child : Occurrence) : Prop :=
  match parent.source,child.source with
  | .fanHead root live,.fanGate root' live' bay =>
      root = root' ∧ child.index.val = 0 ∧
      ∃ i : Fin (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length,
        parent.index.val = i.val ∧
        Tile.Construction.Passes.Fan.Route.forkBay (-1)
          (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
              (-1)) i) = some bay
  | _,_ => False

inductive SourceGraph : Occurrence → Occurrence → Prop
  | serial (parent child : Occurrence) (source : parent.source = child.source)
      (index : child.index.val = parent.index.val+1) (choice : ChoiceStep parent child) :
      SourceGraph parent child
  | pending (parent child : Occurrence) (index : child.index.val = parent.index.val+1)
      (refine : PendingRefinement parent child) (choice : ChoiceStep parent child) :
      SourceGraph parent child
  | join (parent child : Occurrence) (join : PieceJoin parent.source child.source)
      (last : parent.index.val+1 = parent.source.moves.length) (first : child.index.val = 0)
      (choice : JoinChoice parent child) : SourceGraph parent child
  | fanBranch (parent child : Occurrence) (branch : FanBranch parent child) :
      SourceGraph parent child

structure SourceSuccessor (parent child : Occurrence) : Prop where
  graph : SourceGraph parent child
  parent_eq : child.parent = parent.ref
  position : parent.position = child.predecessorPosition
  adjacent : nbr child.position child.inputFace = parent.position
  port : ∃ g : String, child.tile child.inputFace = some g ∧
    parent.tile child.inputFace.opposite = some g

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch



end

-- source: Tile.Construction.Passes.Tdn.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace SourceRoute

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Passes.Tdn.StructJ (entsN)

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

def previous (pred : Pt) (xs : List Ent) (i : Nat) : Pt :=
  match i with
  | 0 => pred
  | k+1 => ((xs[k]?).map Ent.c).getD pred

def offset (c : Nat) : Position 3 := pos (32*(c : Int)) 0 0

def renderEntry (f : NativeFrame) (word : WordVersion)
    (jm : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (col : Fin word.bits.length) (en : Ent) : StringMove :=
  (Position.translate (offset col.val) (P en.c),
    Tile.Construction.Frames.Frozen.tile f.turn
      (Tile.Construction.Passes.Tdn.StationOrient.strTile jm p (word.bits[col.val]'col.isLt) en))

end

end SourceRoute

end Tile.Construction.Passes.Tdn.StationRegistration

namespace Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

end

end Tile.Construction.Passes.Tdn.StationRegistration.SourceRoute



end

-- source: Tile.Construction.Passes.Fan.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.Driver

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

abbrev FMove := PhysicalMove 3 Label

def native (root : Dispatch.Root) (col : Fin root.fanWord.bits.length) : List FMove :=
  stationPiece root.fanParity (root.fanStateAt col.val) (root.fanWord.bits[col.val]'col.isLt)

def offset (col : Nat) : Position 3 := pos (32*(col : Int)) 0 0

def renderMove (root : Dispatch.Root) (col : Nat) (m : FMove) : StringMove :=
  (Position.translate (offset col) m.1,Dispatch.fanTile root.side m.2)

end

end Tile.Construction.Passes.Fan.StationRegistration



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

/-- Two slots meet with one symbolic face: `y` is on face `o` of `x`, and the facing faces
are the same symbolic face (so they carry one label at every row). -/
def KLink (x y : Slot) : Prop :=
  ∃ o : Direction 3, nbr x.1 o = y.1 ∧
    ∃ F, x.2.1.face o = some F ∧ y.2.1.face o.opposite = some F

/-- Consecutive slots are symbolically linked. -/
def KChain : List Slot → Prop
  | x :: y :: rest => KLink x y ∧ KChain (y :: rest)
  | _ => True

/-- The station facts used by the links, for one data. -/
structure Good (D : Data) : Prop where
  chain : ∀ b bp, KChain (D.slots b bp)
  last : ∀ b bp, ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
    x.2.1.face zp = some (D.launchClass, [Sel.t]) ∧ x.2.1.face yp = some (D.resetClass, [Sel.key])
  head : ∀ b bp, ∃ y, (D.slots b bp).head? = some y ∧ y.1 = pos (-1) 1 1 ∧
    y.2.1.face zm = some (D.launchClass, [Sel.s])
  headKey : ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k])

/-- The CBP station of row `r` at column `c` of an `L`-column word, placed by `f`. -/
def stationMoves (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (r : Row) :
    List Move :=
  ((cbpData side odd).slots r.b r.bp).map fun slot =>
    (f.place (Position.translate (cbpStationOrigin side odd L c) slot.1),
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
          ((cbpData side odd).tile slot.2.1 r)))

/-- The handoff head tile of a live key at the fork's `+y` neighbour `(31,2,0)`. -/
def headMove (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (k : Nat) : Move :=
  (f.place (Position.translate (cbpStationOrigin side odd L c) (Tile.Checker.TreeStock.pos 31 2 0)),
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
        ((cbpData side odd).head k)))

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Passes.Fup.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StationRegistration.Route

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

variable {code : CanonicalTargetCode 2}

def entries (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : List Entry :=
  Tile.Construction.Passes.Fup.Tables.stationTable pass (root.fupParity pass)
    ((root.fupWord pass).bits[column.val]'column.isLt)

def offset (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : Position 3 :=
  stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
    (root.fupWord pass).bits.length column.val

def finality (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : Bool :=
  decide (column.val+1 = (root.fupWord pass).bits.length)

def exit (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : Entry :=
  Tile.Construction.Passes.Fup.Tables.exitTable pass (root.fupParity pass)
      (finality root pass column)

abbrev stationRoute (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : List Entry :=
  entries root pass column ++ [exit root pass column]

def blockers (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) : List Cell :=
  [Tile.Construction.Passes.Fup.Fup.readGuardCell ((root.fupWord
      pass).bits[column.val]'column.isLt),
   Tile.Construction.Passes.Fup.Fup.exitGuardCell (finality root pass column), (-1,1,0)]

def move (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (entry : Entry) : StringMove :=
  (Position.translate (offset root pass column) (decodeEntry entry).1,
   Dispatch.fupTile root.side (decodeEntry entry).2)

end

end Tile.Construction.Passes.Fup.StationRegistration.Route

namespace Tile.Construction.Passes.Fup.StationRegistration.Material

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

end

end Tile.Construction.Passes.Fup.StationRegistration.Material

namespace Tile.Construction.Passes.Fup.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.StationRegistration.Route

noncomputable section

end

end Tile.Construction.Passes.Fup.StationRegistration



end

-- source: Tile.Construction.Passes.Fup.FanExitCapCover
section

set_option autoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanExitCapGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

/-- Current forward column c is produced by reverse return segment L-1-c. -/
def reverseColumn {length : Nat} (column : Fin length) : Fin length :=
  ⟨length - 1 - column.val, by have bound := column.isLt; omega⟩

theorem fup_length_pos (root : Dispatch.Root) (pass : Fin 9) :
    0 < (root.fupWord pass).bits.length := by
  simp [Dispatch.Root.fupWord, Dispatch.Root.rawPhaseWord]

/-- The first actual return segment is defined without an external length premise. -/
def zeroSegment (root : Dispatch.Root) (previous : Fin 9) :
    Fin (root.fupWord previous).bits.length :=
  ⟨0, fup_length_pos root previous⟩

end

end Tile.Construction.Passes.Fup.FanExitCapGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

end

end Tile.Construction.Passes.Fup.FanExitCapCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

end

end Tile.Construction.Passes.Fup.FanExitCapCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

end

end Tile.Construction.Passes.Fup.FanExitCapCover



end

-- source: Tile.Construction.Passes.Fan.HeadRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.HeadSegments Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadLocal

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

theorem head_length (root : Dispatch.Root) (live : root.fanFinalState = .done) :
    (Dispatch.SourcePiece.fanHead root live).moves.length = (headPoints (-1)).length := by
  simp only [Dispatch.SourcePiece.moves,Dispatch.fanHead,List.length_map,List.length_finRange]

def headIndex (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live) :
        Fin (headPoints (-1)).length :=
  ⟨r.index.val,by
    have length := congrArg (fun s : Dispatch.SourcePiece => s.moves.length) source
    rw [head_length] at length
    exact lt_of_lt_of_eq r.index.isLt length⟩

end

end Tile.Construction.Passes.Fan.HeadRegistration



end

-- source: Tile.Construction.Passes.Delay.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationParents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame Engine columnOrigin)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

noncomputable section

/-- The source reference system is used ONLY for its verified positive
bonds; the post-map system is the existing concrete native String platform.
Composition order: source label spelling, original source +32*c offset,
exact outer quarter turn, exact native frame origin. -/
def delayFrameMap (f : NativeFrame) (v : Position 3) :
    Tile.Construction.Passes.Lift.PaintChain.MoveMap refDly.glue :=
  ((Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate f.origin).comp
    (Tile.Construction.Passes.Lift.PaintChain.MoveMap.rotate
        (Tile.Construction.Native.QT.rhoPow f.turn.val))).comp
    ((Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate v).comp
      (Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel (G := refDly.glue)
        (fun g : Tile.Construction.Passes.Delay.Core.Label =>
          Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g f.turn)))

end

end Tile.Construction.Passes.Delay.StationParents



end


