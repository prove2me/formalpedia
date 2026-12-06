-- Prove2me | Definitions.hex_ce.hex_34.Def_Tile_Construction_Passes_Delay_DepositCatalogSources_grp
-- name    : Tile_Construction_Passes_Delay_DepositCatalogSources_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:31:15.068824+00:00
-- url     : https://prove2.me/theorems/ce347c50-9ffd-4796-894c-598dbe23bfdf
-- title:
--   Passes.Delay.DepositCatalogSources and 11 more modules
-- statement:
--   Definition layer of 12 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Passes.Delay.PrefixReceivers`, `Tile.Construction.Passes.Delay.HeadIndexed`, `Tile.Construction.Passes.Delay.StageJ`, `Tile.Construction.Passes.Delay.SpellFacts`, `Tile.Construction.Passes.Lift.ProbeGeometry`, `Tile.Construction.Passes.Lift.SemanticWord`, `Tile.Construction.Passes.Lift.LftTravelReceiver`, `Tile.Construction.Passes.Delay.HeadConsumer`, `Tile.Construction.Passes.Delay.DepositProbeTailBoundary`, `Tile.Construction.Passes.Delay.DepositPrefixForeign`, `Tile.Construction.Passes.Fup.G4CensusReturn`, `Tile.Construction.Passes.Delay.DepositCatalogSources`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/PrefixReceivers.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/HeadIndexed.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/StageJ.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/SpellFacts.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/ProbeGeometry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/SemanticWord.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/LftTravelReceiver.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/HeadConsumer.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositProbeTailBoundary.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositPrefixForeign.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4CensusReturn.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositCatalogSources.lean

import Definitions.hex_3c.hex_d9.Def_Tile_Construction_Family_Select_grp
import Definitions.hex_7f.hex_9f.Def_Tile_Construction_Labels_Id
import Definitions.hex_fc.hex_6d.Def_Tile_Construction_Prefix_ReaderProbeTemplates
import Definitions.hex_0c.hex_58.Def_Tile_Construction_Passes_Delay_StageGeometry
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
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
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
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
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Defs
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
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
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
import Mathlib.Tactic.Abel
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.ToString
import Lean.Elab.Tactic.Omega

-- source: Tile.Construction.Passes.Delay.PrefixReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

def prefixIncoming (k : DKey) (i : Fin (prefixPoints 31 0 k).length) : Direction 3 :=
  Tile.Construction.Passes.Fan.StructuralGuide.toward (point (prefixPoints 31 0 k) i)
    (prior (prefixPoints 31 0 k) (31,1,0) i)

def prefixOutgoing (k : DKey) (i : Fin (prefixPoints 31 0 k).length) : Direction 3 :=
  if h : i.val+1 < (prefixPoints 31 0 k).length then
    Tile.Construction.Passes.Fan.StructuralGuide.toward (point (prefixPoints 31 0 k) i)
      (point (prefixPoints 31 0 k) ⟨i.val+1,h⟩)
  else if k.final then zp else xm

end Tile.Construction.Passes.Delay.PrefixReceivers



end

-- source: Tile.Construction.Passes.Delay.HeadIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

def headExit (μ : Mode) (p : Parity) (s : DState) : PhysicalMove 3 Label :=
  (pos (-1) 18 1, Tile.Construction.Passes.Delay.Driver.luTile μ p.flip (nextState (keyOf s)))

def sourceMoves (μ : Mode) (p : Parity) (s : DState) : List (PhysicalMove 3 Label) :=
  headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 ++ [headExit μ p s]

def sourceMove (μ : Mode) (p : Parity) (s : DState) (n : Nat) : PhysicalMove 3 Label :=
  ((sourceMoves μ p s)[n]?).getD (headExit μ p s)

def routePosition (n : Nat) : Position 3 :=
  (((headGeom ++ [pos (-1) 18 1])[n]?).getD (pos (-1) 18 1))

end Tile.Construction.Passes.Delay.HeadIndexed



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

/-- Every glue of strength one. -/
def unitGlue : GluePhysics Label := ⟨fun _ => 1⟩

/-- A tile of the DELAY stock (the first LU of the initial state). -/
def refTile : PhysicalTile 3 Label := Tile.Construction.Passes.Delay.Reader.readerTile .D .even
    initial false .lu

theorem refTile_mem : refTile ∈ delayFamily.stock := by
  apply (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff refTile).mpr
  left
  apply (Tile.Construction.Passes.Delay.Station.mem_stationFamily_stock_iff refTile).mpr
  refine ⟨.D, .even, initial, false, Tile.Construction.Passes.Delay.Reader.readerPos false .lu, ?_⟩
  simp [Tile.Construction.Passes.Delay.Station.stationPiece,
      Tile.Construction.Passes.Delay.Station.nativeStationPiece,
    Tile.Construction.Passes.Delay.Reader.readerPiece, refTile]

/-- **The DELAY reference system**: the typed DELAY stock (`delayFamily`), every glue of
strength one, temperature one, one-tile seed (only receivers are used). -/
def refDly : System 3 Label :=
  oneTileSystem unitGlue delayFamily.stock refTile refTile_mem

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



end

-- source: Tile.Construction.Passes.Delay.SpellFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFacts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core (Label)

/-- A label occurring on a face of a tile of the operational DELAY stock. -/
def StockLabel (g : Label) : Prop :=
  ∃ t ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock, ∃ d, t d = some g

/-- **The spelling facts of the stock**: no excursion label occurs, and the source spelling is
injective on stock labels. -/
structure SpellFacts : Prop where
  noExcursion : ∀ μ p k x, ¬ StockLabel (.excursion μ p k x)
  inj : ∀ a b, StockLabel a → StockLabel b →
    Tile.Construction.Passes.Delay.Spelling.spell a =
      Tile.Construction.Passes.Delay.Spelling.spell b → a = b
  /-- A north spelling has only its north preimage (any label). -/
  north_pre : ∀ (g : Label) (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (a : Tile.Construction.Passes.Delay.Core.NorthPort),
    Tile.Construction.Passes.Delay.Spelling.spell g =
      Tile.Construction.Passes.Delay.NorthSpelling.spell μ a → g = .north μ a

end Tile.Construction.Passes.Delay.SpellFacts



end

-- source: Tile.Construction.Passes.Lift.ProbeGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStore

open Tile.Construction.Prefix.ProbeNativeReturn Tile.Construction.Prefix.ProbeStationShift

open Tile.Construction.Prefix.ProbeGuide Tile.Construction.Prefix.ProbeStation

def rawStore (p b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  let ys := sourceStartY b
  let x := storeX p
  ([pos 0 ys 0] ++ (if p then [pos (-1) ys 0] else []) ++
    [pos x ys 1, pos x ys 2]) ++
  ((List.finRange (northRunCount b w)).map fun i => pos x (ys + 1 + (i.val : Int)) 2) ++
  if p then [pos (-1) y 2, pos (-1) y 1, pos 0 y 1, pos 1 y 1, pos 2 y 1, pos 2 y 0]
  else [pos 0 y 2, pos 1 y 2, pos 2 y 2, pos 2 y 1, pos 2 y 0]

def store (p b w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (rawStore p b w).flatMap fun q =>
    if q = pos (storeX p) y 2 then [pos (storeX p) y 2, northShift y q]
    else [northShift y q]

def returning (p w : Bool) : List (Position 3) :=
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let shifted := northShift y (pos q.1 q.2.1 q.2.2)
    if crossesDown p w i then [shifted, pos (if p then 5 else 3) y 3] else [shifted]

def tail (p w : Bool) : List (Position 3) :=
  (if p then [pos 7 1 0] else [pos 5 1 0, pos 6 1 0, pos 7 1 0]).map
    (northShift (sourceStoreY w))

def guide : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := thisPoint i
    pos q.1 q.2.1 q.2.2

/-- The exact source station path, with tile labels erased before any indexed
component is expanded. The final fork is part of this path. -/
def positions (p b w : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List ReaderRole).map
    (readerPos b) ++ store p b w ++ returning p w ++ tail p w ++ guide ++ [pos 31 1 0]

theorem rawStore_positions (p : Bool) (s : State) (b : Bool) :
    (rawStorePiece p s b).map Prod.fst = rawStore p b (step s b).1 := by
  cases p <;> simp [rawStorePiece, rawStore, evenTerminal, oddTerminal, storeX,
    List.map_append, List.map_map, Function.comp_def]

theorem store_positions (p : Bool) (s : State) (b : Bool) :
    (shiftedStorePiece p s b).map Prod.fst = store p b (step s b).1 := by
  rw [store, ← rawStore_positions p s b]
  simp only [shiftedStorePiece, List.map_flatMap, List.flatMap_map]
  congr 1
  funext m
  split_ifs <;> simp only [List.map_cons, List.map_nil, storeBridge]

theorem return_positions (p : Bool) (s : State) (b : Bool) :
    (shiftedReturnPiece p s b).map Prod.fst = returning p (step s b).1 := by
  simp only [shiftedReturnPiece, returning, List.map_flatMap]
  congr 1
  funext i
  split_ifs <;> simp_all only [List.map_cons, List.map_nil, returnBridge, Bool.false_eq_true,
      Bool.true_eq, ite_true, ite_false]

theorem tail_positions (p : Bool) (s : State) (b : Bool) :
    (shiftedLoTail p s b).map Prod.fst = tail p (step s b).1 := by
  cases p <;> simp only [shiftedLoTail, tail, Bool.false_eq_true, Bool.true_eq,
    ite_false, ite_true, evenLoTail, oddLoTail, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil]

/-- Exact full source erasure, for every semantic state and read bit. -/
theorem station_positions (p : Bool) (s : State) (b : Bool) :
    (stationPiece p s b).map Prod.fst = positions p b (step s b).1 := by
  simp only [stationPiece, nativePiece, positions, List.map_append,
    List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    store_positions, return_positions, tail_positions, readerPiece, guidePiece, guide]

/-- The original eight geometric templates encode parity/read/write flags. -/
def shape (p b w : Bool) : Nat :=
  (if p then 4 else 0) + (if b then if w then 1 else 3 else if w then 2 else 0)

/-- The source constructor reduces to each of the eight numeric coordinate lists.
This exact data bridge inspects no PState, tile decoder, source name, or stock row. -/
theorem source_geometry (p b w : Bool) :
    positions p b w = Tile.Construction.Prefix.Q6serGen.pgeom (shape p b w) := by
  cases p <;> cases b <;> cases w <;> rfl

/-- The actual typed station uses the original coordinate template determined
by its parity, read bit, and emitted bit. Numeric pgeoOf is not assumed here. -/
theorem station_geometry (p : Bool) (s : State) (b : Bool) :
    (stationPiece p s b).map Prod.fst =
      Tile.Construction.Prefix.Q6serGen.pgeom (shape p b (step s b).1) :=
  (station_positions p s b).trans (source_geometry p b (step s b).1)

end Tile.Construction.Passes.Lift.ProbeGeometry



end

-- source: Tile.Construction.Passes.Lift.SemanticWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Spelling

def station (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    List T.Placement :=
  (stationPiece true s b).map fun m =>
    ⟨Position.translate u m.1, physicalSpell m.2⟩

def first (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    T.Placement :=
  ⟨Position.translate u (readerPos b .lu), physicalSpell (readerTile true s b .lu)⟩

def last (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    T.Placement :=
  ⟨Position.translate u (pos 31 1 0), physicalSpell (forkTile true s b)⟩

def nextOrigin (u : Position 3) : Position 3 :=
  Position.translate u (pos 32 0 0)

def word (T : System 3 String) (u : Position 3) (s : State) :
    List Bool → List T.Placement
  | [] => []
  | b :: w => station T u s b ++ word T (nextOrigin u) (step s b).2 w

end Tile.Construction.Passes.Lift.SemanticWord



end

-- source: Tile.Construction.Passes.Lift.LftTravelReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftTravelReceiver

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (ym yp xm xp zm zp)

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inOK inLab)

open Tile.Construction.Passes.Lift.CopyFamily (lftFamily copyFamily nextLaunch setLastLaunch orderedPass shearedPass copySpell copyTile copyStationPiece modeSpell sourceBits WordIndex Pass Mode)

open Tile.Construction.Passes.Lift.Lft1Shear (lift1Family setFace)

open Tile.Construction.Passes.Lift.Lft1Route (routePieceN)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

def Sheared (l : String) : Prop := ∃ c k, l = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel c k

/-- **The face property** relative to an origin predicate `Orig`. -/
def FaceGood (Orig : PhysicalTile 3 String → Prop) (T : PhysicalTile 3 String) : Prop :=
  ∀ e l, T e = some l → Sheared l ∨ ∃ T₀, Orig T₀ ∧ T₀ e = some l

end Tile.Construction.Passes.Lift.LftTravelReceiver



end

-- source: Tile.Construction.Passes.Delay.HeadConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.HeadIndexed

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.IndexedRoute

def headOccupied (μ : Mode) (p : Parity) (s : DState) (n : Nat) : Finset (Position 3) :=
  rangeOccupied {pos (-1) 8 5} (sourceMove μ p s) n

end Tile.Construction.Passes.Delay.HeadConsumer



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

inductive Query where
  | reset (mode : Mode) (parity : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken)
  | tail (mode : Mode) (parity : Parity) (key : DKey)
  | excursion (mode : Mode) (parity : Parity) (phase : Nat)
      (bit first final : Bool) (index : Nat)

def querySpell : Query → String
  | .reset μ p t => Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t
  | .tail μ p k => Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork
  | .excursion μ p ph b f z n =>
      Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph b f z) (.excursionEdge n)

def framedQuery (q : Query) (j : Fin 4) : String :=
  Tile.Construction.Family.F0DelayTagged.render (querySpell q,j)

theorem render_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (s,j) =
        Tile.Construction.Labels.SourceSpell.frame s j := by
  unfold Tile.Construction.Family.F0DelayTagged.render Tile.Construction.Labels.SourceSpell.frame
      Tile.Construction.Labels.SourceSpell.suffix
  split_ifs <;> simp [String.append_assoc]

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

/-- The four query classes consumed by the replacement-boundary classifier.
The dormant case retains the actual source token condition. -/
def ForeignQuery (μ : Mode) (p : Parity) (g : String) : Prop :=
  (∃ k : DKey, k.live = true ∧
    g = Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) ∨
  (∃ s : DState, keyOf s = .dormant ∧
    g = Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) ∨
  (∃ k : DKey, k.live = true ∧
    g = Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) ∨
  (∃ (ph : Nat) (bit first final : Bool) (n : Nat),
    g = Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) ∨
  g = Tile.Construction.Family.F0DelayTagged.gateBase μ p

/-- Fixed query prefixes. The INVALID alternative permits a stronger grammar
lemma for every raw dormant spelling; ForeignQuery still restricts its tokens. -/
def queryHeads : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'D'], ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I'], ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i', 'l', '-', 'f', 'o', 'r', 'k', '[', 'e', ']', '#', 'D'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i', 'l', '-', 'f', 'o', 'r', 'k', '[', 'o', ']', '#', 'D'], ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'd', 'l', 'y', 'x', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'T', 'R', 'V', '.', 'H'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'T', 'R', 'V', '.', 'H']]

/-- Prefix-incomparability is checked only on the fixed literal grammar. -/
def SepC (pc : List Char) : Prop :=
  ∀ q ∈ queryHeads, ¬ pc <+: q ∧ ¬ q <+: pc

instance sepCDecidable (pc : List Char) : Decidable (SepC pc) := by unfold SepC; infer_instance

/-- A literal prefix that separates all four query classes. -/
def PrefixHead (l : String) : Prop := ∃ pc : List Char, SepC pc ∧ pc <+: l.toList

/-- The one unkeyed PROBE constructor is a proper prefix of a DELAY tail
base. Its allowed side/frame suffixes will be treated explicitly. -/
def probeTail (p : Bool) : String := Tile.Construction.Prefix.ProbeResetLN.spell (.tailFork p)

/-- Complete upper grammar: a separating prefix, or exactly an unkeyed
PROBE tail. This second alternative carries no arbitrary suffix closure. -/
def Head (l : String) : Prop := PrefixHead l ∨ ∃ p : Bool, l = probeTail p

/-- The upper grammar of a physical family. -/
abbrev FaceHead (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ l => Head l)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

/-- A rendered query begins with one of the four query-class prefixes. -/
def QueryC (pc : List Char) : Prop := ∃ q ∈ queryHeads, q <+: pc

instance queryCDecidable (pc : List Char) : Decidable (QueryC pc) := by
    unfold QueryC; infer_instance

def QueryStem (l : String) : Prop := QueryC l.toList

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Fup.G4CensusReturn
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J

/-- `l` is the label of some face of some move of `ms`. -/
def Occ (l : LL) (ms : List MoveL) : Prop := ∃ m ∈ ms, ∃ e, m.2 e = some l

/-- `l` is the label of some face of some tile of `ts`. -/
def OccT (l : LL) (ts : List (PhysicalTile 3 LL)) : Prop := ∃ t ∈ ts, ∃ e, t e = some l

/-- The tile of `cur` after the shear's change from its predecessor `a` (`afterBridgeL`). -/
def stage1 (a : Option MoveL) (cur : MoveL) : PhysicalTile 3 LL :=
  match a with
  | some a =>
      if crossesUpL a cur then (afterBridgeL cur (crossedGlueL a true) true).2
      else if crossesDownL a cur then (afterBridgeL cur (crossedGlueL a false) false).2
      else cur.2
  | none => cur.2

/-- Then the change towards its successor `c` (`beforeBridgeL`). -/
def stage2 (cur : MoveL) (t : PhysicalTile 3 LL) (c : Option MoveL) : PhysicalTile 3 LL :=
  match c with
  | some c =>
      if crossesUpL cur c then (beforeBridgeL (cur.1, t) (crossedGlueL cur true) true).2
      else if crossesDownL cur c then (beforeBridgeL (cur.1, t) (crossedGlueL cur false) false).2
      else t
  | none => t

/-- A move with its two neighbours in the unsheared list. -/
abbrev Nbr := Option MoveL × MoveL × Option MoveL

/-- The sheared tile of a move, from the move and its neighbours. -/
def eraseTile (x : Nbr) : PhysicalTile 3 LL := stage2 x.2.1 (stage1 x.1 x.2.1) x.2.2

def headOr : List MoveL → Option MoveL → Option MoveL
  | [], a => a
  | y :: _, _ => some y

/-- The moves of a segment with their neighbours (`prev` before it, `after` after it). -/
def segGo (prev after : Option MoveL) : List MoveL → List Nbr
  | [] => []
  | x :: xs => (prev, x, headOr xs after) :: segGo (some x) after xs

/-- The sheared tiles of a segment. -/
def segT (prev after : Option MoveL) (X : List MoveL) : List (PhysicalTile 3 LL) :=
  (segGo prev after X).map eraseTile

/-- The six faces of a tile. -/
def faces6 (t : PhysicalTile 3 LL) : List (Option LL) := [t xm, t xp, t ym, t yp, t zm, t zp]

end Tile.Construction.Passes.Fup.G4CensusReturn



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositPrefixForeign

/-- Source list combinators preserve a face grammar without rendering their
paths or traversing the generated inventory. -/
def ListHead (ts : List (PhysicalTile 3 String)) : Prop :=
  ∀ t ∈ ts, ∀ (e : Direction 3) (s : String), t e = some s → Head s

def SourcePrefix (pre s : String) : Prop := pre.toList <+: s.toList

instance sourcePrefixDecidable (pre s : String) : Decidable (SourcePrefix pre s) := by
  unfold SourcePrefix
  infer_instance

/-- Exactly the descriptor/repaired-source constructor groups proved here. -/
def SourceForeign : Tile.Construction.Labels.Inventory.Fam → Prop
  | .drp _ | .fan _ | .ret _ | .retSide _ _ | .seed | .q6d _ | .q6eStitch _ => True
  | _ => False

end Tile.Construction.Passes.Delay.DepositCatalogSources



end


