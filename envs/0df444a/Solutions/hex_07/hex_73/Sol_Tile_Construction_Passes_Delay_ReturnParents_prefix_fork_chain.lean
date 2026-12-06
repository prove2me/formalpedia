-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.ReturnParents.prefix_fork_chain
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T19:33:25.900636+00:00
-- url     : https://prove2.me/submissions/d4f34a60-1ef9-4395-842b-e18848c65277

import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Theorems.hex_1b.hex_30.Thm_Tile_Construction_Passes_Delay_PrefixIndexed_source_nodup
import Definitions.hex_06.hex_b4.Def_Tile_Construction_Passes_Delay_ReturnParents
import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Chain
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
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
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
import Init.Data.List.Attach
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Util
import Init.WF
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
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
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Defs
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
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Batteries.Data.Fin.Lemmas
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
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
import Init.Data.Vector.Basic
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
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
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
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
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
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
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Passes.Delay.IndexedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IndexedRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

theorem rangeOccupied_succ {d : Nat} {Label : Type*}
    (B : Finset (Position d)) (move : Nat → PhysicalMove d Label) (k : Nat) :
    rangeOccupied B move (k+1) = insert (move k).1 (rangeOccupied B move k) := by
  ext q
  simp [rangeOccupied,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro (hB | ⟨j,hj,rfl⟩)
    · exact Or.inr (Or.inl hB)
    · by_cases he : j = k
      · subst j; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j,by omega,rfl⟩)
  · rintro (he | hB | ⟨j,hj,rfl⟩)
    · exact Or.inr ⟨k,by omega,he.symm⟩
    · exact Or.inl hB
    · exact Or.inr ⟨j,by omega,rfl⟩

/-- Consecutive local steps assemble a route at its accumulated prefix cut.
The occupied-set successor law states exactly which current cell is inserted;
no parity, fixed terminal length, or receiver identity enters the induction. -/
theorem indexed_range_route {d : Nat} {Label : Type*} [DecidableEq Label]
    (S : System d Label) (index : PortIndex d Label)
    (move : Nat → PhysicalMove d Label)
    (occupied : Nat → Finset (Position d)) (count : Nat)
    (hsucc : ∀ k, occupied (k+1) = insert (move k).1 (occupied k))
    (hstep : ∀ k, k+1 < count →
      ∃ out, LocalStepOK S index (occupied k) ⟨move k,out,move (k+1)⟩)
    (n k : Nat) (hbound : k+n ≤ count) :
    RouteOK S index (occupied k) ((List.range' k n).map move) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S index (occupied k)
        ⟨move k,out,move (k+1)⟩) ∧ _
      constructor
      · exact hstep k (by omega)
      · have h := ih (k+1) (by omega)
        simpa only [hsucc,List.range'_succ,List.map_cons] using h

end Tile.Construction.Passes.Delay.IndexedRoute



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

/-- Axis interpolation keeps the first coordinate between its endpoints. -/
theorem axisSegment_x_between (a b q : Pt) (hq : q ∈ axisSegment a b) :
    min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 := by
  by_cases hx0 : b.1 - a.1 = 0
  · have hab : a.1 = b.1 := by omega
    by_cases hy0 : b.2.1 - a.2.1 = 0
    · have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
          (a.1, a.2.1,
            a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * ((i + 1 : Nat) : Int))) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1,
            a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
  · by_cases hp : 0 < b.1 - a.1
    · have hablt : a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
          (a.1 + ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn : i < (b.1 - a.1).natAbs := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
      omega
    · have hneg : b.1 - a.1 < 0 := by omega
      have hablt : ¬a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun (i : Nat) =>
          (a.1 + (-1 + -(i : Int)), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [show b.1 - a.1 = -(a.1 - b.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)] at hn'
      omega

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem toward_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward (shiftX d a) (shiftX d b) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.toward, shiftX, hp, hm]
  rfl

theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

theorem shiftX_injective (d : Int) : Function.Injective (shiftX d) := by
  intro a b h
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byCoord, bz⟩
  simp only [shiftX, Prod.mk.injEq] at h ⊢
  omega

theorem cleanAfter_shiftX (d : Int) (previous : Pt) (xs : List Pt) :
    cleanAfter (shiftX d previous) (xs.map (shiftX d)) =
      (cleanAfter previous xs).map (shiftX d) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons q rest ih =>
      by_cases h : q = previous
      · subst q
        simp [cleanAfter, ih]
      · have h' : shiftX d q ≠ shiftX d previous :=
          fun eq => h ((shiftX_injective d) eq)
        simp [cleanAfter, h, h', ih]

theorem cleanCorners_shiftX (d : Int) (xs : List Pt) :
    cleanCorners (xs.map (shiftX d)) =
      (cleanCorners xs).map (shiftX d) := by
  cases xs with
  | nil => rfl
  | cons q rest => simp [cleanCorners, cleanAfter_shiftX]

theorem tailPoints_shiftX (x d : Int) (fromZ1 : Bool) :
    tailPoints (x + d) 0 fromZ1 =
      (tailPoints x 0 fromZ1).map (shiftX d) := by
  have hc :
      ([(x+d,2,if fromZ1 then 1 else 0), (x+d,2,5),
        (x+d+1,2,5), (x+d+1,8,5)] : List Pt) =
      ([(x,2,if fromZ1 then 1 else 0), (x,2,5),
        (x+1,2,5), (x+1,8,5)] : List Pt).map (shiftX d) := by
    cases fromZ1 <;> simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  simp only [zero_add]
  rw [hc, polyline_shiftX]

theorem excursionCorners_shiftX (x d v : Int)
    (bit first final : Bool) :
    excursionCorners (x + d) 0 v bit first final =
      (excursionCorners x 0 v bit first final).map (shiftX d) := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, shiftX, add_assoc, add_comm, add_left_comm] <;>
    omega

theorem excursionPoints_shiftX (x d : Int) (phase : Nat)
    (bit first final : Bool) :
    excursionPoints (x + d) 0 phase bit first final =
      (excursionPoints x 0 phase bit first final).map (shiftX d) := by
  unfold excursionPoints
  rw [excursionCorners_shiftX, cleanCorners_shiftX, polyline_shiftX]

theorem prefixPoints_shiftX (x d : Int) (k : DKey) :
    prefixPoints (x + d) 0 k =
      (prefixPoints x 0 k).map (shiftX d) := by
  cases k with
  | idle phase => simpa [prefixPoints] using tailPoints_shiftX x d false
  | deposit phase bit first final =>
      cases final <;>
        simp [prefixPoints, excursionPoints_shiftX, tailPoints_shiftX,
          List.map_append, List.map_drop]
  | dormant => rfl

theorem prefixPoints_length (x : Int) (k : DKey) :
    (prefixPoints x 0 k).length = (prefixPoints 31 0 k).length := by
  have h := congrArg List.length (prefixPoints_shiftX 31 (x - 31) k)
  simpa using h

theorem prefixTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) (i : Fin (prefixPoints x 0 k).length) :
    prefixTile μ p k x 0 i =
      prefixTile μ p k 31 0
        ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩ := by
  have hp := prefixPoints_shiftX 31 (x - 31) k
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (prefixPoints x 0 k) (x,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k) i = _
  have h := serialTile_shiftX (x - 31) (prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k)
    ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Every present serial face is its incoming label, an indexed internal
output, or the declared final output. This holds even before proving that
input and output directions differ. -/
theorem serialTile_face_cases (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) (e : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge finalPort i e = some g) :
    (e = toward (point xs i) (prior xs producer i) ∧
      (if i.val = 0 then incoming else edge (i.val-1)) = g) ∨
    (∃ h : i.val+1 < xs.length,
      e = toward (point xs i) (point xs ⟨i.val+1,h⟩) ∧ edge i.val = g) ∨
    (¬i.val+1 < xs.length ∧ finalPort = some (e,g)) := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · left
    refine ⟨he,?_⟩
    simpa only [serialTile,he,↓reduceIte,Option.some.injEq] using hf
  · simp only [serialTile,he,↓reduceIte] at hf
    by_cases hn : i.val+1 < xs.length
    · simp only [hn,dite_true] at hf
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val+1,hn⟩)
      · right; left
        refine ⟨hn,hd,?_⟩
        simpa only [hd,↓reduceIte,Option.some.injEq] using hf
      · simp only [hd,↓reduceIte] at hf
        contradiction
    · simp only [hn,dite_false] at hf
      cases hfinal : finalPort with
      | none => simp only [hfinal] at hf; contradiction
      | some pair =>
        obtain ⟨d,l⟩ := pair
        by_cases hd : e = d
        · right; right
          refine ⟨hn,?_⟩
          have hg : l = g := by simpa only [hfinal,hd,↓reduceIte,Option.some.injEq] using hf
          simpa only [hd,hg] using hfinal
        · simp only [hfinal,hd,↓reduceIte] at hf
          contradiction

/-- The incoming face is always the source incoming label at zero, and
otherwise the immediately preceding indexed edge. -/
theorem serialTile_incoming_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (prior xs producer i)) =
      some (if i.val = 0 then incoming else edge (i.val-1)) := by
  simp [serialTile]

/-- With distinct ports, the internal output agrees with the source
constructor's outgoing assignment. -/
theorem serialTile_internal_out (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val+1 < xs.length)
    (hno : toward (point xs i) (prior xs producer i) ≠
      toward (point xs i) (point xs ⟨i.val+1,hn⟩)) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (point xs ⟨i.val+1,hn⟩)) = some (edge i.val) := by
  simp [serialTile,hn,hno.symm]

end Tile.Construction.Passes.Delay.SerialClassifier



end

-- source: Tile.Construction.Passes.Delay.StationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

@[simp] theorem north_ne_forbidden (μ : Mode) (port : NorthPort) (w : ForbiddenLabel) :
    Label.north μ port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem guide_ne_forbidden (μ : Mode) (p : Parity) (s : DState)
    (port : GuidePort) (w : ForbiddenLabel) :
    Label.guide μ p s port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem reset_ne_forbidden (μ : Mode) (p : Parity) (k : ResetToken)
    (w : ForbiddenLabel) :
    Label.resetStart μ p k ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

theorem noForbidden_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : ∀ w, g₁ ≠ forbiddenLabel w) (h₂ : ∀ w, g₂ ≠ forbiddenLabel w) :
    NoForbidden (tile2 d₁ g₁ d₂ g₂) := by
  intro e w
  simp only [tile2]
  split_ifs <;> simp_all

theorem noForbidden_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) (μ : Mode) :
    NoForbidden (tile2 d₁ (.north μ g₁) d₂ (.north μ g₂)) := by
  apply noForbidden_tile2
  · intro w; simp
  · intro w; simp

theorem noForbidden_readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : Tile.Construction.Passes.Delay.Reader.Role) : NoForbidden (readerTile μ p s b r) := by
  intro e w
  cases r <;> simp [readerTile] <;> try split_ifs <;> simp_all

theorem noForbidden_readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ readerPiece μ p s b) : NoForbidden x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForbidden_readerTile μ p s b r

theorem noForbidden_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoForbidden (guideTile μ p s i) := by
  intro e w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noForbidden_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoForbidden x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForbidden_guideTile μ p s i

theorem noForbidden_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startTile μ p s b) := by
  cases p <;> exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startSecondTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (bridgeStartTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (northCornerTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoForbidden (northRunTile μ p s b i) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoForbidden x.2 := by
  cases p
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_bridgeStartTile,
      noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .even s b i
    · exact noForbidden_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_startSecondTile,
      noForbidden_bridgeStartTile, noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .odd s b i
    · exact noForbidden_oddTerminal μ .odd s b (a, t) h

theorem noForbidden_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) :
    NoForbidden (changedStoreTile μ p s b q t) := by
  intro e w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoForbidden t := noForbidden_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_north_tile2 _ _ _ _ μ
    · simpa only [hbridge] using noForbidden_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noForbidden_changedStoreTile μ p s b q t ht

theorem noForbidden_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (returnTile μ p s b i) := by
  intro e w
  simp only [returnTile]
  split_ifs <;> simp

theorem noForbidden_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (changedReturnTile μ p s b i) := by
  intro e w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForbidden_returnTile μ p s b i e w

theorem noForbidden_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) : NoForbidden (changedLoTile μ p s b q t) := by
  intro e w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_changedReturnTile μ p s b i
    · exact noForbidden_north_tile2 _ _ _ _ μ
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForbidden_changedReturnTile μ p s b i

theorem noForbidden_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForbidden_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoForbidden t := by
      cases p
      · exact noForbidden_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noForbidden_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noForbidden_changedLoTile μ p s b q t ht

theorem noForbidden_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (forkTile μ p s b) := by
  intro e w
  simp only [forkTile]
  split_ifs <;> simp_all

theorem noForbidden_nativeStationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStationPiece μ p s b) : NoForbidden x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  · rcases List.mem_append.mp hfront with hreader | hstore
    · exact noForbidden_readerPiece μ p s b x hreader
    · exact noForbidden_nativeStorePiece μ p s b x hstore
  · exact noForbidden_nativeReturnPiece μ p s b x hreturn

theorem noForbidden_stationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ p s b) : NoForbidden x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact noForbidden_nativeStationPiece μ p s b x hnative
    · exact noForbidden_guidePiece μ p (delta s b).2 x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noForbidden_forkTile μ p s b

theorem stationFamily_noForbidden (e : Direction 3)
    (w : ForbiddenLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (forbiddenLabel w) := by
  obtain ⟨μ,p,s,b,q,hmem⟩ := (mem_stationFamily_stock_iff t).mp ht
  exact noForbidden_stationPiece μ p s b (q,t) hmem e w

end Tile.Construction.Passes.Delay.StationExclusion



end

-- source: Tile.Construction.Passes.Delay.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

/-- Route labels occur only in reset-route tiles, never in a station tile. -/
theorem stationFamily_noRoute (e : Direction 3) (μ : Mode) (p : Parity)
    (k : DKey) (port : RoutePort) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.route μ p k port) := by
  exact Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden e
      (.route μ p k port) t ht

end Tile.Construction.Passes.Delay.StructuralWestExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.West

open Tile.Construction.Passes.Delay.WestReceivers

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Construction.Passes.Delay.Inventory

end Tile.Construction.Passes.Delay.StructuralWestJoint



end

-- source: Tile.Construction.Passes.Delay.SegmentReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- Lift source-role uniqueness and station exclusion to the joint family.
The positive member must be an actual route-family tile, not an arbitrary key. -/
theorem delayFamily_fibre_singleton (e : Direction 3) (g : Label)
    (target : PhysicalTile 3 Label)
    (hstation : ∀ t ∈ stationFamily.stock, t e ≠ some g)
    (hrole : ∀ (μ : Mode) (p : Parity) (k : DKey) (r : Role k),
      roleTile μ p k r e = some g → roleTile μ p k r = target)
    (hmem : target ∈ routeFamily.stock) (hface : target e = some g) :
    delayFamily.fibre e (some g) = {target} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    rw [mem_delayFamily_stock_iff] at ht
    rcases ht with ht | ht
    · exact False.elim (hstation t ht hf)
    · obtain ⟨⟨⟨μ,p,s⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile μ p (keyOf s.val) r = t at hr
      rw [← hr] at hf ⊢
      simpa only [Finset.mem_singleton] using hrole μ p (keyOf s.val) r hf
  · intro ht
    have heq : t = target := by simpa using ht
    subst t
    exact ⟨(mem_delayFamily_stock_iff _).mpr (Or.inr hmem),hface⟩

end Tile.Construction.Passes.Delay.SegmentReceivers



end

-- source: Tile.Construction.Passes.Delay.SegmentStarts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentStarts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- A glue excluded from every internal and final output can occur only
at serial index zero, as the declared incoming label. -/
theorem serial_start_source (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (j : Fin xs.length) (e : Direction 3) (g : Label)
    (hedge : ∀ n, edge n ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g)
    (hf : serialTile xs producer incoming edge finalPort j e = some g) :
    j.val = 0 ∧ incoming = g := by
  obtain ⟨he,hg⟩ | ⟨hn,he,hg⟩ | ⟨hn,hg⟩ :=
    serialTile_face_cases xs producer incoming edge finalPort j e g hf
  · by_cases hz : j.val = 0
    · exact ⟨hz,by simpa only [hz,↓reduceIte] using hg⟩
    · exact False.elim (hedge _ (by simpa only [hz,↓reduceIte] using hg))
  · exact False.elim (hedge _ hg)
  · exact False.elim (hfinal e g hg rfl)

theorem lowerStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (j : Fin (lowerPoints 31 0 first').length)
    (hf : lowerTile μ' p' k' first' 31 0 j zp =
      some (.route μ p k (.lowerStart first))) :
    lowerTile μ' p' k' first' 31 0 j = lowerTile μ p k first 31 0 (lowerZero first) := by
  obtain ⟨hj,hg⟩ := serial_start_source (lowerPoints 31 0 first') (31,8,5)
    (.route μ' p' k' (.lowerStart first'))
    (fun n => .route μ' p' k' (.lowerEdge first' n))
    (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j zp
    (.route μ p k (.lowerStart first)) (by intro n; simp)
    (by intro d l h; cases h; simp) hf
  simp only [Label.route.injEq,RoutePort.lowerStart.injEq] at hg
  obtain ⟨hμ,hp,hk,hfirst⟩ := hg
  subst μ'; subst p'; subst k'; subst first'
  have hidx : j = lowerZero first := Fin.ext hj
  subst j
  rfl

/-- Only the lower source's zero index receives a lowerStart glue on zp. -/
theorem role_lowerStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (r : Role k')
    (hf : roleTile μ' p' k' r zp = some (.route μ p k (.lowerStart first))) :
    roleTile μ' p' k' r = lowerTile μ p k first 31 0 (lowerZero first) := by
  cases r with
  | lowerFirst h j => exact lowerStart_receiver_eq μ μ' p p' k k' first true j hf
  | lowerMiddle h j => exact lowerStart_receiver_eq μ μ' p p' k k' first false j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k') (prefixFinal μ' p' k') j
      (.route μ p k (.lowerStart first)) zp (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h => simp [roleTile,tailForkTile,zp,xp,zm] at hf
  | middleFork h => simp [roleTile,middleForkTile,zp,xp,zm] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,zp,xp,xm] at hf
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k (.lowerStart first)) zp
      (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd
    cases hfinal
    simp [nextLaunch]

theorem delayFamily_lowerStart_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (first : Bool) :
    delayFamily.fibre zp (some (.route μ p (keyOf s) (.lowerStart first))) =
      {lowerTile μ p (keyOf s) first 31 0 (lowerZero first)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute zp μ p (keyOf s) (.lowerStart first) t ht
  · intro μ' p' k' r hf
    exact role_lowerStart_receiver_eq μ μ' p p' (keyOf s) k' first r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    cases first
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerMiddle hs (lowerZero false)⟩
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerFirst hs (lowerZero true)⟩
  · have hin : lowerIncoming first (lowerZero first) = zp := by cases first <;> decide
    rw [← hin]
    simpa [lowerTile,lowerIncoming,lowerZero,Tile.Construction.Passes.Delay.West.label] using
      serialTile_incoming_face (lowerPoints 31 0 first) (31,8,5)
        (.route μ p (keyOf s) (.lowerStart first))
        (fun n => .route μ p (keyOf s) (.lowerEdge first n))
        (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance)))
            (lowerZero first)

end Tile.Construction.Passes.Delay.SegmentStarts



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

theorem prefixPiece_positions (μ : Mode) (p : Parity) (k : DKey) :
    (prefixPiece μ p k 31 0).map Prod.fst = serialPrefixPositions k := by
  simp [prefixPiece,serialPrefixPositions,pointPosition,List.map_map,Function.comp_def]

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

/-- The actual controller supplies both the coordinate offset bounds and
the exceptional first/final conditions needed by stage geometry. -/
theorem keyOf_deposit_conditions (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
    (first = true → depositOffset ph = 17) ∧
    (final = true → bit = true ∧ first = false) := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hh : n.val = ph ∧ held = bit ∧ f = first ∧ (!seen) = final := by
        simpa only [DKey.deposit.injEq] using heq
      rcases hh with ⟨hph,hbit,hfirst,hfinal⟩
      subst ph; subst bit; subst first; subst final
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      have hb := depositOffset_bounds n hv.1
      refine ⟨hb.1,hb.2,?_,?_⟩
      · intro hf
        have hn : n.val = 0 := by simpa [hf] using hv.2
        simp [depositOffset,hn]
      · intro hfinal
        cases f <;> cases held <;> cases seen <;> simp_all

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.TailForkReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailForkReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.StructuralWestExclusion

theorem role_tailFork_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (r : Role k') (hf : roleTile μ' p' k' r xp = some (.route μ p k .tailFork)) :
    roleTile μ' p' k' r = tailForkTile μ p k := by
  cases r with
  | tailFork h =>
    have he : μ' = μ ∧ p' = p ∧ k' = k := by simpa [roleTile,tailForkTile] using hf
    obtain ⟨rfl,rfl,rfl⟩ := he
    rfl
  | «prefix» j =>
    obtain hin | hout | hfinal := serialTile_face_cases
      (prefixPoints 31 0 k') (31,1,0) (.resetStart μ' p' (.live k'))
      (prefixEdge μ' p' k') (prefixFinal μ' p' k') j xp (.route μ p k .tailFork) hf
    · obtain ⟨he,hg⟩ := hin
      split_ifs at hg <;> cases k' <;> simp_all [prefixEdge]
    · obtain ⟨hn,he,hg⟩ := hout
      cases k' <;> simp [prefixEdge] at hg
    · cases k' with
      | idle ph => simp [prefixFinal,xm,xp] at hfinal
      | dormant => simp [prefixFinal] at hfinal
      | deposit ph bit first final => cases final <;> simp [prefixFinal,xm,xp,zp] at hfinal
  | lowerFirst h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ' p' k' (.lowerStart true)) (fun n => .route μ' p' k' (.lowerEdge true n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k .tailFork) xp (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd; cases hfinal; simp
  | lowerMiddle h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ' p' k' (.lowerStart false)) (fun n => .route μ' p' k' (.lowerEdge false n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k .tailFork) xp (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd; cases hfinal; simp
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k .tailFork) xp
      (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd; cases hfinal; simp [nextLaunch]
  | middleFork h => simp [roleTile,middleForkTile,xp] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,xp,xm] at hf

/-- Exactly the continuing reset fork receives its tail label on xp. -/
theorem delayFamily_tailFork_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre xp (some (.route μ p (keyOf s) .tailFork)) =
      {tailForkTile μ p (keyOf s)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute xp μ p (keyOf s) .tailFork t ht
  · intro μ' p' k' r hf
    exact role_tailFork_receiver_eq μ μ' p p' (keyOf s) k' r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily ⟨(μ,p,⟨s,hlive⟩),.tailFork hs⟩
  · simp [tailForkTile]

end Tile.Construction.Passes.Delay.TailForkReceivers



end

-- source: Tile.Construction.Passes.Delay.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (cleanAfter cleanCorners)

/-- An interpolated axis segment never repeats a point: its varying
coordinate is an injective affine function of the range index. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  simp only [axisSegment]
  split_ifs <;> apply List.Nodup.map _ List.nodup_range <;>
    intro i j h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem natAbs_nonpos (z : Int) (hz : z ≤ 0) :
    (z.natAbs : Int) = -z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]

/-- A signed unit-step index lies in its source-open integer interval. -/
theorem step_mem (a b : Int) (i : Nat) (hi : i < (b-a).natAbs) :
    InSegment a b (a + (if 0 < b-a then 1 else -1) * ((i+1 : Nat) : Int)) := by
  have hiZ : (i : Int) < ((b-a).natAbs : Int) := by omega
  by_cases hp : 0 < b-a
  · rw [Int.natAbs_of_nonneg (show 0 ≤ b-a by omega)] at hiZ
    simp only [if_pos hp, one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inl ⟨by omega, by omega⟩
  · rw [natAbs_nonpos (b-a) (by omega)] at hiZ
    simp only [if_neg hp, neg_one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inr ⟨by omega, by omega⟩

/-- Membership is bounded on the varying coordinate, with the other two
coordinates fixed. The source endpoint is excluded even on descending runs. -/
theorem axisSegment_mem (a b q : Pt) (hq : q ∈ axisSegment a b) :
    if a.1 ≠ b.1 then q.2 = a.2 ∧ InSegment a.1 b.1 q.1
    else if a.2.1 ≠ b.2.1 then
      q.1 = a.1 ∧ q.2.2 = a.2.2 ∧ InSegment a.2.1 b.2.1 q.2.1
    else q.1 = a.1 ∧ q.2.1 = a.2.1 ∧ InSegment a.2.2 b.2.2 q.2.2 := by
  by_cases hx : a.1 = b.1
  · by_cases hy : a.2.1 = b.2.1
    · simp only [axisSegment, ← hx, ← hy, sub_self, ne_eq, not_true_eq_false,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.2 b.2.2 i (List.mem_range.mp hi)
    · have hy' : b.2.1 - a.2.1 ≠ 0 := by omega
      simp only [axisSegment, ← hx, sub_self, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hq
      rw [if_pos hy'] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.1 b.2.1 i (List.mem_range.mp hi)
  · have hx' : b.1 - a.1 ≠ 0 := by omega
    simp only [axisSegment, bne_iff_ne] at hq
    rw [if_pos hx'] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    simpa [hx] using step_mem a.1 b.1 i (List.mem_range.mp hi)

/-- The common reset tail is simple for either permitted starting height.
The proof compares the three symbolic segment interiors. -/
theorem tail_nodup (x y z : Int) (hz : 0 ≤ z ∧ z ≤ 1) :
    (polyline [(x,y+2,z), (x,y+2,5), (x+1,y+2,5), (x+1,y+8,5)]).Nodup := by
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, List.disjoint_append_left, true_and]
  repeat' constructor
  all_goals first
  | (intro hm
     have hb := axisSegment_mem _ _ _ hm
     simp_all [InSegment] <;> omega)

  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hb := axisSegment_mem _ _ _ hq
     have hc := axisSegment_mem _ _ _ hr
     simp_all [InSegment] <;> omega)

/-- The final excursion is simple for every permitted deposit height.
The final-key invariant has already fixed its bit and first-pass flags. -/
theorem final_excursion_nodup (v : Int) (hv : 1 ≤ v ∧ v ≤ 17) :
    (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v true
        false true)).Nodup := by
  dsimp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners]
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, List.disjoint_append_left, true_and]
  repeat' constructor
  all_goals first
  | (intro hm
     have hb := axisSegment_mem _ _ _ hm
     clear hm
     norm_num at hb <;>
     (try split_ifs at hb) <;> simp only [InSegment, Prod.ext_iff]
                                 at hb <;> norm_num at * <;> omega)
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hb := axisSegment_mem _ _ _ hq
     have hc := axisSegment_mem _ _ _ hr
     clear hq hr
     norm_num at hb hc <;>
     (try split_ifs at hb hc) <;> simp only [InSegment, Prod.ext_iff] at hb hc <;>
       norm_num at * <;> omega)

/-- Away from the first-pass detour, a continuing excursion followed by
the common tail is simple. The bit enters only through a bounded integer
coordinate; no bit-specific path is expanded. -/
theorem continuing_plain_nodup (v : Int) (bit : Bool) (hv : 1 ≤ v ∧ v ≤ 17) :
    (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v bit
        false false) ++
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints 31 0 true).drop
          1).Nodup := by
  obtain ⟨h1, h2⟩ := hv
  have hcases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases bit <;> decide +kernel

/-- The first-pass detour is simple at its controller-mandated height 17.
Its held bit is still represented by one bounded integer coordinate. -/
theorem continuing_first_nodup (bit : Bool) :
    (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 17 bit
        true false) ++
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints 31 0 true).drop
          1).Nodup := by
  have hb : 0 ≤ (if bit then (0 : Int) else 1) ∧
      (if bit then (0 : Int) else 1) ≤ 1 := by split_ifs <;> norm_num
  dsimp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints]
  generalize he : (if bit then (0 : Int) else 1) = b at hb ⊢
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, List.disjoint_append_left, true_and]
  repeat' constructor
  all_goals first
  | (intro hm
     have hc := axisSegment_mem _ _ _ hm
     clear hm
     norm_num at hc <;>
     (try split_ifs at hc) <;> simp only [InSegment, Prod.ext_iff] at hc <;>
       omega)
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_mem _ _ _ hq
     have hd := axisSegment_mem _ _ _ hr
     clear hq hr
     norm_num at hc hd <;>
     (try split_ifs at hc hd) <;> simp only [InSegment, Prod.ext_iff] at hc hd <;>
       omega)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (prefixPoints tailPoints excursionPoints depositOffset)

/-- Every controller-produced prefix is simple. The proof follows the
source's idle, continuing and final constructors; phase offsets remain
symbolic and the held bit is never enumerated. -/
theorem prefixPoints_nodup (s : Tile.Construction.Passes.Delay.Control.DState) :
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0
        (Tile.Construction.Passes.Delay.Control.keyOf s)).Nodup := by
  cases hk : keyOf s with
  | dormant => simp [prefixPoints]
  | idle ph =>
    simpa [prefixPoints, tailPoints] using tail_nodup 31 0 0 (by omega)
  | deposit ph bit first final =>
    have hc := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions s ph bit first
        final hk
    by_cases hf : final = true
    · obtain ⟨hb,hfirst⟩ := hc.2.2.2 hf
      subst final; subst bit; subst first
      simpa only [prefixPoints, ↓reduceIte, excursionPoints, polyline_cleanCorners] using
        final_excursion_nodup (depositOffset ph) ⟨hc.1,hc.2.1⟩
    · have hf' : final = false := Bool.eq_false_iff.mpr hf
      subst final
      by_cases hfirst : first = true
      · have hv := hc.2.2.1 hfirst
        subst first
        simpa only [prefixPoints, Bool.false_eq_true, ↓reduceIte, excursionPoints,
          polyline_cleanCorners, hv] using continuing_first_nodup bit
      · have hfirst' : first = false := Bool.eq_false_iff.mpr hfirst
        subst first
        simpa only [prefixPoints, Bool.false_eq_true, ↓reduceIte, excursionPoints,
          polyline_cleanCorners] using continuing_plain_nodup (depositOffset ph) bit ⟨hc.1,hc.2.1⟩

end Tile.Construction.Passes.Delay.PrefixGeometry



end

-- source: Tile.Construction.Passes.Delay.StagePrefixBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

theorem polyline_head (a : RPt) (xs : List RPt) :
    a :: (polyline (a :: xs)).drop 1 = polyline (a :: xs) := by
  cases xs <;> rfl

/-- Removing adjacent duplicate corners preserves the source polyline. -/
theorem polyline_cleanAfter (a : RPt) (xs : List RPt) :
    polyline (a :: cleanAfter a xs) = polyline (a :: xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih =>
    by_cases hab : b = a
    · subst b
      rw [cleanAfter,if_pos rfl,ih]
      simp only [polyline,axisSegment,sub_self,ne_eq,not_true_eq_false,
        Bool.false_eq_true,if_false,Int.natAbs_zero,List.range_zero,List.map_nil,
        List.nil_append]
      exact (polyline_head a rest).symm
    · rw [cleanAfter,if_neg hab]
      simp only [polyline]
      rw [ih]

theorem polyline_clean (xs : List RPt) :
    polyline (cleanCorners xs) = polyline xs := by
  cases xs with
  | nil => rfl
  | cons a rest => exact polyline_cleanAfter a rest

theorem constant_yz (a b q : RPt) (hy : a.2.1 = b.2.1) (hz : a.2.2 = b.2.2)
    (hq : q ∈ axisSegment a b) : q.2.1 = a.2.1 ∧ q.2.2 = a.2.2 := by
  by_cases hx : b.1-a.1 = 0
  · simp [axisSegment,hx,←hy,←hz] at hq
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),a.2.1,a.2.2)) := by
      simpa [axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl,rfl⟩

theorem edge_region (a b : RPt) (h : GoodEdge a b) :
    ∀ q ∈ axisSegment a b, ExcursionRegion q := by
  intro q hq
  have hx := axisSegment_x_between a b q hq
  rcases h with ⟨ha,hb,hi | he⟩
  · simp only [ExcursionRegion] at ha hb ⊢
    constructor
    · omega
    · intro hq; omega
  · have hyz := constant_yz a b q he.1 he.2 hq
    simp only [ExcursionRegion] at ha hb ⊢
    constructor
    · omega
    · intro hq
      by_cases hA : a.1 ≤ 32
      · have := ha.2 hA; omega
      · have hB : b.1 ≤ 32 := by omega
        have := hb.2 hB; omega

theorem polyline_region (xs : List RPt) (h : GoodPath xs) :
    ∀ q ∈ polyline xs, ExcursionRegion q := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro q hq
    cases xs with
    | nil =>
      have he : q = a := by simpa [polyline] using hq
      subst q
      exact h
    | cons b rest =>
      simp only [polyline,List.mem_cons,List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h.1.1
      · exact edge_region a b h.1 q hs
      · exact ih h.2 q (List.mem_of_mem_drop ht)

/-- The source corners prove this invariant for every offset, including
first/final spellings. No output-phase enumeration is required. -/
theorem excursion_region (ph : Nat) (bit first final : Bool) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final, ExcursionRegion q := by
  unfold excursionPoints
  rw [polyline_clean]
  apply polyline_region
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners,GoodPath,GoodEdge,ExcursionRegion] <;> omega

theorem excursion_boundary (ph : Nat) (bit first final : Bool) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final, BoundaryRegion (pointPosition q) := by
  intro q hq
  have h := excursion_region ph bit first final q hq
  simp only [ExcursionRegion] at h
  change 31 ≤ q.1 ∧ (q.1 ≤ 32 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 8 ∧
    0 ≤ q.2.2 ∧ q.2.2 ≤ 5 ∧ (q.2.1 = 2 ∨ q.2.2 = 5))
  constructor
  · exact h.1
  · intro hx
    have hh := h.2 hx
    omega

theorem tail_boundary (fromZ1 : Bool) :
    ∀ q ∈ tailPoints 31 0 fromZ1, BoundaryRegion (pointPosition q) := by
  cases fromZ1 <;> decide

/-- The boundary invariant is independent of controller validity: only the
source path constructor is used. -/
theorem serial_boundary (k : DKey) :
    ∀ q ∈ serialPrefixPositions k, BoundaryRegion q := by
  have hp : ∀ r ∈ prefixPoints 31 0 k, BoundaryRegion (pointPosition r) := by
    cases k with
    | dormant => simp [prefixPoints]
    | idle ph => exact tail_boundary false
    | deposit ph bit first final =>
      cases final
      · intro r hr
        simp only [prefixPoints,Bool.false_eq_true,if_false,List.mem_append] at hr
        rcases hr with he | ht
        · exact excursion_boundary ph bit first false r he
        · exact tail_boundary true r (List.mem_of_mem_drop ht)
      · exact excursion_boundary ph bit first true
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  exact hp _ (List.getElem_mem i.isLt)

end Tile.Construction.Passes.Delay.StagePrefixBoundary



end

-- source: Tile.Construction.Passes.Delay.PrefixAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry

/-- Successive values of an indexed unit walk form a chain, including its
zeroth point. This is independent of how long the interpolation runs. -/
theorem indexed_chain (f : Nat → Pt) (n : Nat)
    (hstep : ∀ i, i < n → Adjacent (f i) (f (i+1))) :
    List.IsChain Adjacent (f 0 :: (List.range n).map (fun i => f (i+1))) := by
  have h : List.IsChain Adjacent ((List.range (n+1)).map f) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact hstep i (by omega)
  simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Nat.succ_eq_add_one] using h

theorem x_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1+e*((i+1 : Nat):Int),a.2.1,a.2.2))) := by
  have h := indexed_chain (fun i => (a.1+e*(i:Int),a.2.1,a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem y_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1+e*((i+1 : Nat):Int),a.2.2))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1+e*(i:Int),a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem z_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1,a.2.2+e*((i+1 : Nat):Int)))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1,a.2.2+e*(i:Int))) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

/-- Every source axis interpolation is a unit walk from its source. -/
theorem axisSegment_chain (a b : Pt) : List.IsChain Adjacent (a :: axisSegment a b) := by
  simp only [axisSegment]
  split
  · exact x_chain a _ (by split_ifs <;> simp) _
  · split
    · exact y_chain a _ (by split_ifs <;> simp) _
    · exact z_chain a _ (by split_ifs <;> simp) _

/-- A finite indexed line ends at its final index. -/
theorem indexed_last (f : Nat → Pt) (n : Nat) :
    (f 0 :: (List.range n).map (fun i => f (i+1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i+1)) =
      (List.range (n+1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

/-- Signed interpolation traverses the entire endpoint difference. -/
theorem step_endpoint (a b : Int) :
    a + (if 0 < b-a then 1 else -1) * ((b-a).natAbs : Int) = b := by
  by_cases hp : 0 < b-a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg,
      Int.natAbs_of_nonneg (by omega)]
    omega

/-- Unlike arbitrary corner pairs, aligned corners interpolate to their
stated destination; this is the seam condition for polyline composition. -/
theorem axisSegment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1+(if 0 < b.1-a.1 then 1 else -1)*(i:Int),a.2.1,a.2.2))
      (b.1-a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1,a.2.1+(if 0 < b.2.1-a.2.1 then 1 else -1)*(i:Int),a.2.2))
        (b.2.1-a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1,a.2.1,a.2.2+(if 0 < b.2.2-a.2.2 then 1 else -1)*(i:Int)))
        (b.2.2-a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

theorem polyline_cons_head (a : Pt) (xs : List Pt) :
    polyline (a :: xs) = a :: (polyline (a :: xs)).tail := by
  cases xs <;> simp [polyline, List.cons_append]

/-- Alignment at source corners makes the concatenation of their axis
interpolations a unit walk. Shared segment endpoints are included only once. -/
theorem polyline_chain (xs : List Pt) (h : List.IsChain Aligned xs) :
    List.IsChain Adjacent (polyline xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact .singleton a
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp (axisSegment_last a b hab)
      change List.IsChain Adjacent ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1)
      rw [hp, List.append_assoc, List.singleton_append, List.drop_one]
      apply List.isChain_split.mpr
      constructor
      · rw [← hp]
        exact axisSegment_chain a b
      · rw [← polyline_cons_head]
        exact ih hr

theorem head_tail_last (b : Pt) (xs : List Pt) (h : xs.head? = some b) :
    ((xs.drop 1).getLast?).or (some b) = xs.getLast? := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst a
    cases rest <;> rfl

/-- Aligned interpolation preserves the last source corner. -/
theorem polyline_last (xs : List Pt) (h : List.IsChain Aligned xs) :
    (polyline xs).getLast? = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      change ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1).getLast? = _
      rw [List.getLast?_append, axisSegment_last a b hab,
        head_tail_last b (polyline (b :: rest)) (by cases rest <;> rfl)]
      simpa only [List.getLast?_cons_cons] using ih hr

/-- A nonfinal excursion's symbolic corners are aligned, including the
optional first-pass detour. No held-bit cases are needed. -/
theorem continuing_aligned (v : Int) (bit first : Bool) :
    List.IsChain Aligned (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31
        0 v bit first false) := by
  by_cases hf : first = true
  · simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners, hf,
      List.isChain_cons_cons, Aligned]
  · simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners, hf,
      List.isChain_cons_cons, Aligned]

/-- The nonfinal excursion joins the common reset tail at its height-one
endpoint; dropping the shared endpoint preserves unit adjacency. -/
theorem continuing_chain (v : Int) (bit first : Bool) :
    List.IsChain Adjacent
      (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v bit
          first false) ++
       (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints 31 0 true).drop 1) := by
  have he := polyline_chain _ (continuing_aligned v bit first)
  have ht : List.IsChain Adjacent (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints
      31 0 true) := by
    apply polyline_chain
    simp [List.isChain_cons_cons, Aligned]
  apply he.append (ht.drop 1)
  have hl := polyline_last _ (continuing_aligned v bit first)
  have hc : (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v bit
      first false).getLast? =
      some (31,2,1) := by
    by_cases hf : first = true <;>
      simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners, hf]
  rw [hc] at hl
  rw [hl]
  intro x hx y hy
  have hx' : (31,2,1) = x := by simpa using hx
  have hy' : (31,2,2) = y := by
    simpa [Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints, polyline, axisSegment,
        List.range_succ_eq_map] using hy
  subst x; subst y
  norm_num [Adjacent]

/-- The source final excursion has aligned corners at every symbolic
deposit height. No phase or height is specialized. -/
theorem final_excursion_chain (v : Int) :
    List.IsChain Adjacent
      (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v true
          false true)) := by
  apply polyline_chain
  simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      List.isChain_cons_cons, Aligned]

/-- A unit coordinate edge has the expected physical neighbor and the
opposite receiving face. This connects symbolic walks to route checking. -/
theorem adjacent_geometry (a b : Pt) (h : Adjacent a b) :
    Tile.ATAM.nbr (Tile.Construction.Passes.Delay.StageGeometry.pointPosition a) (toward a b) =
      Tile.Construction.Passes.Delay.StageGeometry.pointPosition b ∧
    toward b a = (toward a b).opposite := by
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp only [Adjacent, Prod.mk.injEq] at h
  rcases h with ⟨⟨hy,hz⟩,hx | hx⟩ | ⟨hx,hz,hy | hy⟩ | ⟨hx,hy,hz | hz⟩
  all_goals subst_vars
  all_goals simp only [toward]
  all_goals split_ifs <;> try omega
  all_goals constructor
  all_goals first
  | (ext i
     fin_cases i <;>
       simp (disch := omega) [toward, Tile.Construction.Passes.Delay.StageGeometry.pointPosition,
         Tile.Checker.TreeStock.pos, Tile.ATAM.nbr,
         Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
         Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.xm,
         Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.ym,
         Tile.Checker.TreeStock.zp, Tile.Checker.TreeStock.zm,
         Tile.Geometry.AxisSign.coefficient] <;> omega)
  | (simp (disch := omega) [toward, Tile.Geometry.Direction.opposite,
       Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.xm,
       Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.ym,
       Tile.Checker.TreeStock.zp, Tile.Checker.TreeStock.zm,
       Tile.Geometry.AxisSign.opposite])

/-- Every reachable key selects a unit-adjacent prefix. The final-key
invariant removes the only potentially diagonal source corner pair. -/
theorem prefixPoints_chain (s : Tile.Construction.Passes.Delay.Control.DState) :
    List.IsChain Adjacent
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0
          (Tile.Construction.Passes.Delay.Control.keyOf s)) := by
  cases hk : Tile.Construction.Passes.Delay.Control.keyOf s with
  | dormant => exact .nil
  | idle ph =>
    apply polyline_chain
    simp [List.isChain_cons_cons, Aligned]
  | deposit ph bit first final =>
    have hc := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions s ph bit first
        final hk
    by_cases hf : final = true
    · obtain ⟨hb,hfirst⟩ := hc.2.2.2 hf
      subst final; subst bit; subst first
      simpa only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints, ↓reduceIte,
        Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
            polyline_cleanCorners] using
          final_excursion_chain
              (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph)
    · have hf' : final = false := Bool.eq_false_iff.mpr hf
      subst final
      simpa only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints,
          Bool.false_eq_true, ↓reduceIte,
        Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
            polyline_cleanCorners] using
          continuing_chain (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph)
              bit first

end Tile.Construction.Passes.Delay.PrefixAdjacency



end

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

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

/-- An internal source label retains mode, parity, complete key and index. -/
theorem prefixEdge_injective (μ μ' : Mode) (p p' : Parity) (k k' : DKey) (i j : Nat)
    (h : prefixEdge μ' p' k' j = prefixEdge μ p k i) :
    μ' = μ ∧ p' = p ∧ k' = k ∧ j = i := by
  cases k <;> cases k' <;> simp_all [prefixEdge]

/-- The source serial classifier gives the preceding input or current
output index. Reset and final output labels cannot be internal edges. -/
theorem prefixEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Nat) (j : Fin (prefixPoints 31 0 k').length) (e : Direction 3)
    (hf : prefixTile μ' p' k' 31 0 j e = some (prefixEdge μ p k i)) :
    μ' = μ ∧ p' = p ∧ k' = k ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = prefixIncoming k' j) ∨
       (j.val+1 < (prefixPoints 31 0 k').length ∧ j.val = i ∧ e = prefixOutgoing k' j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (prefixPoints 31 0 k') (31,1,0) (.resetStart μ' p' (.live k'))
    (prefixEdge μ' p' k') (prefixFinal μ' p' k') j e (prefixEdge μ p k i) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · cases k <;> simp [hz,prefixEdge] at hg
    · simp only [hz,↓reduceIte] at hg
      obtain ⟨hμ,hp,hk,hi⟩ := prefixEdge_injective μ μ' p p' k k' i _ hg
      exact ⟨hμ,hp,hk,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    obtain ⟨hμ,hp,hk,hi⟩ := prefixEdge_injective μ μ' p p' k k' i _ hg
    exact ⟨hμ,hp,hk,Or.inr ⟨hn,hi,by simpa [prefixOutgoing,hn] using he⟩⟩
  · cases k' with
    | idle ph => cases k <;> simp [prefixFinal,prefixEdge] at hfinal
    | deposit ph bit first final =>
      cases final <;> cases k <;> simp [prefixFinal,prefixEdge] at hfinal
    | dormant => simp [prefixFinal] at hfinal

/-- At the opposite face the emitting tile cannot be the receiver. -/
theorem prefixEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (prefixPoints 31 0 k).length)
    (hi : i.val+1 < (prefixPoints 31 0 k).length)
    (j : Fin (prefixPoints 31 0 k').length)
    (hf : prefixTile μ' p' k' 31 0 j (prefixOutgoing k i).opposite =
      some (prefixEdge μ p k i.val)) :
    prefixTile μ' p' k' 31 0 j = prefixTile μ p k 31 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hin | hout⟩ := prefixEdge_face_source μ μ' p p' k k' i.val j _ hf
  · subst μ'; subst p'; subst k'
    have hj : j = ⟨i.val+1,hi⟩ := by apply Fin.ext; change j.val = i.val+1; omega
    subst j; rfl
  · subst μ'; subst p'; subst k'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

/-- No other source role carries either serial-prefix edge tag. -/
theorem role_prefixEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (prefixPoints 31 0 k).length)
    (hi : i.val+1 < (prefixPoints 31 0 k).length) (r : Role k')
    (hf : roleTile μ' p' k' r (prefixOutgoing k i).opposite = some (prefixEdge μ p k i.val)) :
    roleTile μ' p' k' r = prefixTile μ p k 31 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | «prefix» j => exact prefixEdge_receiver_eq μ μ' p p' k k' i hi j hf
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (prefixEdge μ p k i.val)
      (prefixOutgoing k i).opposite (by cases k <;> simp [prefixEdge])
      (by intro n; cases k <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd; cases hfinal
    cases k <;> simp [prefixEdge,nextLaunch]
  | lowerFirst h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ' p' k' (.lowerStart true)) (fun n => .route μ' p' k' (.lowerEdge true n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (prefixEdge μ p k i.val) (prefixOutgoing k i).opposite
      (by cases k <;> simp [prefixEdge]) (by intro n; cases k <;> simp [prefixEdge]) ?_ hf
    intro d l hf hd; cases hf; cases k <;> simp [prefixEdge]
  | lowerMiddle h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ' p' k' (.lowerStart false)) (fun n => .route μ' p' k' (.lowerEdge false n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (prefixEdge μ p k i.val) (prefixOutgoing k i).opposite
      (by cases k <;> simp [prefixEdge]) (by intro n; cases k <;> simp [prefixEdge]) ?_ hf
    intro d l hf hd; cases hf; cases k <;> simp [prefixEdge]
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> cases k <;> simp_all [prefixEdge]
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> cases k <;> simp_all [prefixEdge]
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> cases k <;> simp_all [prefixEdge]

/-- The complete DELAY fibre of an internal prefix edge. The supplied
face match is purely source geometry, independent of the inventory. -/
theorem delayFamily_prefixEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (i : Fin (prefixPoints 31 0 (keyOf s)).length)
    (hi : i.val+1 < (prefixPoints 31 0 (keyOf s)).length)
    (hmatch : prefixIncoming (keyOf s) ⟨i.val+1,hi⟩ = (prefixOutgoing (keyOf s) i).opposite) :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre (prefixOutgoing (keyOf s) i).opposite
      (some (prefixEdge μ p (keyOf s) i.val)) =
      {prefixTile μ p (keyOf s) 31 0 ⟨i.val+1,hi⟩} := by
  apply Tile.Construction.Passes.Delay.SegmentReceivers.delayFamily_fibre_singleton
  · have hn (k : DKey) (n : Nat) (e : Direction 3) (t : PhysicalTile 3 Label)
        (ht : t ∈ Tile.Construction.Passes.Delay.Station.stationFamily.stock) : t e ≠
            some (prefixEdge μ p k n) := by
      cases k <;> simp only [prefixEdge] <;>
        exact Tile.Construction.Passes.Delay.StructuralWestExclusion.stationFamily_noRoute _ _ _ _ _
            t ht
    exact hn (keyOf s) i.val (prefixOutgoing (keyOf s) i).opposite
  · intro μ' p' k' r hf
    exact role_prefixEdge_receiver_eq μ μ' p p' (keyOf s) k' i hi r hf
  · exact Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily
      ⟨(μ,p,⟨s,hlive⟩),.prefix ⟨i.val+1,hi⟩⟩
  · rw [← hmatch]
    simpa [prefixTile,prefixIncoming] using serialTile_incoming_face
      (prefixPoints 31 0 (keyOf s)) (31,1,0) (.resetStart μ p (.live (keyOf s)))
      (prefixEdge μ p (keyOf s)) (prefixFinal μ p (keyOf s)) ⟨i.val+1,hi⟩

end Tile.Construction.Passes.Delay.PrefixReceivers



end

-- source: Tile.Construction.Passes.Delay.PrefixIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.IndexedRoute

theorem sourceMove_at (μ : Mode) (p : Parity) (s : DState) (i : Fin (count s)) :
    sourceMove μ p s i.val =
      (pointPosition (point (prefixPoints 31 0 (keyOf s)) i),
       prefixTile μ p (keyOf s) 31 0 i) := by
  simp [sourceMove,prefixPiece,List.finRange,List.getElem?_ofFn,i.isLt,pointPosition]

theorem source_eq_range (μ : Mode) (p : Parity) (s : DState) :
    prefixPiece μ p (keyOf s) 31 0 = (List.range (count s)).map (sourceMove μ p s) := by
  apply List.ext_getElem
  · simp [prefixPiece,count]
  · intro n hn hm
    simp only [List.getElem_map,List.getElem_range]
    simp [sourceMove,List.getElem?_eq_getElem,hn]

theorem pointPosition_injective : Function.Injective pointPosition := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp [pointPosition,pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

theorem source_injective (μ : Mode) (p : Parity) (s : DState)
    (i j : Nat) (hi : i < count s) (hj : j < count s)
    (he : (sourceMove μ p s i).1 = (sourceMove μ p s j).1) : i = j := by
  rw [sourceMove_at μ p s ⟨i,hi⟩,sourceMove_at μ p s ⟨j,hj⟩] at he
  exact (prefixPoints_nodup s).getElem_inj_iff.mp (pointPosition_injective he)

/-- Every future source cell is absent from the producer cut and earlier cells. -/
theorem future_vacant (μ : Mode) (p : Parity) (s : DState)
    (n m : Nat) (hnm : n ≤ m) (hm : m < count s) :
    (sourceMove μ p s m).1 ∉ prefixOccupied μ p s n := by
  intro h
  rcases Finset.mem_union.mp h with hb | hp
  · have he := Finset.mem_singleton.mp hb
    have hmem : (sourceMove μ p s m).1 ∈ serialPrefixPositions (keyOf s) := by
      rw [sourceMove_at μ p s ⟨m,hm⟩]
      exact List.mem_map_of_mem (List.mem_finRange ⟨m,hm⟩)
    have hh := Tile.Construction.Passes.Delay.StagePrefixBoundary.serial_boundary (keyOf s) _ hmem
    rw [he] at hh
    norm_num [Tile.Construction.Passes.Delay.StagePrefixBoundary.BoundaryRegion,pos] at hh
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hp
    have hjn := Finset.mem_range.mp hj
    have := source_injective μ p s j m (by omega) hm he
    omega

/-- Consecutive source points have the physical forward edge and opposite input. -/
theorem internal_geometry (s : DState) (i : Fin (count s)) (hi : i.val+1 < count s) :
    nbr (pointPosition (point (prefixPoints 31 0 (keyOf s)) i))
      (prefixOutgoing (keyOf s) i) =
        pointPosition (point (prefixPoints 31 0 (keyOf s)) ⟨i.val+1,hi⟩) ∧
    prefixIncoming (keyOf s) ⟨i.val+1,hi⟩ = (prefixOutgoing (keyOf s) i).opposite := by
  have h := List.isChain_iff_getElem.mp (prefixPoints_chain s) i.val hi
  have hg := adjacent_geometry _ _ h
  simpa [prefixOutgoing,hi,prefixIncoming,prior,point] using hg

/-- The input neighbor is the initial producer or a strictly earlier source cell. -/
theorem predecessor_occupied (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (i : Fin (count s)) :
    nbr (pointPosition (point (prefixPoints 31 0 (keyOf s)) i))
      (prefixIncoming (keyOf s) i) ∈ prefixOccupied μ p s i.val := by
  by_cases hz : i.val = 0
  · have hh := Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_head 31 0 (keyOf s)
      hlive
    have hpoint : point (prefixPoints 31 0 (keyOf s)) i = (31,2,0) := by
      have hzero : 0 < (prefixPoints 31 0 (keyOf s)).length := by
          change 0 < count s; have := i.isLt; omega
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hzero] at hh
      simpa [point,hz] using hh
    have hp : nbr (pointPosition (point (prefixPoints 31 0 (keyOf s)) i))
        (prefixIncoming (keyOf s) i) = pos 31 1 0 := by
      simp only [prefixIncoming,prior,hz,if_pos rfl,hpoint]
      funext j
      fin_cases j <;> simp [pointPosition,toward,nbr,Position.translate_apply,Direction.step,pos,ym,
          Tile.Geometry.AxisSign.coefficient]
    rw [hp]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · have hj : i.val-1+1 = i.val := by omega
    have hg := internal_geometry s ⟨i.val-1,by omega⟩ (by change i.val-1+1 < count s; have :=
                                                            i.isLt; omega)
    have he : (⟨i.val-1+1,by omega⟩ : Fin (count s)) = i := Fin.ext hj
    rw [he] at hg
    rw [hg.2,←hg.1,nbr_nbr_opposite]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨i.val-1,Finset.mem_range.mpr (by omega),?_⟩
    rw [sourceMove_at μ p s ⟨i.val-1,by omega⟩]

/-- A source input cannot mask its next output: that would revisit an occupied cell. -/
theorem internal_ports_distinct (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (i : Fin (count s)) (hi : i.val+1 < count s) :
    prefixOutgoing (keyOf s) i ≠ prefixIncoming (keyOf s) i := by
  intro he
  have ho := predecessor_occupied μ p s hlive i
  rw [←he,(internal_geometry s i hi).1] at ho
  apply future_vacant μ p s i.val (i.val+1) (by omega) hi
  rw [sourceMove_at μ p s ⟨i.val+1,hi⟩]
  exact ho

end Tile.Construction.Passes.Delay.PrefixIndexed



end

-- source: Tile.Construction.Passes.Delay.ContinuingGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ContinuingGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.PrefixGeometry Tile.Construction.Passes.Delay.PrefixAdjacency

/-- The continuing excursion's low-x column is only its y=2 launch and return. -/
theorem excursion_avoids (v : Int) (bit first : Bool) (z : Int) :
    (31,8,z) ∉ polyline (excursionCorners 31 0 v bit first false) := by
  have hb : 0 ≤ (if bit then (0:Int) else 1) ∧ (if bit then (0:Int) else 1) ≤ 1 := by
    split_ifs <;> norm_num
  cases first <;> dsimp [excursionCorners] <;>
    generalize he : (if bit then (0:Int) else 1) = b at hb ⊢
  all_goals
    simp only [polyline,List.cons_append,List.drop_succ_cons,List.drop_zero,List.append_nil]
    simp only [List.mem_cons,List.mem_append,not_or]
    repeat' constructor
    all_goals intro hm
    all_goals first
    | (solve | norm_num at hm)
    | (have hc := axisSegment_mem _ _ _ hm
       clear hm
       norm_num at hc <;> (try split_ifs at hc) <;>
         simp only [InSegment,Prod.ext_iff] at hc <;> norm_num at * <;> omega)

/-- Neither fork, lower start, nor cap belongs to the source serial prefix. -/
theorem prefix_avoids (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) =
    true)
    (z : Int) : (31,8,z) ∉ prefixPoints 31 0 (keyOf s) := by
  cases hk : keyOf s with
  | dormant => simp [prefixPoints]
  | idle ph =>
    simp only [prefixPoints]
    simp [tailPoints,polyline,axisSegment,List.range_succ_eq_map]
  | deposit ph bit first final =>
    have hf : final = false := by
        cases final <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
    subst final
    simp only [prefixPoints,Bool.false_eq_true,↓reduceIte,List.mem_append,not_or]
    constructor
    · simpa [excursionPoints,polyline_cleanCorners] using excursion_avoids (depositOffset ph) bit
        first z
    · simp [tailPoints,polyline,axisSegment,List.range_succ_eq_map]

/-- Every continuing prefix ends at the east neighbor of the reset fork. -/
theorem prefix_last (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) =
    true) :
    (prefixPoints 31 0 (keyOf s)).getLast? = some (32,8,5) := by
  have ht : ((tailPoints 31 0 true).drop 1).getLast? = some (32,8,5) := by decide
  cases hk : keyOf s with
  | dormant => simp [hk,Tile.Construction.Passes.Delay.West.continuing,DKey.live] at hs
  | idle ph => simp [prefixPoints,tailPoints,polyline,axisSegment,List.range_succ_eq_map]
  | deposit ph bit first final =>
    have hf : final = false := by
        cases final <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
    subst final
    simp only [prefixPoints,Bool.false_eq_true,↓reduceIte,List.getLast?_append]
    rw [ht]
    rfl

end Tile.Construction.Passes.Delay.ContinuingGeometry



end

-- source: Tile.Construction.Passes.Delay.PrefixConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.PrefixIndexed

open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.SerialClassifier

theorem prefix_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (hlive : (keyOf s).live = true)
    (i : Fin (count s)) (hi : i.val+1 < count s) :
    LocalStepOK S (canonicalIndex S.tileSet) (prefixOccupied μ p s i.val)
      ⟨sourceMove μ p s i.val,prefixOutgoing (keyOf s) i,sourceMove μ p s (i.val+1)⟩ := by
  refine ⟨?_,future_vacant μ p s i.val (i.val+1) (by omega) hi,?_,?_⟩
  · rw [sourceMove_at μ p s i,sourceMove_at μ p s ⟨i.val+1,hi⟩]
    exact (internal_geometry s i hi).1
  · rw [sourceMove_at μ p s i,sourceMove_at μ p s ⟨i.val+1,hi⟩]
    have hf : prefixTile μ p (keyOf s) 31 0 i (prefixOutgoing (keyOf s) i) =
        some (prefixEdge μ p (keyOf s) i.val) := by
      simp only [prefixTile,prefixOutgoing,hi,↓reduceDIte]
      apply serialTile_internal_out
      simpa [prefixOutgoing,hi,prefixIncoming] using (internal_ports_distinct μ p s hlive i hi).symm
    simp only [indexedIncoming,hf,hpositive,↓reduceIte]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (_,_) t]
    rw [hstock,← Tile.Construction.Family.Family.mem_fibre,
        delayFamily_prefixEdge_fibre μ p s hlive i hi
      (internal_geometry s i hi).2]
  · intro d hd
    rw [sourceMove_at μ p s i]
    by_cases hin : d = prefixIncoming (keyOf s) i
    · left; subst d; exact predecessor_occupied μ p s hlive i
    · right
      have hf : prefixTile μ p (keyOf s) 31 0 i d = none := by
        have hout : d ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
            (point (prefixPoints 31 0 (keyOf s)) i)
            (point (prefixPoints 31 0 (keyOf s)) ⟨i.val+1,hi⟩) := by
          simpa [prefixOutgoing,hi] using hd
        simp [prefixTile,serialTile,hi,show d ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point (prefixPoints 31 0 (keyOf s)) i)
          (prior (prefixPoints 31 0 (keyOf s)) (31,1,0) i) from hin,hout]
      simp [indexedIncoming,hf]

end Tile.Construction.Passes.Delay.PrefixConsumer



end

-- source: Tile.Construction.Passes.Delay.ContinuingIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ContinuingIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.PrefixIndexed (count pointPosition_injective)

open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.ContinuingGeometry

theorem lowerMove_position (μ : Mode) (p : Parity) (s : DState) :
    (lowerMove μ p s).1 = pos 31 8 4 := by rfl

theorem source_length (μ : Mode) (p : Parity) (s : DState) :
    (sourceMoves μ p s).length = count s+2 := by simp [sourceMoves,prefixPiece,count]

theorem source_prefix (μ : Mode) (p : Parity) (s : DState) (n : Nat) (hn : n < count s) :
    sourceMove μ p s n = Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove μ p s n := by
  have hl : n < (prefixPiece μ p (keyOf s) 31 0).length := by simpa [prefixPiece,count] using hn
  simp [sourceMove,sourceMoves,Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove,
      List.getElem?_append,hl]

theorem source_fork (μ : Mode) (p : Parity) (s : DState) :
    sourceMove μ p s (count s) = forkMove μ p s := by
  simp [sourceMove,sourceMoves,prefixPiece,count,List.getElem?_append]

theorem source_lower (μ : Mode) (p : Parity) (s : DState) :
    sourceMove μ p s (count s+1) = lowerMove μ p s := by
  simp [sourceMove,sourceMoves,prefixPiece,count,List.getElem?_append]

theorem source_eq_range (μ : Mode) (p : Parity) (s : DState) :
    sourceMoves μ p s = (List.range (count s+2)).map (sourceMove μ p s) := by
  apply List.ext_getElem
  · simp [source_length]
  · intro n hn hm
    simp only [List.getElem_map,List.getElem_range]
    simp [sourceMove,hn]

/-- Column exclusion transfers through the exact source placement map. -/
theorem prefix_position_avoids (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (z : Int) :
    pos 31 8 z ∉ (prefixPiece μ p (keyOf s) 31 0).map Prod.fst := by
  rw [prefixPiece_positions]
  intro h
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  apply prefix_avoids s hs z
  have hp : point (prefixPoints 31 0 (keyOf s)) i = (31,8,z) :=
    pointPosition_injective he
  rw [←hp]
  exact List.getElem_mem _

theorem source_nodup (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    ((sourceMoves μ p s).map Prod.fst).Nodup := by
  simp only [sourceMoves,List.map_append,List.map_cons,List.map_nil,forkMove,lowerMove_position]
  rw [List.nodup_append]
  refine ⟨Tile.Construction.Passes.Delay.PrefixIndexed.source_nodup μ p s,?_,?_⟩
  · simp [pos]
  · intro a ha b hb he
    simp only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] at hb
    rcases hb with rfl | rfl
    · exact prefix_position_avoids μ p s hs 5 (he ▸ ha)
    · exact prefix_position_avoids μ p s hs 4 (he ▸ ha)

/-- The old prefix cut embeds in the continuing cut before the same source index. -/
theorem prefix_occupied_subset (μ : Mode) (p : Parity) (s : DState)
    (n : Nat) (hn : n ≤ count s) :
    Tile.Construction.Passes.Delay.PrefixIndexed.prefixOccupied μ p s n ⊆ occupied μ p s n := by
  intro q h
  rcases Finset.mem_union.mp h with hb | hp
  · apply Finset.mem_union_left; simpa using Or.inl (Finset.mem_singleton.mp hb)
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hp
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨j,hj,?_⟩
    rw [source_prefix μ p s j (by have := Finset.mem_range.mp hj; omega)]
    exact he

/-- Every valid future index is absent from the two blockers and all earlier indices. -/
theorem future_vacant (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (n m : Nat) (hnm : n ≤ m) (hm : m < count s+2) :
    (sourceMove μ p s m).1 ∉ occupied μ p s n := by
  intro h
  rcases Finset.mem_union.mp h with hb | hp
  · by_cases hpre : m < count s
    · rw [source_prefix μ p s m hpre] at hb
      rcases Finset.mem_insert.mp hb with he | he
      · apply Tile.Construction.Passes.Delay.PrefixIndexed.future_vacant μ p s 0 m (by omega) hpre
        exact Finset.mem_union_left _ (Finset.mem_singleton.mpr he)
      · have he := Finset.mem_singleton.mp he
        apply prefix_position_avoids μ p s hs 6
        rw [←he,Tile.Construction.Passes.Delay.PrefixIndexed.source_eq_range]
        exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨m,List.mem_range.mpr hpre,rfl⟩,rfl⟩
    · have he : m = count s ∨ m = count s+1 := by omega
      rcases he with rfl | rfl
      · simpa [source_fork,forkMove,pos] using hb
      · simpa [source_lower,lowerMove_position,pos] using hb
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hp
    have hjn := Finset.mem_range.mp hj
    have hj' : j < (sourceMoves μ p s).length := by rw [source_length]; omega
    have hm' : m < (sourceMoves μ p s).length := by rw [source_length]; exact hm
    simp only [sourceMove,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hm',
        Option.getD_some] at he
    have hnd := source_nodup μ p s hs
    have hij : j = m := (hnd.getElem_inj_iff
      (hi := by simpa using hj') (hj := by simpa using hm')).mp (by
        simpa only [List.getElem_map] using he)
    omega

/-- The last serial index is physically east of the fork. -/
theorem last_position (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (i : Fin (count s)) (hi : i.val+1 = count s) :
    (sourceMove μ p s i.val).1 = pos 32 8 5 := by
  rw [source_prefix μ p s i.val i.isLt,Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at μ
      p s i]
  have hp := prefix_last s hs
  rw [List.getLast?_eq_getElem?] at hp
  have he : (prefixPoints 31 0 (keyOf s)).length-1 = i.val := by change count s-1 = i.val; omega
  rw [he,List.getElem?_eq_getElem i.isLt] at hp
  have hpoint : point (prefixPoints 31 0 (keyOf s)) i = (32,8,5) := by simpa [point] using hp
  rw [hpoint]
  rfl

end Tile.Construction.Passes.Delay.ContinuingIndexed



end

-- source: Tile.Construction.Passes.Delay.ContinuingConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ContinuingConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.PrefixIndexed (count)

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.ContinuingIndexed

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.IndexedRoute

theorem live (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) =
    true) :
    (keyOf s).live = true := by
  cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]

theorem final_port (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    prefixFinal μ p (keyOf s) = some (xm,.route μ p (keyOf s) .tailFork) := by
  cases hk : keyOf s with
  | dormant => simp [hk,Tile.Construction.Passes.Delay.West.continuing] at hs
  | idle ph => rfl
  | deposit ph bit first final =>
    cases final <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,prefixFinal]

/-- All prefix edges retain their source receiver after adding the cap blocker. -/
theorem prefix_step (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing
        (keyOf s) = true)
    (i : Fin (count s)) :
    ∃ out, LocalStepOK S (canonicalIndex S.tileSet) (occupied μ p s i.val)
      ⟨sourceMove μ p s i.val,out,sourceMove μ p s (i.val+1)⟩ := by
  have hsub := prefix_occupied_subset μ p s i.val (by omega)
  by_cases hi : i.val+1 < count s
  · refine ⟨prefixOutgoing (keyOf s) i,?_,future_vacant μ p s hs _ _ (by omega) (by omega),?_,?_⟩
    · rw [source_prefix μ p s i.val i.isLt,source_prefix μ p s (i.val+1) hi]
      exact (Tile.Construction.Passes.Delay.PrefixConsumer.prefix_localStep S hstock hpositive μ p s
          (live s hs) i hi).1
    · rw [source_prefix μ p s i.val i.isLt,source_prefix μ p s (i.val+1) hi]
      exact (Tile.Construction.Passes.Delay.PrefixConsumer.prefix_localStep S hstock hpositive μ p s
          (live s hs) i hi).2.2.1
    · intro d hd
      rw [source_prefix μ p s i.val i.isLt]
      rcases (Tile.Construction.Passes.Delay.PrefixConsumer.prefix_localStep S hstock hpositive μ p
          s (live s hs) i hi).2.2.2 d hd with hb | he
      · exact Or.inl (hsub hb)
      · exact Or.inr he
  · have he : i.val+1 = count s := by omega
    have hgeo : nbr (sourceMove μ p s i.val).1 xm = (sourceMove μ p s (i.val+1)).1 := by
      rw [last_position μ p s hs i he,he,source_fork]
      change nbr (pos 32 8 5) xm = pos 31 8 5
      decide
    have hocc : nbr (sourceMove μ p s i.val).1 (prefixIncoming (keyOf s) i) ∈
        occupied μ p s i.val := by
      rw [source_prefix μ p s i.val i.isLt,
          Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at μ p s i]
      exact hsub (Tile.Construction.Passes.Delay.PrefixIndexed.predecessor_occupied μ p s
          (live s hs) i)
    have hneq : xm ≠ prefixIncoming (keyOf s) i := by
      intro hh
      rw [←hh,hgeo] at hocc
      exact future_vacant μ p s hs _ _ (by omega) (by omega) hocc
    have hface : prefixTile μ p (keyOf s) 31 0 i xm = some (.route μ p (keyOf s) .tailFork) := by
      simp [prefixTile,serialTile,hi,final_port μ p s hs,
        show xm ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
            (point (prefixPoints 31 0 (keyOf s)) i)
          (prior (prefixPoints 31 0 (keyOf s)) (31,1,0) i) from hneq]
    refine ⟨xm,hgeo,future_vacant μ p s hs _ _ (by omega) (by omega),?_,?_⟩
    · rw
        [source_prefix μ p s i.val i.isLt,Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at
        μ p s i,he,source_fork]
      simp only [forkMove,indexedIncoming,hface,hpositive,↓reduceIte]
      ext t
      rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
        (canonicalIndex_checkB S.tileSet) (_,_) t]
      rw [hstock,← Tile.Construction.Family.Family.mem_fibre]
      change t ∈ delayFamily.fibre xp (some (.route μ p (keyOf s) .tailFork)) ↔ _
      rw [Tile.Construction.Passes.Delay.TailForkReceivers.delayFamily_tailFork_fibre μ p s hs]
    · intro d hd
      by_cases hin : d = prefixIncoming (keyOf s) i
      · left; rw [hin]; exact hocc
      · right
        rw [source_prefix μ p s i.val i.isLt,
            Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at μ p s i]
        have hface : prefixTile μ p (keyOf s) 31 0 i d = none := by
          simp [prefixTile,serialTile,hi,final_port μ p s hs,hd,
            show d ≠ Tile.Construction.Passes.Fan.StructuralGuide.toward
                (point (prefixPoints 31 0 (keyOf s)) i)
              (prior (prefixPoints 31 0 (keyOf s)) (31,1,0) i) from hin]
        simp [indexedIncoming,hface]

/-- The fork's incoming neighbor and upper cap block its two other live faces. -/
theorem fork_step (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing
        (keyOf s) = true) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied μ p s (count s))
      ⟨sourceMove μ p s (count s),zm,sourceMove μ p s (count s+1)⟩ := by
  refine ⟨?_,future_vacant μ p s hs _ _ (by omega) (by omega),?_,?_⟩
  · rw [source_fork,source_lower,lowerMove_position]
    change nbr (pos 31 8 5) zm = pos 31 8 4
    decide
  · rw [source_fork,source_lower]
    have hf : (forkMove μ p s).2 zm = some (.route μ p (keyOf s) (.lowerStart true)) := by
      simp [forkMove,tailForkTile,zm,xp]
    simp only [indexedIncoming,hf,hpositive,↓reduceIte]
    ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (_,_) t]
    rw [hstock,← Tile.Construction.Family.Family.mem_fibre]
    change t ∈ delayFamily.fibre zp (some (.route μ p (keyOf s) (.lowerStart true))) ↔ _
    rw [Tile.Construction.Passes.Delay.SegmentStarts.delayFamily_lowerStart_fibre μ p s hs true]
    rfl
  · intro d hd
    rw [source_fork]
    by_cases hx : d = xp
    · left; subst d
      have hn : 0 < count s := Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_pos
          31 0 (keyOf s) (live s hs)
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨count s-1,Finset.mem_range.mpr (by omega),?_⟩
      rw [last_position μ p s hs ⟨count s-1,by omega⟩ (by change count s-1+1 = count s; omega)]
      change pos 32 8 5 = nbr (pos 31 8 5) xp
      decide
    · by_cases hz : d = zp
      · left; subst d
        apply Finset.mem_union_left
        change nbr (pos 31 8 5) zp ∈ {pos 31 1 0,pos 31 8 6}
        rw [show nbr (pos 31 8 5) zp = pos 31 8 6 by decide]
        simp
      · right
        have hf : (forkMove μ p s).2 d = none := by simp [forkMove,tailForkTile,hx,hd,hz]
        simp [indexedIncoming,hf]

/-- The whole continuing source route is checked with exactly the producer and cap blockers. -/
theorem continuing_route_ok (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (hs : Tile.Construction.Passes.Delay.West.continuing
        (keyOf s) = true) :
    RouteOK S (canonicalIndex S.tileSet) {pos 31 1 0,pos 31 8 6} (sourceMoves μ p s) := by
  rw [source_eq_range]
  have h := indexed_range_route S (canonicalIndex S.tileSet)
    (sourceMove μ p s) (occupied μ p s) (count s+2)
    (fun k => rangeOccupied_succ _ _ k)
    (fun k hk => by
      by_cases hi : k < count s
      · exact prefix_step S hstock hpositive μ p s hs ⟨k,hi⟩
      · have he : k = count s := by omega
        subst k
        exact ⟨zm,fork_step S hstock hpositive μ p s hs⟩)
    (count s+2) 0 (by omega)
  simpa [occupied,rangeOccupied,←List.range_eq_range'] using h

end Tile.Construction.Passes.Delay.ContinuingConsumer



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

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_tileSet : refDly.tileSet = delayFamily.stock := rfl

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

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

-- source: Tile.Construction.Passes.Lift.PaintChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- The prefix of a chain is a chain. -/
theorem BondChain.of_append_left (ys : List SMove) :
    ∀ xs : List SMove, BondChain (xs ++ ys) → BondChain xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨h.1, BondChain.of_append_left ys (b :: rest) h.2⟩

end Tile.Construction.Passes.Lift.PaintChain

namespace Tile.Construction.Passes.Lift.PaintChain.MoveMap

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- A positive bond of the source glue between adjacent moves is carried. -/
theorem bonds (F : MoveMap G) (a b : PhysicalMove 3 L) (e : Direction 3)
    (hpos : nbr a.1 e = b.1) (hb : 0 < bondStrength G.interactionLaw a.2 b.2 e) :
    Bonds (F.apply a) (F.apply b) :=
  ⟨F.dir e, by rw [apply_fst, apply_fst, ← F.nbr_eq, hpos], F.bond_pos a.2 b.2 e hb⟩

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

end Good

end Tile.Construction.Passes.Lift.PaintChain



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

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun NativeFrame SourcePiece Engine columnOrigin delayTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

noncomputable section

/-- One checked station step supplies the *positive source bond*. It is
obtained from indexedIncoming and canonical index soundness, not merely
from adjacency, or from a fabricated GoodStep certificate. -/
theorem localStep_positive
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    {B : Finset (Position 3)} {a b : PhysicalMove 3 L}
    {out : Direction 3}
    (h : LocalStepOK S index B ⟨a, out, b⟩) :
    ∃ e : Direction 3,
      nbr a.1 e = b.1 ∧
      0 < bondStrength S.glue.interactionLaw a.2 b.2 e := by
  obtain ⟨hpos, _, hrecv, _⟩ := h
  refine ⟨out, hpos, ?_⟩
  have hm : b.2 ∈ incomingTiles S a.2 out := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex a.2 out]
    rw [hrecv]
    exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  rw [← bondStrength_reverse]
  simpa only [bondStrength, Direction.opposite_opposite] using hb

/-- Generic RouteOK recursion, preserving its source occupancy update.
Each adjacent source step is mapped by a genuine positive-bond MoveMap. -/
theorem routeOK_bondChain
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    (F : Tile.Construction.Passes.Lift.PaintChain.MoveMap S.glue) :
    ∀ (B : Finset (Position 3)) (route : List (PhysicalMove 3 L)),
      RouteOK S index B route →
      Tile.Construction.Passes.Lift.PaintChain.BondChain (route.map F.apply)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | B, a :: b :: rest, h => by
      obtain ⟨out, hstep⟩ := h.1
      obtain ⟨e, hp, hb⟩ :=
        localStep_positive S index hindex hstep
      exact ⟨F.bonds a b e hp hb,
        routeOK_bondChain S index hindex F
          (insert a.1 B) (b :: rest) h.2⟩

end

end Tile.Construction.Passes.Delay.StationParents



end

-- source: Tile.Construction.Passes.Delay.ReturnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece)

open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap)

noncomputable section

/-- Exact *normal-form* prefix and tail fork: no extra lower tile is emitted.
The reference continuing route supplies its whole internal positive chain. -/
theorem prefix_fork_internal_chain
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (F : MoveMap refDly.glue) :
    BondChain
      ((prefixPiece μ p (keyOf s) 31 0 ++
         [Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s]).map F.apply) := by
  have hr := Tile.Construction.Passes.Delay.ContinuingConsumer.continuing_route_ok
    refDly refDly_tileSet refDly_pos μ p s hs
  have hc :
      BondChain ((Tile.Construction.Passes.Delay.ContinuingIndexed.sourceMoves μ p s).map
          F.apply) :=
    Tile.Construction.Passes.Delay.StationParents.routeOK_bondChain
      refDly (canonicalIndex refDly.tileSet)
      (canonicalIndex_checkB refDly.tileSet) F _ _ hr
  have hh :
      BondChain
        ((prefixPiece μ p (keyOf s) 31 0 ++
          [Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s]).map F.apply ++
          [F.apply (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p s)]) := by
    simpa only [Tile.Construction.Passes.Delay.ContinuingIndexed.sourceMoves,
      List.map_append, List.map_singleton, List.map_cons, List.map_nil, List.singleton_append,
          List.append_assoc] using hc
  exact BondChain.of_append_left _ _ hh

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

open Tile.Construction.Passes.Delay.StationParents (routeOK_bondChain)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

theorem prefixPiece_shift (μ : Mode) (p : Parity) (k : DKey) (x : Int) :
    prefixPiece μ p k x 0 =
      (prefixPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp only [prefixPiece, List.length_map, List.length_finRange]
    exact prefixPoints_length x k
  · intro i hi hj
    have hbase : i < (prefixPoints 31 0 k).length := by
      simpa only [prefixPiece, List.length_map,
        List.length_finRange, prefixPoints_length x k] using hi
    have hpts := prefixPoints_shiftX 31 (x-31) k
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [prefixPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact prefixTile_eq μ p k x
        ⟨i, by simpa only [prefixPoints_length x k] using hbase⟩

theorem fork_translate (μ : Mode) (p : Parity) (s : DState) (L : Nat) :
    translateMove (off L) (Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s) =
      fork μ p (keyOf s) L := by
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove,off,fork,
      Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove,Position.translate,pos] <;> ring
  · rfl

theorem prefix_fork_chain_proof (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat) :
    BondChain ((prefixPiece μ p (keyOf s) (xcol L) 0 ++
      [fork μ p (keyOf s) L]).map F.apply) := by
  have hc := prefix_fork_internal_chain μ p s hs (preShift F (off L))
  change BondChain ((prefixPiece μ p (keyOf s) 31 0 ++
    [Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove μ p s]).map
      (fun m => F.apply (translateMove (off L) m))) at hc
  simp only [List.map_append,List.map_singleton] at hc
  rw [fork_translate] at hc
  rw [prefixPiece_shift]
  simpa only [List.map_append,List.map_singleton,List.map_map,Function.comp_def,off] using hc

end

end Tile.Construction.Passes.Delay.ReturnParents



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.ReturnParents in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.StructuralRoutePrefix in
open Tile.Construction.Passes.Delay.StructuralRouteContinuation in
open Tile.Construction.Passes.Delay.Stage.J in
open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece) in
open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap) in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
open Tile.Construction.Passes.Delay.StructuralRouteTranslate in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile) in
theorem solution :
    ∀ (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L : Nat),
    BondChain ((prefixPiece μ p (keyOf s) (xcol L) 0 ++
      [fork μ p (keyOf s) L]).map F.apply) :=
  @Tile.Construction.Passes.Delay.ReturnParents.prefix_fork_chain_proof
end
