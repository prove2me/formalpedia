-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.IdleRegistration.raw_delay_idle_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:50:20.411464+00:00
-- url     : https://prove2.me/submissions/7c5d755d-f165-4d04-921f-c48aac6bd758

import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_e3.hex_d1.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_retained_fibre
import Theorems.hex_d6.hex_3a.Thm_Tile_Construction_Passes_Delay_ReturnParents_segments_head_chain
import Theorems.hex_26.hex_0a.Thm_Tile_Construction_Passes_Delay_TailRegistration_segment_edge_receiver_star
import Theorems.hex_0b.hex_b1.Thm_Tile_Construction_Passes_Out_OutgoingStationChain_route_station_writer
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Theorems.hex_f7.hex_61.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_continuing_tail_fibre
import Theorems.hex_00.hex_8f.Thm_Tile_Construction_Passes_Delay_IdleRegistration_star_idle_edge_fibre
import Theorems.hex_f6.hex_cb.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_lo3_fibre
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Chain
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
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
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
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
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
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Tactic.IntervalCases
import Init.Data.BitVec.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Word

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Transducer

theorem run_length : ∀ (s : DState) (w : List Bool),
    (run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp [run, run_length (delta s b).2 w]

theorem stageRow_length (w : List Bool) : ∀ g,
    (stageRow w g).length = w.length
  | 0 => rfl
  | g + 1 => by simp [stageRow, run_length, stageRow_length w g]

end Tile.Construction.Passes.Delay.Word



end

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

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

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

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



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

/-- A lower-route tile depends on the semantic path index, never its column. -/
theorem lowerTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) (i : Fin (lowerPoints x 0 first).length) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first x 0 i =
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first 31 0
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (lowerPoints x 0 first) (x,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩)) i = _
  have h := serialTile_shiftX (x - 31) (lowerPoints 31 0 first) (31,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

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

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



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

/-- The final outgoing assignment is unmasked when its face differs from
incoming. This is the terminal source-fidelity condition. -/
theorem serialTile_final_out (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : ¬i.val+1 < xs.length) (d : Direction 3) (g : Label)
    (hfinal : finalPort = some (d,g))
    (hno : toward (point xs i) (prior xs producer i) ≠ d) :
    serialTile xs producer incoming edge finalPort i d = some g := by
  simp [serialTile,hn,hfinal,hno.symm]

end Tile.Construction.Passes.Delay.SerialClassifier



end

-- source: Tile.Construction.Passes.Delay.SegmentGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

theorem segmentPiece_positions (μ : Mode) (p : Parity) (k : DKey) (first : Bool) :
    (segmentPiece μ p k first 31 0).map Prod.fst = segmentPositions first := by
  simp [segmentPiece,lowerPiece,westPiece,segmentPositions,lowerPosition,
    List.map_map,Function.comp_def]

end Tile.Construction.Passes.Delay.SegmentGeometry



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

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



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

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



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

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Delay.SegmentRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory

theorem lower_other_empty (μ : Mode) (p : Parity) (k : DKey) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) (e : Direction 3)
    (hin : e ≠ lowerIncoming first i) (hout : e ≠ lowerOutgoing first i) :
    (lowerMove μ p k first i).2 e = none := by
  simp only [lowerIncoming] at hin
  by_cases hi : i.val+1 < (lowerPoints 31 0 first).length
  · simp only [lowerOutgoing,hi,dite_true] at hout
    simp [lowerMove,lowerTile,serialTile,hi,hin,hout]
  · simp only [lowerOutgoing,hi,dite_false] at hout
    simp [lowerMove,lowerTile,serialTile,hi,hin,hout]

end Tile.Construction.Passes.Delay.SegmentRoute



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

-- source: Tile.Construction.Passes.Delay.SegmentIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts

theorem sourceMoves_length (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    (sourceMoves μ p s first final).length = 79 := by
  simp [sourceMoves,segmentPiece,lowerPiece,westPiece,lower_length]

theorem map_getD {α β : Type*} (f : α → β) (xs : List α) (n : Nat) (d : α) :
    f ((xs[n]?).getD d) = (((xs.map f)[n]?).getD (f d)) := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem sourceMove_position (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) :
    (sourceMove μ p s first final n).1 = segmentPosition first final n := by
  unfold sourceMove
  rw [map_getD Prod.fst]
  simp only [sourceMoves,List.map_append,segmentPiece_positions,List.map_singleton]
  cases final <;> rfl

/-- Source-index lookup for all lower cells at once. -/
theorem sourceMove_lower (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    sourceMove μ p s first final i.val = lowerMove μ p (keyOf s) first i := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,List.finRange,List.getElem?_ofFn,i.isLt,lowerMove,lowerPosition]

theorem sourceMove_west (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (i : Fin 30) :
    sourceMove μ p s first final (47+i.val) =
      (pos (29-(i.val : Int)) 8 5,westTile μ p (keyOf s) i) := by
  have h47 : ¬47+i.val < 47 := by omega
  have h77 : 47+i.val < 77 := by omega
  have h78 : 47+i.val < 78 := by omega
  have hlow : (lowerPiece μ p (keyOf s) first 31 0).length = 47 := by
    simp [lowerPiece,lower_length]
  have hwest : (westPiece μ p (keyOf s) 31 0).length = 30 := by simp [westPiece]
  simp only [sourceMove,sourceMoves,segmentPiece,List.getElem?_append,
    List.length_append,List.length_cons,List.length_nil,hlow,hwest]
  simp only [show 47+30+1 = 78 by decide,show 47+30 = 77 by decide,
    h78,h77,h47,↓reduceIte,Nat.add_sub_cancel_left]
  simp only [westPiece,List.getElem?_map,List.finRange,List.getElem?_ofFn,
    i.isLt,↓reduceDIte,Option.map_some,Option.getD_some]
  rfl

theorem sourceMove_fork (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMove μ p s first final 77 = (pos (-1) 8 5,middleForkTile μ p (keyOf s)) := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,lower_length]

theorem sourceMove_exit (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMove μ p s first final 78 = segmentExitMove μ p s final := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,lower_length]

end Tile.Construction.Passes.Delay.SegmentIndexed



end

-- source: Tile.Construction.Passes.Delay.HeadGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

/-- The source incoming and outgoing assignments never mask one another. -/
theorem head_ports_distinct : ∀ i, headIncoming i ≠ headOutgoing i := by decide

/-- Every internal source edge reaches the next head cell on its receiving face. -/
theorem head_internal_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    ∀ h : i.val+1 < (headPoints (-1) 0).length,
      nbr (headPosition i) (headOutgoing i) = headPosition ⟨i.val+1,h⟩ ∧
      headIncoming ⟨i.val+1,h⟩ = (headOutgoing i).opposite := by decide

/-- An incoming neighbor is exactly the declared parent or predecessor. -/
theorem head_predecessor_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    (i.val = 0 → nbr (headPosition i) (headIncoming i) = pos (-1) 8 5) ∧
    (∀ h : 0 < i.val,
      nbr (headPosition i) (headIncoming i) = headPosition ⟨i.val-1,by omega⟩) := by decide

/-- The final source cell exposes the reader directly above it. -/
theorem head_final_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    ¬i.val+1 < (headPoints (-1) 0).length →
      headPosition i = pos (-1) 18 0 ∧ headOutgoing i = zp ∧
      nbr (headPosition i) (headOutgoing i) = pos (-1) 18 1 := by decide

end Tile.Construction.Passes.Delay.HeadGeometry



end

-- source: Tile.Construction.Passes.Delay.SegmentIndexedGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentIndexedGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentIndexed

theorem segmentPosition_eq (first final : Bool) (n : Nat) (hn : n < 79) :
    segmentPosition first final n = indexedPosition first final n := by
  -- Projection is independent of control; instantiate the universal source
  -- lookup theorem once, then discard its tile component.
  rw [← sourceMove_position .D .even Tile.Construction.Passes.Delay.Control.initial first final n]
  by_cases hl : n < (lowerPoints 31 0 first).length
  · rw [sourceMove_lower .D .even Tile.Construction.Passes.Delay.Control.initial first final ⟨n,hl⟩]
    simp only [Tile.Construction.Passes.Delay.SegmentRoute.lowerMove,indexedPosition,hl,dite_true]
  · have hn47 : ¬n < 47 := by simpa only [lower_length] using hl
    by_cases hw : n < 77
    · have hi : n-47 < 30 := by omega
      have he : 47+(n-47) = n := by omega
      have hlookup := sourceMove_west .D .even Tile.Construction.Passes.Delay.Control.initial first
          final ⟨n-47,hi⟩
      simp only [he] at hlookup
      rw [hlookup]
      simp only [indexedPosition,hl,dite_false,hw,ite_true]
    · have hc : n = 77 ∨ n = 78 := by omega
      rcases hc with rfl | rfl
      · rw [sourceMove_fork]
        simp [indexedPosition,lower_length]
      · rw [sourceMove_exit]
        cases final <;> simp [indexedPosition,lower_length,segmentExitMove]

theorem lower_edge_geometry (first final : Bool) :
    ∀ n : Fin 47,
      nbr (indexedPosition first final n.val) (segmentOutput first final n.val) =
        indexedPosition first final (n.val+1) ∧
      nbr (indexedPosition first final n.val) (segmentInput first n.val) =
        (if n.val = 0 then pos 31 8 5 else indexedPosition first final (n.val-1)) := by
  cases first <;> cases final <;> decide

theorem west_fork_edge_geometry (first final : Bool) :
    ∀ n : Fin 31,
      nbr (indexedPosition first final (47+n.val)) (segmentOutput first final (47+n.val)) =
        indexedPosition first final (47+n.val+1) ∧
      nbr (indexedPosition first final (47+n.val)) (segmentInput first (47+n.val)) =
        indexedPosition first final (47+n.val-1) := by
  cases first <;> cases final <;> decide

/-- Every edge of the exact indexed source list has its intended unit
neighbor and occupied predecessor, including the selected exit. -/
theorem segment_edge_geometry (first final : Bool) (n : Nat) (hn : n < 78) :
    nbr (segmentPosition first final n) (segmentOutput first final n) =
      segmentPosition first final (n+1) ∧
    nbr (segmentPosition first final n) (segmentInput first n) =
      (if n = 0 then pos 31 8 5 else segmentPosition first final (n-1)) := by
  rw [segmentPosition_eq first final n (by omega),
    segmentPosition_eq first final (n+1) (by omega),
    segmentPosition_eq first final (n-1) (by omega)]
  by_cases hl : n < 47
  · exact lower_edge_geometry first final ⟨n,hl⟩
  · have hw : n-47 < 31 := by omega
    have he : 47+(n-47) = n := by omega
    simpa only [he,show n ≠ 0 by omega,↓reduceIte] using
      west_fork_edge_geometry first final ⟨n-47,hw⟩

end Tile.Construction.Passes.Delay.SegmentIndexedGeometry



end

-- source: Tile.Construction.Passes.Delay.HeadReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.HeadGeometry Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- A head edge can occur only as the preceding input or current output
of the same mode/parity/key and source index. -/
theorem headEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Nat) (j : Fin (headPoints (-1) 0).length) (e : Direction 3)
    (hf : headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j e =
      some (.route μ p k (.headEdge i))) :
    μ' = μ ∧ p' = p ∧ k' = k ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = headIncoming j) ∨
       (j.val+1 < (headPoints (-1) 0).length ∧ j.val = i ∧ e = headOutgoing j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (headPoints (-1) 0) (-1,8,5) (.route μ' p' k' .upperStart)
    (fun n => .route μ' p' k' (.headEdge n))
    (some (zp,nextLaunch μ' p' k')) j e (.route μ p k (.headEdge i)) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · simp [hz] at hg
    · simp only [hz,↓reduceIte,Label.route.injEq,RoutePort.headEdge.injEq] at hg
      obtain ⟨hμ,hp,hk,hi⟩ := hg
      exact ⟨hμ,hp,hk,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    simp only [Label.route.injEq,RoutePort.headEdge.injEq] at hg
    obtain ⟨hμ,hp,hk,hi⟩ := hg
    exact ⟨hμ,hp,hk,Or.inr ⟨hn,hi,by simpa [headOutgoing,hn] using he⟩⟩
  · simp [nextLaunch] at hfinal

/-- The opposite receiving face excludes the source sender itself. -/
theorem headEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length)
    (j : Fin (headPoints (-1) 0).length)
    (hf : headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j (headOutgoing i).opposite =
      some (.route μ p k (.headEdge i.val))) :
    headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j =
      headTile μ p k (nextLaunch μ p k) (-1) 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hin | hout⟩ := headEdge_face_source μ μ' p p' k k' i.val j _ hf
  · subst μ'; subst p'; subst k'
    have hj : j = ⟨i.val+1,hi⟩ := by apply Fin.ext; change j.val = i.val+1; omega
    subst j
    rfl
  · subst μ'; subst p'; subst k'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

/-- All other source route roles have disjoint keyed port tags. -/
theorem role_headEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length)
    (r : Role k')
    (hf : roleTile μ' p' k' r (headOutgoing i).opposite =
      some (.route μ p k (.headEdge i.val))) :
    roleTile μ' p' k' r = headTile μ p k (nextLaunch μ p k) (-1) 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | head h j => exact headEdge_receiver_eq μ μ' p p' k k' i hi j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
      (prefixFinal μ' p' k') j (.route μ p k (.headEdge i.val))
      (headOutgoing i).opposite (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle ph => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit ph bit first final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | lowerFirst h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ' p' k' (.lowerStart true)) (fun n => .route μ' p' k' (.lowerEdge true n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k (.headEdge i.val)) (headOutgoing i).opposite
      (by simp) (by intro n; simp) ?_ hf
    intro d l hf hd; cases hf; simp
  | lowerMiddle h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ' p' k' (.lowerStart false)) (fun n => .route μ' p' k' (.lowerEdge false n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k (.headEdge i.val)) (headOutgoing i).opposite
      (by simp) (by intro n; simp) ?_ hf
    intro d l hf hd; cases hf; simp
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> simp_all
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> simp_all
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> simp_all

/-- Every actual continuing key has exactly the next head tile in the full
DELAY operational fibre. This consumes station and all-role exclusions. -/
theorem delayFamily_headEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length) :
    delayFamily.fibre (headOutgoing i).opposite (some (.route μ p (keyOf s) (.headEdge i.val))) =
      {headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 ⟨i.val+1,hi⟩} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute _ μ p (keyOf s) (.headEdge i.val) t ht
  · intro μ' p' k' r hf
    exact role_headEdge_receiver_eq μ μ' p p' (keyOf s) k' i hi r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.head hs ⟨i.val+1,hi⟩⟩
  · rw [← (head_internal_geometry i hi).2]
    simpa [headTile,headIncoming] using serialTile_incoming_face (headPoints (-1) 0)
      (-1,8,5) (.route μ p (keyOf s) .upperStart)
      (fun n => .route μ p (keyOf s) (.headEdge n))
      (some (zp,nextLaunch μ p (keyOf s))) ⟨i.val+1,hi⟩

end Tile.Construction.Passes.Delay.HeadReceivers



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

-- source: Tile.Construction.Passes.Delay.SegmentConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute

open Tile.Construction.Passes.Delay.SegmentStarts Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.SegmentIndexed

open Tile.Construction.Passes.Delay.SegmentIndexedGeometry

open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.Inventory

/-- The input neighbor is the initial fork parent or the immediately
preceding source cell, already present in the accumulated cut. -/
theorem source_predecessor_occupied (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n < 78) :
    nbr (sourceMove μ p s first final n).1 (segmentInput first n) ∈
      segmentOccupied μ p s first final n := by
  rw [sourceMove_position,(segment_edge_geometry first final n hn).2]
  by_cases hz : n = 0
  · simp only [hz,ite_true]
    apply Finset.mem_union.mpr
    left
    simp [segmentInitial]
  · simp only [hz,ite_false]
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_image.mpr
    refine ⟨n-1,Finset.mem_range.mpr (by omega),?_⟩
    exact sourceMove_position μ p s first final (n-1)

/-- Every nonselected face is empty or blocked by the exact accumulated
cut. At the middle fork, the carried guard blocks its unselected exit. -/
theorem source_other_blocked (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) (hn : n < 78) (d : Direction 3)
    (hout : d ≠ segmentOutput first final n) :
    nbr (sourceMove μ p s first final n).1 d ∈ segmentOccupied μ p s first final n ∨
      (sourceMove μ p s first final n).2 d = none := by
  by_cases hin : d = segmentInput first n
  · left; subst d
    exact source_predecessor_occupied μ p s first final n hn
  · by_cases hl : n < (lowerPoints 31 0 first).length
    · right
      rw [sourceMove_lower μ p s first final ⟨n,hl⟩]
      apply lower_other_empty
      · simpa only [segmentInput,hl,dite_true] using hin
      · simpa only [segmentOutput,hl,dite_true] using hout
    · have hn47 : 47 ≤ n := by have hlen := lower_length first; omega
      have hxp : d ≠ xp := by simpa only [segmentInput,hl,dite_false] using hin
      by_cases hw : n < 77
      · right
        let i : Fin 30 := ⟨n-47,by omega⟩
        have he : 47+i.val = n := by dsimp [i]; omega
        have hm := sourceMove_west μ p s first final i
        rw [he] at hm
        rw [hm]
        have hxm : d ≠ xm := by simpa only [segmentOutput,hl,dite_false,hw,ite_true] using hout
        simp [westTile,Tile.Construction.Passes.Delay.West.westTile,hxp,hxm]
      · have hn77 : n = 77 := by omega
        subst n
        rw [sourceMove_fork]
        have hsel : d ≠ (if final then zp else zm) := by
          simpa [segmentOutput,lower_length] using hout
        by_cases hguard : d = (if final then zm else zp)
        · left
          subst d
          have hg : nbr (pos (-1) 8 5) (if final then zm else zp) =
              (if final then pos (-1) 8 4 else pos (-1) 8 6) := by cases final <;> decide
          rw [hg]
          apply Finset.mem_union.mpr
          left
          simp [segmentInitial]
        · right
          cases final <;> simp_all [middleForkTile]

end Tile.Construction.Passes.Delay.SegmentConsumer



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

end Tile.Construction.Passes.Delay.PrefixIndexed



end

-- source: Tile.Construction.Passes.Delay.ContinuingGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ContinuingGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.PrefixGeometry Tile.Construction.Passes.Delay.PrefixAdjacency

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

open Tile.Construction.Passes.Delay.PrefixIndexed (count)

open Tile.Construction.Passes.Delay.IndexedRoute Tile.Construction.Passes.Delay.ContinuingGeometry

theorem lowerMove_position (μ : Mode) (p : Parity) (s : DState) :
    (lowerMove μ p s).1 = pos 31 8 4 := by rfl

theorem source_prefix (μ : Mode) (p : Parity) (s : DState) (n : Nat) (hn : n < count s) :
    sourceMove μ p s n = Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove μ p s n := by
  have hl : n < (prefixPiece μ p (keyOf s) 31 0).length := by simpa [prefixPiece,count] using hn
  simp [sourceMove,sourceMoves,Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove,
      List.getElem?_append,hl]

theorem source_fork (μ : Mode) (p : Parity) (s : DState) :
    sourceMove μ p s (count s) = forkMove μ p s := by
  simp [sourceMove,sourceMoves,prefixPiece,count,List.getElem?_append]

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

-- source: Tile.Construction.Passes.Delay.HeadIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.StageGeometry

theorem sourceMove_head (μ : Mode) (p : Parity) (s : DState)
    (i : Fin (headPoints (-1) 0).length) :
    sourceMove μ p s i.val =
      (headPosition i,headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 i) := by
  simp [sourceMove,sourceMoves,headPiece,List.getElem?_append,
    List.finRange,List.getElem?_ofFn,i.isLt,headPosition,pointPosition]

end Tile.Construction.Passes.Delay.HeadIndexed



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

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.HeadIndexed Tile.Construction.Passes.Delay.HeadReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.IndexedRoute

open Tile.Construction.Passes.Delay.SerialClassifier

/-- The incoming face looks at the fork parent or an earlier source cell. -/
theorem head_predecessor_occupied (μ : Mode) (p : Parity) (s : DState)
    (i : Fin (headPoints (-1) 0).length) :
    nbr (headPosition i) (headIncoming i) ∈ headOccupied μ p s i.val := by
  by_cases hz : i.val = 0
  · rw [(head_predecessor_geometry i).1 hz]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · rw [(head_predecessor_geometry i).2 (by omega)]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨i.val-1,Finset.mem_range.mpr (by omega),?_⟩
    rw [sourceMove_head μ p s ⟨i.val-1,by omega⟩]

/-- Head outputs are unmasked by the incoming-face assignment. -/
theorem head_output_face (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length) :
    headTile μ p k (nextLaunch μ p k) (-1) 0 i (headOutgoing i) =
      some (.route μ p k (.headEdge i.val)) := by
  simp only [headTile,headOutgoing,hi,dite_true]
  apply serialTile_internal_out
  simpa [headIncoming,headOutgoing,hi] using head_ports_distinct i

/-- At the last head cell the outgoing face launches the next reader. -/
theorem head_final_output (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : ¬i.val+1 < (headPoints (-1) 0).length) :
    headTile μ p k (nextLaunch μ p k) (-1) 0 i zp = some (nextLaunch μ p k) := by
  simp only [headTile]
  apply serialTile_final_out _ _ _ _ _ i hi zp _ rfl
  simpa [headIncoming,headOutgoing,hi] using head_ports_distinct i

/-- No third head face carries glue. -/
theorem head_other_empty (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin (headPoints (-1) 0).length) (e : Direction 3)
    (hin : e ≠ headIncoming i) (hout : e ≠ headOutgoing i) :
    headTile μ p k (nextLaunch μ p k) (-1) 0 i e = none := by
  simp only [headIncoming] at hin
  by_cases hi : i.val+1 < (headPoints (-1) 0).length
  · simp only [headOutgoing,hi,dite_true] at hout
    simp [headTile,serialTile,hi,hin,hout]
  · simp only [headOutgoing,hi,dite_false] at hout
    simp [headTile,serialTile,hi,hin,hout]

end Tile.Construction.Passes.Delay.HeadConsumer



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

section Root

variable (root : Root)

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem frame_opposite (j : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.FrameAction.standard String).rotDir j e.opposite =
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Passes.Delay.DepositRepairContacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairContacts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Delay.StructuralRoutePrefix (point prior)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam E N
    starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem frame_zp (j : Fin 4) : (Tile.Construction.Family.FrameAction.standard String).rotDir j zp =
    zp := by
  change QuarterTurn.rotateDirection (Tile.Construction.Native.QT.rhoPow j.val) zp = zp
  generalize Tile.Construction.Native.QT.rhoPow j.val = q
  cases q <;> rfl

end Tile.Construction.Passes.Delay.DepositRepairContacts



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Passes.Delay.Generation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Out.OutgoingSource

/-- The outgoing source evaluator on the DELAY control is the DELAY word run. -/
theorem bitRun_delay_eq : ∀ (s : Tile.Construction.Passes.Delay.Control.DState) (w : List Bool),
    bitRun Tile.Construction.Passes.Delay.Control.delta s w =
        Tile.Construction.Passes.Delay.Word.run s w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun, Tile.Construction.Passes.Delay.Word.run, bitRun_delay_eq _ w]

/-- A DELAY run's key is the stage key of its original word and generation. -/
theorem run_key_eq (run : DelayRun) :
    run.key = Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation := by
  unfold DelayRun.key DelayRun.finalState Tile.Construction.Passes.Delay.Word.passKey
  simp only [Engine.finalState, Engine.delta, Engine.initial, DelayRun.word, DelayRun.initial]
  exact congrArg (fun x => Tile.Construction.Passes.Delay.Control.keyOf x.2) (bitRun_delay_eq _ _)

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem predCell_mem_Blk (s : AuthSource code hcode hseed) : s.predCell ∈ s.Blk :=
  List.mem_cons_self

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

/-- The corresponding fact for a new outgoing occurrence. -/
theorem outgoing_none_bound (d : OutOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.outgoing d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Occurrence.ChoiceBinding, hs, hnone]
  · intro ref h
    rw [hnone] at h
    cases h

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Receiver

end

end Tile.Construction.Select.InteriorLift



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

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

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

theorem lowerPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    lowerPiece μ p k first x 0 =
      (lowerPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece, lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints 31 0 first).length := by
      simpa [lowerPiece, lowerPoints_length] using hi
    have hpts := lowerPoints_shiftX first 31 (x-31)
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [lowerPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact lowerTile_eq μ p k first x
        ⟨i, by simpa only [lowerPoints_length first x] using hbase⟩

theorem westPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) :
    westPiece μ p k x 0 =
      (westPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westPiece]
  · intro i hi hj
    simp only [westPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;> simp [translateMove, pos,
        Position.translate_apply] <;> ring
    · rfl

theorem segmentPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    segmentPiece μ p k first x 0 =
      (segmentPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  simp only [segmentPiece, List.map_append, List.map_singleton]
  rw [lowerPiece_shift, westPiece_shift]
  congr 1
  apply congrArg List.singleton
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove, pos, Position.translate] <;> ring
  · rfl

theorem segmentPiece_last (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (j : Nat) :
    (segmentPiece μ p k first (xcol j) 0).getLast? =
      some (pos (xcol j-32) 8 5,middleForkTile μ p k) := by
  simp only [segmentPiece, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, zero_add]

/-- Key equality of the *entire next tile* when the segment has more to go.
    It uses the installed, checked lowerTile_eq at the new x. -/
theorem nonfinal_exit_full (μ : Mode) (p : Parity) (s : DState)
    (j : Nat) (hj : 1 < j) :
    translateMove (off j)
      (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s false) =
      lowFirst μ p (keyOf s) false (j-1) := by
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove, off, xcol,
      lowFirst, Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove,
      Position.translate_apply, pos] <;> omega
  · change
      lowerTile μ p (keyOf s) false 31 0
        (Tile.Construction.Passes.Delay.SegmentStarts.lowerZero false) =
      lowerTile μ p (keyOf s) false (xcol (j-1)) 0
        (lowZero false (xcol (j-1)))
    exact (lowerTile_eq μ p (keyOf s) false (xcol (j-1))
      (lowZero false (xcol (j-1)))).symm

/-- The final exit is EXACTLY the emitted first head tile. -/
theorem final_exit_full (μ : Mode) (p : Parity) (s : DState) :
    translateMove (off 1)
      (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove μ p s true) =
      hdFirst μ p (keyOf s) := by
  simp [off, xcol, translateMove, hdFirst,
    Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove, Position.translate, pos]

theorem prefix_lower_full (μ : Mode) (p : Parity) (s : DState)
    (L : Nat) (hL : 0 < L) :
    translateMove (off L) (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p s) =
      lowFirst μ p (keyOf s) true L := by
  apply Prod.ext
  · change Position.translate (off L)
      (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove μ p s).1 = pos (xcol L) 8 4
    rw [Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove_position]
    funext d
    fin_cases d <;> simp [off, pos, Position.translate] <;> ring
  · change
      lowerTile μ p (keyOf s) true 31 0
        (Tile.Construction.Passes.Delay.SegmentStarts.lowerZero true) =
      lowerTile μ p (keyOf s) true (xcol L) 0 (lowZero true (xcol L))
    exact (lowerTile_eq μ p (keyOf s) true (xcol L)
      (lowZero true (xcol L))).symm

end

end Tile.Construction.Passes.Delay.ReturnParents



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

noncomputable section

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

end Travel

/-- The exact DELAY station begins with its reader LU. -/
theorem delay_station_head (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Station.stationPiece mode p s b).head?=
      some (Tile.Checker.TreeStock.pos (-1) 1 1,Tile.Construction.Passes.Delay.Reader.readerTile
          mode p s b .lu) := rfl

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Select.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin columnOrigin EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An earlier occurrence's cell is not the cell of a later birth. -/
theorem not_earlier_cell (c g : history.NonseedOccurrence) (hg : history.rank g < history.rank c)
    (h : (history.placement g).position = (history.placement c).position) : False := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hv : past.state.1 (history.placement c).position = none := hatt.2.1
  have hpl := Tile.Construction.Tower.BlockedOccupied.placed_present hg past
  rw [h, hv] at hpl
  cases hpl

variable {raw : RawSkeleton history} {n : Nat}

end

end Tile.Construction.Select.ReturnRegistration



end

-- source: Tile.Construction.Passes.Out.OutgoingPassWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The framed position of a registered writer is its literal indexed source move. -/
theorem writer_position (w : Occurrence) (piece : SourcePiece) (frame : NativeFrame)
    (index : Fin (piece.moves frame.turn).length)
    (hs : w.source = piece) (hf : w.frame = frame) (hi : w.index.val = index.val) :
    w.position = frame.place ((piece.moves frame.turn).get index).1 := by
  unfold Occurrence.position Occurrence.localMove
  subst hs hf
  simp only [hi, List.get_eq_getElem]

end Tile.Construction.Passes.Out.OutgoingPassWriters



end

-- source: Tile.Construction.Passes.Delay.AdjacentConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.AdjacentConsistent

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Fan.StructuralGuide (Pt)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource

/-- Source frames of consecutive generations differ by exactly the native row pitch. -/
theorem next_frame (run : DelayRun) :
    run.next.frame = run.frame.shift (Tile.Checker.TreeStock.pos 0 17 0) := by
  have shift_shift (f : NativeFrame) (a b : Position 3) :
      (f.shift a).shift b = f.shift (a+b) :=
    congrArg (fun origin => (⟨origin,f.turn⟩ : NativeFrame))
      (Tile.Construction.Tower.PredSeams.frame_shift_place f a b)
  change run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*((run.generation+1:Nat):Int)) 0) =
    (run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*(run.generation:Int)) 0)).shift
      (Tile.Checker.TreeStock.pos 0 17 0)
  rw [shift_shift]
  congr 1
  funext k
  fin_cases k <;> simp [Tile.Checker.TreeStock.pos] <;> ring

namespace LegacyAtlas

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope

end LegacyAtlas

end Tile.Construction.Passes.Delay.AdjacentConsistent



end

-- source: Tile.Construction.Passes.Out.ReturnRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.EntryAncestry (Reg)

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (keyId)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove place_nbr)

open Tile.Construction.Select.ReturnRegistration (not_earlier_cell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem prior_mem_Blk (before : Occurrence) (q : Position 3)
    (member : q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
      fun m => before.frame.place m.1) :
    q ∈ (AuthSource.outgoing before : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  exact List.mem_cons_of_mem _ (List.mem_append_right _ member)

end

end Tile.Construction.Passes.Out.ReturnRegistration



end

-- source: Tile.Construction.Passes.Delay.IdleRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IdleRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Select.SeamLifts

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem delta_phase (s : DState) (b : Bool) : statePhase (delta s b).2=statePhase s := by
  rcases s with ⟨v,hv⟩
  cases v <;> rfl

theorem run_phase (s : DState) : ∀w : List Bool,
    statePhase (Tile.Construction.Passes.Delay.Word.run s w).2=statePhase s
  | [] => rfl
  | b::w => (run_phase (delta s b).2 w).trans (delta_phase s b)

theorem idle_phase (s : DState) (phase : Nat) (key : keyOf s=.idle phase) :
    phase=statePhase s := by
  rcases s with ⟨v,hv⟩
  cases v with
  | idle ph => simpa only [keyOf,DKey.idle.injEq,statePhase] using key.symm
  | output ph first held seen =>
    simp only [keyOf] at key
    split at key <;> cases key

theorem start_phase (phase : Nat) (first : Bool) :
    statePhase (startOf phase first)=phase%32 := by
  unfold startOf
  dsimp only
  split <;> rfl

/-- The actual idle phase comes from this same run's original control,
with arbitrary word length. No independent next word is assumed. -/
theorem actual_idle_phase (run : DelayRun) (phase : Nat) (key : run.key=.idle phase) :
    phase=run.generation%32 := by
  have key':=key
  rw [Tile.Construction.Passes.Delay.Generation.run_key_eq] at key'
  change keyOf (Tile.Construction.Passes.Delay.Word.run
      (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)).2=.idle phase
        at key'
  have eq:=idle_phase _ phase key'
  rw [run_phase] at eq
  by_cases zero : run.generation=0
  · rw [zero] at eq ⊢
    exact eq.trans (start_phase 0 true)
  · simp only [Tile.Construction.Passes.Delay.Word.passStart,zero,if_false] at eq
    exact eq.trans ((start_phase _ false).trans (Nat.mod_mod _ _))

theorem idle_next_control (run : DelayRun) (phase : Nat) (key : run.key=.idle phase) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextState
        run.key=run.next.initial := by
  have phaseEq:=actual_idle_phase run phase key
  rw [key]
  change startOf ((phase+1)%32) false=Tile.Construction.Passes.Delay.Word.passStart
      (run.generation+1)
  rw [Tile.Construction.Passes.Delay.Word.passStart,if_neg (by omega),phaseEq]
  congr 1
  omega

open Tile.Construction.Passes.Delay.TailRegistration

theorem star_singleton_of_native (mu : Mode) (p : Parity) (k : DKey) (n : Nat)
    (r : Fin 4) (e : Direction 3) (u : PhysicalTile 3 Label)
    (original : Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e
        (some (.route mu p k (.headEdge n)))={u}) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.route mu p k (.headEdge n)) r))=
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u} := by
  ext t
  rw [star_retained_fibre (.route mu p k (.headEdge n)) (by trivial) r e t,original]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨v,rfl,rfl⟩; rfl
  · intro h; exact ⟨u,rfl,h.symm⟩

theorem idle_cont (run : DelayRun) (phase : Nat) (key : run.key=.idle phase) :
    Tile.Construction.Passes.Delay.West.continuing run.key=true := by rw [key];rfl

theorem source_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key) :
    r.localMove=((native run)[(sourceIndex run phase key r source).val].1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (native run)[(sourceIndex run phase key r source).val].2) := by
  unfold Occurrence.localMove
  simp only [source,SourcePiece.moves,List.getElem_map,native,key]
  rfl

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

theorem station_writer (T : Tower raw N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (source : r.source=.delayIdle run phase key)
    (column : Fin run.word.bits.length)
    (index : Fin ((SourcePiece.delayStation run column).moves r.frame.turn).length) :
    ∃ (b : history.NonseedOccurrence) (hb : history.rank b<history.rank a) (w : Occurrence),
      (T.1 b (lt_trans hb ha)).source=.outgoing w ∧
      w.source=.delayStation run column ∧ w.frame=r.frame ∧ w.index.val=index.val := by
  have notOut : NotOutStation r.source := by rw [source];trivial
  exact route_station_writer T
    (Tile.Construction.Passes.Delay.StripWriters.delayFamily (code:=code) (hcode:=hcode)
        (hseed:=hseed) run)
    a ha r registered notOut
    (fun r' hr' h=>by simp only [IsEntry,hr',source] at h)
    (fun before joined=>by
      rw [source] at joined
      cases joined with
      | delayIdle _ c column _ _ => exact ⟨c,column,rfl⟩)
    column index

theorem outgoing_stop_mem_Blk (r : Occurrence) :
    r.frame.place (pos (-1) 8 4) ∈ (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  have hs : stage (AuthSource.outgoing r : AuthSource code hcode hseed)=
      some (.outgoing r.source.context r.frame) := rfl
  rw [hs]
  change _ ∈ (needs hcode hseed (.outgoing r.source.context r.frame)).map Need.position
  unfold needs
  exact List.mem_map.mpr ⟨⟨.stop,r.frame.place (pos (-1) 8 4)⟩,
    by simp [strip],rfl⟩

theorem station_guide_position (run : DelayRun) (column : Fin run.word.bits.length)
    (j : Fin 4) :
    ∃i : Fin ((SourcePiece.delayStation run column).moves j).length,
      (((SourcePiece.delayStation run column).moves j).get i).1=
        Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6) := by
  let i : Fin 63:=⟨40,by decide⟩
  have point : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i=(31,8,6) := by decide
  let s:=Engine.stateAt (.delay run.initial) run.word.bits column.val
  let bit:=run.word.bits[column.val]
  let tile:=Tile.Construction.Passes.Delay.Guide.guideTile run.mode run.parity (delta s bit).2 i
  have native : (pos 31 8 6,tile)∈Tile.Construction.Passes.Delay.Station.stationPiece run.mode
      run.parity s bit := by
    apply List.mem_append_left
    apply List.mem_append_right
    unfold Tile.Construction.Passes.Delay.Guide.guidePiece
    refine List.mem_map.mpr ⟨i,List.mem_finRange i,?_⟩
    rw [point]
  have member : (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6),
      delayTile j tile)∈(SourcePiece.delayStation run column).moves j := by
    exact List.mem_map.mpr ⟨(pos 31 8 6,tile),native,rfl⟩
  obtain ⟨index,he⟩:=List.mem_iff_get.mp member
  exact ⟨index,congrArg Prod.fst he⟩

theorem tail_guide_not_birth (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (column : Fin run.word.bits.length)
    (position : r.frame.place
      (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6))=
        (history.placement c).position) : False := by
  obtain ⟨index,hi⟩:=station_guide_position run column r.frame.turn
  obtain ⟨b,hb,w,hw,ws,wf,wi⟩:=station_writer T a ha r registered run phase key source column index
  have wp:=writer_position w (.delayStation run column) r.frame index ws wf wi
  rw [hi] at wp
  have node:=(T.1 b (lt_trans hb ha)).node_eq
  rw [hw] at node
  have earlier : (history.placement b).position=w.position:=(congrArg Prod.fst node).symm
  exact Tile.Construction.Select.ReturnRegistration.not_earlier_cell c b (by omega)
      (earlier.trans (wp.trans position))

theorem tail_choice_none (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) : r.choice=none := by
  have h:=r.choice_eq
  have hf : r.source.choiceReached r.index.val=false := by
    generalize r.index.val=k
    rw [source]; rfl
  rw [hf] at h
  cases hc : r.choice with
  | none => rfl
  | some v => rw [hc] at h; cases h

theorem tail_serial_target (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (ref : EntryRef)
    (more : r.index.val+1<(native run).length) :
    ∃after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧
      after.predecessorLocal=r.localMove.1 ∧ after.index.val=r.index.val+1 ∧
          after.source=r.source := by
  have bound : r.index.val+1<(r.source.moves r.frame.turn).length := by
    have length:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
    rw [source_length] at length
    exact lt_of_lt_of_eq more length.symm
  let after : Occurrence:=⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,
    ⟨r.index.val+1,bound⟩,none,by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  · unfold ChoiceStep
    rw [tail_choice_none run phase key cont r source]
    exact Or.inl rfl
  · change (if h : r.index.val+1=0 then _ else _)=_
    rw [dif_neg (by omega)]
    rfl

theorem tail_frame_injective (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

theorem tail_input_of_neighbor (r : Occurrence) (e : Direction 3)
    (h : nbr r.position e=r.predecessorPosition) : r.inputFace=e := by
  let d:=(Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e
  have hd : r.frame.direction d=e := by
    change (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn)
        ((Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn).symm e)=e
    exact Equiv.apply_symm_apply _ _
  have localEdge : nbr r.localMove.1 d=r.predecessorLocal := by
    apply tail_frame_injective r.frame
    rw [← Tile.Construction.Return.KeyedReturnContact.place_nbr]
    change nbr (r.frame.place r.localMove.1) (r.frame.direction d)=r.frame.place r.predecessorLocal
    rw [hd]
    exact h
  change r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)=e
  rw [Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ localEdge]
  exact hd

theorem tailSegments_succ (run : DelayRun) (m : Nat) :
    tailSegments run (m+1)=
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
          run.key
        (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0 ++
      tailSegments run m := by
  simp only [tailSegments,List.range_succ,List.reverse_append,List.reverse_singleton,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem tail_segment_length (run : DelayRun) (first : Bool) (x : Int) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key first x 0).length=78 := by
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift,List.length_map]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece,
      List.length_append,
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerPiece,List.length_map,
        List.length_finRange,
    Tile.Construction.Passes.Delay.SegmentGeometry.lower_length,
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.westPiece,List.length_singleton]

theorem take_length_add_append {α : Type} (pre post : List α) (n : Nat) :
    (pre++post).take (pre.length+n)=pre++post.take n := by
  induction pre with
  | nil => simp
  | cons x pre ih =>
    simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.take_succ_cons] using
      congrArg (List.cons x) ih

theorem tail_native_prior (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (q : Position 3)
    (member : q∈((native run).take r.index.val).map Prod.fst) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply Tile.Construction.Passes.Out.ReturnRegistration.prior_mem_Blk
  obtain ⟨m,hm,rfl⟩:=List.mem_map.mp member
  have moves : r.source.moves r.frame.turn=(native run).map fun m=>
      (m.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2) := by
    rw [source]
    simp only [SourcePiece.moves,native,key]
    rfl
  generalize r.index.val=k at hm ⊢
  rw [moves]
  change _∈(((native run).map fun m=>
    (m.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2)).take
        k).map _
  rw [← List.map_take,List.map_map]
  exact List.mem_map.mpr ⟨m,hm,rfl⟩

theorem tail_segment_prefix (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key)
    (pre segment post : List (PhysicalMove 3 Label)) (n : Nat)
    (cut : native run=pre++segment++post)
    (index : r.index.val=pre.length+n) (bound : n ≤ segment.length)
    (q : Position 3) (member : q∈(pre++segment.take n).map Prod.fst) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply tail_native_prior run phase key cont r source q
  rw [cut,index,List.append_assoc,take_length_add_append,
    List.take_append_of_le_length bound]
  exact member

theorem tail_suffix_cut (run : DelayRun) (m : Nat) (hm : m≤run.word.bits.length)
    (pre : List (PhysicalMove 3 Label))
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*(m : Int)) 8 5))
    (n : Nat) (lower : pre.length≤n)
    (upper : n<(pre++tailSegments run m++tailHead run).length) :
    TailSourceCut run (pre++tailSegments run m++tailHead run) n := by
  induction m generalizing pre with
  | zero =>
    right
    refine ⟨pre,n-pre.length,?_,?_,by omega,?_⟩
    · simp only [tailSegments,List.range_zero,List.reverse_nil,List.flatMap_nil,
        List.append_nil,List.length_append] at upper
      omega
    · simp only [tailSegments,List.range_zero,List.reverse_nil,List.flatMap_nil,List.append_nil]
    · simpa only [Nat.cast_zero,mul_zero,add_zero] using previous
  | succ m ih =>
    have length : (tailSegment run m).length=78:=tail_segment_length run _ _
    have split : pre++tailSegments run (m+1)++tailHead run=
        (pre++tailSegment run m)++tailSegments run m++tailHead run := by
      rw [tailSegments_succ]
      simp only [List.append_assoc]
    by_cases inside : n<pre.length+78
    · left
      refine ⟨m,pre,n-pre.length,by omega,by omega,?_,by omega,previous⟩
      rw [tailSegments_succ]
      simp only [tailSegment,List.append_assoc]
    · have last := Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_last run.mode
        run.parity run.key
        (decide (m+1=run.word.bits.length)) (m+1)
      have lastPoint : (tailSegment run m).getLast?.map Prod.fst=
          some (pos (-1+32*(m : Int)) 8 5) := by
        change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode
            run.parity run.key
          (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0).getLast?.map Prod.fst=_
        change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode
            run.parity run.key
          (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)) 0).getLast?=
          some (pos ((-1+32*((m+1 : Nat) : Int))-32) 8 5,
            Tile.Construction.Passes.Delay.StructuralRouteContinuation.middleForkTile run.mode
                run.parity run.key) at last
        rw [last]
        simp only [Option.map_some,Prod.fst]
        congr 1
        funext axis
        fin_cases axis <;> simp [pos] <;> ring
      have previous' : (pre++tailSegment run m).getLast?.map Prod.fst=
          some (pos (-1+32*(m : Int)) 8 5) := by
        rw [List.getLast?_append]
        cases hlast : (tailSegment run m).getLast? with
        | none => rw [hlast] at lastPoint; cases lastPoint
        | some x => simpa only [hlast,Option.some_or,Option.map_some] using lastPoint
      have cut:=ih (by omega) (pre++tailSegment run m) previous'
          (by simp only [List.length_append,length]; omega)
        (by rwa [← split])
      rwa [← split] at cut

theorem source_decomposition (run : DelayRun) :
    native run=idlePrefix run++
      [(pos (-1+32*(run.word.bits.length : Int)) 8 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
            run.key)]++
      tailSegments run run.word.bits.length++tailHead run := by
  simp only
      [native,idlePrefix,Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece,
    tailSegments,tailHead,zero_sub,zero_add,List.append_assoc]

theorem tail_source_cut (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key)
    (afterFork : prefixLength run<r.index.val) : TailSourceCut run (native run) r.index.val := by
  let pre : List (PhysicalMove 3 Label):=idlePrefix run++
    [(pos (-1+32*(run.word.bits.length : Int)) 8 5,
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
          run.key)]
  have upper:=(sourceIndex run phase key r source).isLt
  change r.index.val<(native run).length at upper
  have split : native run=pre++tailSegments run run.word.bits.length++tailHead run:=by
    simpa only [pre,List.append_assoc] using source_decomposition run
  have previous : pre.getLast?.map Prod.fst=some (pos (-1+32*(run.word.bits.length : Int)) 8
      5) := by
    simp only [pre,List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.map_some,
        Prod.fst]
  have cut:=tail_suffix_cut run run.word.bits.length le_rfl pre previous r.index.val
    (by simp only [pre,List.length_append,List.length_singleton]; change
            (idlePrefix run).length<r.index.val at afterFork; omega)
    (by rwa [←split])
  rwa [←split] at cut

theorem segment_source_lookup (run : DelayRun) (first final : Bool)
    (n : Nat) (hn : n<78) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key first 31 0)[n]?=
      some (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
          run.finalState first final n) := by
  have length:=tail_segment_length run first 31
  unfold Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove
      Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves
  change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode
      run.parity run.key first 31 0)[n]?=
    some (((Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity run.key first 31 0 ++
      [Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove run.mode run.parity
          run.finalState final])[n]?).getD _)
  rw [List.getElem?_append_left (by omega)]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem tail_segment_shift (run : DelayRun) (m : Nat) :
    tailSegment run m=
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
          run.key
        (decide (m+1=run.word.bits.length)) 31 0).map (translateMove (pos (32*(m : Int)) 0 0)) := by
  rw [tailSegment,Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift]
  congr 2
  funext axis
  fin_cases axis <;> simp [pos] <;> ring

theorem tail_after_segment_head (run : DelayRun)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (m : Nat)
    (bound : m<run.word.bits.length) :
    (tailSegments run m++tailHead run).head?=some
      (translateMove (pos (32*(m : Int)) 0 0)
        (Tile.Construction.Passes.Delay.SegmentIndexed.segmentExitMove run.mode run.parity
            run.finalState (decide (m=0)))) := by
  have h:=(Tile.Construction.Passes.Delay.ReturnParents.segments_head_chain
    (Tile.Construction.Passes.Delay.StationParents.delayFrameMap run.frame (pos 0 0 0)) run.mode
        run.parity
    run.finalState cont run.word.bits.length m (by omega)).2
  change (tailSegments run m++tailHead run).head?=_ at h
  cases m with
  | zero =>
    simp only [ite_true] at h
    rw [h]
    congr 1
    exact (Tile.Construction.Passes.Delay.ReturnParents.final_exit_full run.mode run.parity
        run.finalState).symm
  | succ m =>
    have neq : decide (m+1=run.word.bits.length)=false:=by simp; omega
    simp only [Nat.add_eq_zero,Nat.one_ne_zero,and_false,ite_false,neq] at h
    rw [h]
    congr 1
    have he:=Tile.Construction.Passes.Delay.ReturnParents.nonfinal_exit_full run.mode run.parity
        run.finalState
      (m+2) (by omega)
    rw [show m+2-1=m+1 by omega] at he
    have nozero : decide (m+1=0)=false:=by simp
    rw [nozero,← he]
    change translateMove (pos ((-1+32*((m+2 : Nat) : Int))-31) 0 0) _=
      translateMove (pos (32*((m+1 : Nat) : Int)) 0 0) _
    congr 2
    push_cast
    ring

theorem tail_segment_extended (run : DelayRun)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (m : Nat)
    (bound : m<run.word.bits.length) :
    ∃rest,tailSegment run m++tailSegments run m++tailHead run=
      ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode run.parity run.finalState
        (decide (m+1=run.word.bits.length)) (decide (m=0))).map
        (translateMove (pos (32*(m : Int)) 0 0)))++rest := by
  obtain ⟨rest,post⟩:=List.head?_eq_some_iff.mp (tail_after_segment_head run cont m bound)
  refine ⟨rest,?_⟩
  rw [List.append_assoc,post,tail_segment_shift]
  simp only [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves,List.map_append,
      List.map_singleton,
    List.singleton_append,List.append_assoc]
  rfl

theorem tail_segment_native_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (m : Nat) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : native run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n) :
    r.localMove=
      (Position.translate (pos (32*(m : Int)) 0 0)
        (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          (decide (m+1=run.word.bits.length)) (decide (m=0)) n).1,
        Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
          (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
              run.finalState
            (decide (m+1=run.word.bits.length)) (decide (m=0)) n).2) := by
  have length:=tail_segment_length run (decide (m+1=run.word.bits.length))
    (-1+32*((m+1 : Nat) : Int))
  have lookup : (native run)[r.index.val]?=some
      (translateMove (pos (32*(m : Int)) 0 0)
        (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          (decide (m+1=run.word.bits.length)) (decide (m=0)) n)) := by
    rw [cut,index]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by change n<(tailSegment run m).length; exact hn.trans_le
                                        length.ge),
      tail_segment_shift,List.getElem?_map,segment_source_lookup run _ _ n hn]
    rfl
  have bound : r.index.val<(native run).length:=(sourceIndex run phase key r source).isLt
  have value:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  rw [source_move run phase key r source]
  change ((native run)[r.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (native run)[r.index.val].2)=_
  rw [value]
  rfl

theorem segment_range_prefix (run : DelayRun) (first final : Bool)
    (n : Nat) (hn : n≤78) (q : Position 3)
    (member : q∈(Finset.range n).image
      (fun j=>(Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
          run.finalState first final j).1)) :
    q∈((Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece run.mode run.parity
        run.key first 31 0).take n).map Prod.fst := by
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp member
  have bound : j<n:=Finset.mem_range.mp hj
  have length:=tail_segment_length run first 31
  let move:=Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
      run.finalState first final j
  refine List.mem_map.mpr ⟨move,?_,he⟩
  apply List.mem_take_iff_getElem.mpr
  refine ⟨j,by simp only [length]; omega,?_⟩
  exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans
    (segment_source_lookup run first final j (by omega)))

theorem tail_segment_occupied_not_birth (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<N)
    (r : Occurrence) (registered : (T.1 a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (m : Nat) (hm : m<run.word.bits.length) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : native run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5))
    (fresh : (history.placement c).position∉(AuthSource.outgoing r :
        AuthSource code hcode hseed).Blk)
    (q : Position 3)
    (occupied : q∈Tile.Construction.Passes.Delay.SegmentConsumer.segmentOccupied run.mode run.parity
        run.finalState
      (decide (m+1=run.word.bits.length)) (decide (m=0)) n)
    (position : r.frame.place (Position.translate (pos (32*(m : Int)) 0 0) q)=
      (history.placement c).position) : False := by
  change q∈Tile.Construction.Passes.Delay.SegmentIndexed.segmentInitial (decide (m=0)) ∪
    (Finset.range n).image (fun j=>(Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove
        run.mode run.parity
      run.finalState (decide (m+1=run.word.bits.length)) (decide (m=0)) j).1) at occupied
  rcases Finset.mem_union.mp occupied with initial | earlier
  · simp only [Tile.Construction.Passes.Delay.SegmentIndexed.segmentInitial,Finset.mem_insert,
      Finset.mem_singleton] at initial
    rcases initial with producer | guard
    · have mem : q=pos 31 8 5:=producer
      have pq : Position.translate (pos (32*(m : Int)) 0 0) q=
          pos (-1+32*((m+1 : Nat) : Int)) 8 5 := by
        rw [mem]
        funext axis
        fin_cases axis <;> simp [Position.translate_apply,pos] <;> ring
      have preMember : Position.translate (pos (32*(m : Int)) 0 0) q∈pre.map Prod.fst := by
        cases last : pre.getLast? with
        | none => rw [last] at previous; cases previous
        | some v =>
          rw [last] at previous
          have vp : v.1=pos (-1+32*((m+1 : Nat) : Int)) 8 5:=Option.some.inj previous
          exact List.mem_map.mpr ⟨v,List.mem_of_getLast? last,vp.trans pq.symm⟩
      have blocked:=tail_segment_prefix (code:=code) (hcode:=hcode) (hseed:=hseed) run phase key
          cont r source pre (tailSegment run m)
        (tailSegments run m++tailHead run) n (by simpa only [List.append_assoc] using cut)
        index (by have len : (tailSegment run m).length=78:=tail_segment_length run
                    (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)); rw
                    [len]; omega)
        _ (List.mem_map.mpr (by
          obtain ⟨v,hv,hpos⟩:=List.mem_map.mp preMember
          exact ⟨v,List.mem_append_left _ hv,hpos⟩))
      exact fresh (position ▸ blocked)
    · by_cases zero : m=0
      · have qzero : q=pos (-1) 8 4:=by simpa only [zero,decide_true,ite_true] using guard
        have blocked:=outgoing_stop_mem_Blk (code:=code) (hcode:=hcode) (hseed:=hseed) r
        have same : Position.translate (pos (32*(m : Int)) 0 0) q=pos (-1) 8 4 := by
          rw [qzero,zero]
          funext axis
          fin_cases axis <;> simp [Position.translate_apply,pos]
        rw [same] at position
        exact fresh (position ▸ blocked)
      · have qguide : q=pos (-1) 8 6:=by simpa only [zero,decide_false,Bool.false_eq_true,ite_false]
          using guard
        let column : Fin run.word.bits.length:=⟨m-1,by omega⟩
        have col:=Tile.Construction.Passes.Fup.Links.columnOrigin_eq (L:=run.word.bits.length)
            (c:=column.val) column.isLt
        have same : Position.translate (pos (32*(m : Int)) 0 0) q=
            Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6) := by
          rw [qguide,col]
          funext axis
          have mc : (m : Int)=(column.val : Int)+1:=by dsimp [column]; omega
          fin_cases axis <;> simp [Position.translate_apply,pos] <;> omega
        rw [same] at position
        exact tail_guide_not_birth T c hc a ha r registered run phase key cont source column
            position
  · have native:=segment_range_prefix run (decide (m+1=run.word.bits.length)) (decide (m=0)) n
      (by omega) q earlier
    have member : Position.translate (pos (32*(m : Int)) 0 0) q∈
        ((tailSegment run m).take n).map Prod.fst := by
      rw [tail_segment_shift,← List.map_take,List.map_map]
      obtain ⟨v,hv,hpos⟩:=List.mem_map.mp native
      exact List.mem_map.mpr ⟨v,hv,by rw [← hpos]; rfl⟩
    have blocked:=tail_segment_prefix (code:=code) (hcode:=hcode) (hseed:=hseed) run phase key cont
        r source pre (tailSegment run m)
      (tailSegments run m++tailHead run) n (by simpa only [List.append_assoc] using cut)
      index (by have len : (tailSegment run m).length=78:=tail_segment_length run
                  (decide (m+1=run.word.bits.length)) (-1+32*((m+1 : Nat) : Int)); rw [len]; omega)
      _ (by
        obtain ⟨v,hv,hpos⟩:=List.mem_map.mp member
        exact List.mem_map.mpr ⟨v,List.mem_append_right _ hv,hpos⟩)
    exact fresh (position ▸ blocked)

theorem tail_target_at (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (ref : EntryRef)
    (next : PhysicalMove 3 Label) (lookup : (native run)[r.index.val+1]?=some next) :
    ∃after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.frame=r.frame ∧ after.predecessorLocal=r.localMove.1 ∧
      after.localMove=(next.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile
          r.frame.turn next.2) := by
  have more : r.index.val+1<(native run).length:=(List.getElem?_eq_some_iff.mp lookup).1
  obtain ⟨after,graph,href,hpar,none,frame,pred,index,same⟩:=
    tail_serial_target run phase key cont r source ref more
  refine ⟨after,graph,href,hpar,none,frame,pred,?_⟩
  have afterSource : after.source=.delayIdle run phase key:=same.trans source
  have move:=source_move run phase key after afterSource
  have lookup' : (native run)[after.index.val]?=some next:=by rwa [index]
  have bound : after.index.val<(native run).length:=(sourceIndex run phase key after
      afterSource).isLt
  have value:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup')
  change after.localMove=((native run)[after.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile after.frame.turn
        (native run)[after.index.val].2) at move
  rw [value,frame] at move
  exact move

theorem raw_tail_serial_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (out : Direction 3) (next : PhysicalMove 3 Label)
    (direction : (raw.parent c).direction.opposite=out)
    (lookup : (native run)[r.index.val+1]?=some next)
    (edge : nbr r.position out=r.frame.place next.1)
    (receiver : ∃g, r.tile out=some g ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre out.opposite (some g)=
        {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn next.2}) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
    (history.placement c).tile (raw.parent c).direction.opposite at positive
  rw [direction] at position positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  obtain ⟨g,output,singleton⟩:=receiver
  have labelEq : label=g:=Option.some.inj (face.symm.trans output)
  obtain ⟨after,graph,href,hpar,none,frame,pred,move⟩:=tail_target_at run phase key cont r source
    (.birth (history.rank c)) next lookup
  have child : (history.placement c).tile=after.tile := by
    have hm:=Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,recv⟩
    rw [labelEq,singleton] at hm
    change _=after.localMove.2
    rw [move]
    exact Finset.mem_singleton.mp hm
  have afterEdge : nbr r.position out=after.position := by
    change nbr r.position out=after.frame.place after.localMove.1
    rw [move,frame]
    exact edge
  have predecessor : after.predecessorPosition=r.position := by
    change after.frame.place after.predecessorLocal=r.frame.place r.localMove.1
    rw [frame,pred]
  have incoming : after.inputFace=out.opposite:=tail_input_of_neighbor after out.opposite
    (by rw [predecessor,← afterEdge]; exact nbr_nbr_opposite _ _)
  refine ⟨after,⟨graph,hpar,predecessor.symm,?_,?_⟩,href,hpar,none,
    Prod.ext (position.trans afterEdge) child⟩
  · rw [incoming,← afterEdge]; exact nbr_nbr_opposite _ _
  · refine ⟨g,?_,?_⟩
    · rw [incoming,← child,← labelEq]; exact recv
    · rw [incoming,Direction.opposite_opposite]; exact output

theorem tail_segment_direction (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (m : Nat) (hm : m<run.word.bits.length) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : native run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5)) :
    (raw.parent c).direction.opposite=(Tile.Construction.Family.FrameAction.standard String).rotDir
        r.frame.turn
      (Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput
          (decide (m+1=run.word.bits.length)) (decide (m=0)) n) := by
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have move:=tail_segment_native_move run phase key cont r source m pre n hn cut index
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  change ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
      run.finalState
    (tailFirst run m) (tailFinal m) n).2 d).map _=some label at face
  by_cases selected : d=Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput
      (tailFirst run m) (tailFinal m) n
  · exact he.trans (congrArg ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn) selected)
  · obtain blocked | empty:=Tile.Construction.Passes.Delay.SegmentConsumer.source_other_blocked
                      run.mode run.parity
      run.finalState _ _ n hn d selected
    · have world : r.frame.place (Position.translate (pos (32*(m : Int)) 0 0)
          (nbr (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
              run.finalState
            (tailFirst run m) (tailFinal m) n).1 d))=
          (history.placement c).position := by
        rw [← route_nbr_translate,← Tile.Construction.Return.KeyedReturnContact.place_nbr]
        change nbr (r.frame.place (Position.translate (pos (32*(m : Int)) 0 0)
          (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
              run.finalState
            (tailFirst run m) (tailFinal m) n).1))
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d)=_
        rw [← he]
        rw [position,Occurrence.position,move]
      exact False.elim (tail_segment_occupied_not_birth T c hc a (hc ▸ ha) r registered
        run phase key cont source m hm pre n hn cut index previous fresh _ blocked world)
    · rw [empty] at face
      cases face

theorem raw_tail_segment_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (m : Nat) (hm : m<run.word.bits.length) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<78)
    (cut : native run=pre++tailSegment run m++tailSegments run m++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1+32*((m+1 : Nat) : Int)) 8 5)) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  let first:=decide (m+1=run.word.bits.length)
  let final:=decide (m=0)
  let out:=Tile.Construction.Passes.Delay.SegmentIndexed.segmentOutput first final n
  let next:=translateMove (pos (32*(m : Int)) 0 0)
    (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
        first final (n+1))
  have direction:=tail_segment_direction T c hc a ha parent r registered run phase key cont source
    m hm pre n hn cut index previous
  obtain ⟨rest,extended⟩:=tail_segment_extended run cont m hm
  have whole : native run=pre++
      ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode run.parity run.finalState
          first final).map
        (translateMove (pos (32*(m : Int)) 0 0)))++rest := by
    calc
      native run=pre++(tailSegment run m++tailSegments run m++tailHead run) := by
        simpa only [List.append_assoc] using cut
      _=_ := by rw [extended]; simp only [first,final,List.append_assoc]
  have nextBound : n+1<(Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode
      run.parity
      run.finalState first final).length := by
    rw [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves_length]
    omega
  have nativeLookup : (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMoves run.mode run.parity
      run.finalState first final)[n+1]?=some
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final (n+1)) := by
    simp only [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove,
        List.getElem?_eq_getElem nextBound,Option.getD_some]
  have lookup : (native run)[r.index.val+1]?=some next := by
    rw [whole,index,show pre.length+n+1=pre.length+(n+1) by omega]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa only [List.length_map] using nextBound),
      List.getElem?_map,nativeLookup]
    rfl
  have move:=tail_segment_native_move run phase key cont r source m pre n hn cut index
  have localEdge : nbr
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final n).1 out=
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final (n+1)).1 := by
    rw [Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_position,
        Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove_position]
    exact (Tile.Construction.Passes.Delay.SegmentIndexedGeometry.segment_edge_geometry first
        final n hn).1
  have edge : nbr r.position ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn out)=
      r.frame.place next.1 := by
    rw [Occurrence.position,move]
    change nbr (r.frame.place (Position.translate (pos (32*(m : Int)) 0 0)
      (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity run.finalState
          first final n).1))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out)=_
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,route_nbr_translate,localEdge]
    rfl
  obtain ⟨g,output,singleton⟩:=segment_edge_receiver_star run.mode run.parity run.finalState cont
    first final n hn r.frame.turn
  change (Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
      run.finalState first final n).2 out=some g at output
  apply raw_tail_serial_node T c hc a ha parent r registered run phase key cont source
    ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn out) next
        direction lookup edge
  refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r.frame.turn,?_,?_⟩
  · change r.localMove.2 _=_
    rw [move]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply]
    change ((Tile.Construction.Passes.Delay.SegmentIndexed.sourceMove run.mode run.parity
        run.finalState first final n).2 out).map _=_
    rw [output]
    rfl
  · rw [← Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
    exact singleton

theorem head_source_lookup (run : DelayRun) (n : Nat) (hn : n<51) :
    (tailHead run)[n]?=some
      (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
          n) := by
  have length : (tailHead run).length=51:=by
    simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
        List.length_map,List.length_finRange,
      Tile.Construction.Passes.Delay.HeadGeometry.head_length]
  unfold Tile.Construction.Passes.Delay.HeadIndexed.sourceMove
      Tile.Construction.Passes.Delay.HeadIndexed.sourceMoves
  change (tailHead run)[n]?=some (((tailHead run++[_])[n]?).getD _)
  rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
  rfl

theorem tail_head_native_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<51) (cut : native run=pre++tailHead run)
    (index : r.index.val=pre.length+n) :
    r.localMove=((Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity
        run.finalState n).1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
            n).2) := by
  have lookup : (native run)[r.index.val]?=some
      (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
          n) := by
    rw [cut,index,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      head_source_lookup run n hn]
  have bound : r.index.val<(native run).length:=(sourceIndex run phase key r source).isLt
  have value:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  rw [source_move run phase key r source]
  change ((native run)[r.index.val].1,
    Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (native run)[r.index.val].2)=_
  rw [value]

theorem tail_head_occupied_not_birth (run : DelayRun) (phase : Nat)
    (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (pre : List (PhysicalMove 3 Label))
    (n : Nat) (hn : n<51) (cut : native run=pre++tailHead run)
    (index : r.index.val=pre.length+n)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1) 8 5))
    (q : Position 3) (occupied : q∈Tile.Construction.Passes.Delay.HeadConsumer.headOccupied
      run.mode run.parity run.finalState n) :
    r.frame.place q∈(AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  apply tail_segment_prefix run phase key cont r source pre (tailHead run) [] n
    (by simpa only [List.append_nil] using cut) index
    (by simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
        List.length_map,List.length_finRange,
      Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega)
  change q∈({pos (-1) 8 5} : Finset (Position 3)) ∪
    (Finset.range n).image (fun j=>(Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode
        run.parity run.finalState j).1)
    at occupied
  rcases Finset.mem_union.mp occupied with initial | earlier
  · have hq : q=pos (-1) 8 5:=Finset.mem_singleton.mp initial
    cases last : pre.getLast? with
    | none => rw [last] at previous; cases previous
    | some v =>
      rw [last] at previous
      have vp : v.1=pos (-1) 8 5:=Option.some.inj previous
      exact List.mem_map.mpr ⟨v,List.mem_append_left _ (List.mem_of_getLast? last),vp.trans hq.symm⟩
  · obtain ⟨j,hj,he⟩:=Finset.mem_image.mp earlier
    have bound : j<n:=Finset.mem_range.mp hj
    let move:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity
        run.finalState j
    have member : move∈(tailHead run).take n := by
      apply List.mem_take_iff_getElem.mpr
      refine ⟨j,?_,?_⟩
      · simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
          List.length_map,List.length_finRange,
          Tile.Construction.Passes.Delay.HeadGeometry.head_length]
        omega
      · exact Option.some.inj ((List.getElem?_eq_getElem (by
          simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
              List.length_map,List.length_finRange,
            Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega)).symm.trans
                (head_source_lookup run j (by omega)))
    exact List.mem_map.mpr ⟨move,List.mem_append_right _ member,he⟩

theorem tail_head_direction (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key) (pre : List (PhysicalMove 3 Label))
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0).length)
    (cut : native run=pre++tailHead run) (index : r.index.val=pre.length+i.val)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1) 8 5)) :
    (raw.parent c).direction.opposite=(Tile.Construction.Family.FrameAction.standard String).rotDir
        r.frame.turn
      (Tile.Construction.Passes.Delay.HeadGeometry.headOutgoing i) := by
  have hn : i.val<51:=lt_of_lt_of_eq i.isLt Tile.Construction.Passes.Delay.HeadGeometry.head_length
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  have move:=tail_head_native_move run phase key cont r source pre i.val hn cut index
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  change ((Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
      i.val).2 d).map _=some label at face
  by_cases selected : d=Tile.Construction.Passes.Delay.HeadGeometry.headOutgoing i
  · exact he.trans (congrArg ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn) selected)
  · by_cases incoming : d=Tile.Construction.Passes.Delay.HeadGeometry.headIncoming i
    · have blocked:=Tile.Construction.Passes.Delay.HeadConsumer.head_predecessor_occupied run.mode
        run.parity run.finalState i
      have eqpos := Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
          run.finalState i
      have member : nbr (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity
          run.finalState i.val).1 d∈
          Tile.Construction.Passes.Delay.HeadConsumer.headOccupied run.mode run.parity
              run.finalState i.val := by
        rw [eqpos,incoming]
        exact blocked
      have occupied:=tail_head_occupied_not_birth (code:=code) (hcode:=hcode) (hseed:=hseed) run
          phase key cont r source pre i.val hn cut index previous _ member
      have world : r.frame.place (nbr
          (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
              i.val).1 d)=
          (history.placement c).position := by
        rw [← Tile.Construction.Return.KeyedReturnContact.place_nbr]
        change nbr (r.frame.place (Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode
            run.parity run.finalState i.val).1)
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d)=_
        rw [← he,position,Occurrence.position,move]
      exact False.elim (fresh (world ▸ occupied))
    · have empty:=Tile.Construction.Passes.Delay.HeadConsumer.head_other_empty run.mode run.parity
        run.key i d incoming selected
      rw [Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
          run.finalState i] at face
      change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode
          run.parity run.key
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
            run.key) (-1) 0 i d).map _=some label at face
      rw [empty] at face
      cases face

theorem raw_tail_head_internal_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key) (pre : List (PhysicalMove 3 Label))
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1) 0).length)
    (more : i.val+1<51) (cut : native run=pre++tailHead run)
    (index : r.index.val=pre.length+i.val)
    (previous : pre.getLast?.map Prod.fst=some (pos (-1) 8 5)) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  let out:=Tile.Construction.Passes.Delay.HeadGeometry.headOutgoing i
  let next:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
      (i.val+1)
  have bound : i.val<51:=by omega
  have nextBound : i.val+1<(Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
      0).length :=
    lt_of_lt_of_eq more Tile.Construction.Passes.Delay.HeadGeometry.head_length.symm
  let nextIndex : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
      0).length:=⟨i.val+1,nextBound⟩
  have direction:=tail_head_direction T c hc a ha parent r registered run phase key cont source pre
      i cut index previous
  have lookup : (native run)[r.index.val+1]?=some next := by
    rw [cut,index,show pre.length+i.val+1=pre.length+(i.val+1) by omega,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
          head_source_lookup run (i.val+1) more]
  have move:=tail_head_native_move run phase key cont r source pre i.val bound cut index
  have nativeNow:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
      run.finalState i
  have nativeNext:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
      run.finalState nextIndex
  change next=_ at nativeNext
  have edge : nbr r.position ((Tile.Construction.Family.FrameAction.standard String).rotDir
      r.frame.turn out)=
      r.frame.place next.1 := by
    rw [Occurrence.position,move,nativeNow,nativeNext]
    change nbr (r.frame.place (Tile.Construction.Passes.Delay.HeadGeometry.headPosition i))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn out)=r.frame.place
          (Tile.Construction.Passes.Delay.HeadGeometry.headPosition nextIndex)
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
    exact congrArg r.frame.place (Tile.Construction.Passes.Delay.HeadGeometry.head_internal_geometry
        i nextBound).1
  have output:=Tile.Construction.Passes.Delay.HeadConsumer.head_output_face run.mode run.parity
      run.key i nextBound
  change Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode run.parity
      run.key
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
        run.key) (-1) 0 i out=_ at output
  have nativeReceiver:=Tile.Construction.Passes.Delay.HeadReceivers.delayFamily_headEdge_fibre
    run.mode run.parity run.finalState cont i nextBound
  have receiver:=star_singleton_of_native run.mode run.parity run.key i.val r.frame.turn
      out.opposite _ nativeReceiver
  apply raw_tail_serial_node T c hc a ha parent r registered run phase key cont source
    ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn out) next
        direction lookup edge
  refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
    (.route run.mode run.parity run.key (.headEdge i.val)) r.frame.turn,?_,?_⟩
  · change r.localMove.2 _=_
    rw [move,nativeNow]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply]
    change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode run.parity
        run.key
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
          run.key) (-1) 0 i out).map _=_
    rw [output]
    rfl
  · rw [← Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
    rw [nativeNext]
    exact receiver

theorem tail_final_cut (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃pre, native run=pre++tailHead run ∧ r.index.val=pre.length+50 ∧
      pre.getLast?.map Prod.fst=some (pos (-1) 8 5) := by
  have length : (tailHead run).length=51:=by
    simp only [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
        List.length_map,List.length_finRange,
      Tile.Construction.Passes.Delay.HeadGeometry.head_length]
  have sourceLength:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
  rw [source_length] at sourceLength
  have lastNative : r.index.val+1=(native run).length:=last.trans sourceLength
  have afterFork : prefixLength run<r.index.val := by
    have split:=congrArg List.length (source_decomposition run)
    simp only [List.length_append,List.length_singleton,length] at split
    change (idlePrefix run).length<r.index.val
    omega
  rcases tail_source_cut run phase key cont r source afterFork with
    ⟨m,pre,n,hm,hn,cut,index,previous⟩ | ⟨pre,n,hn,cut,index,previous⟩
  · have segmentLength : (tailSegment run m).length=78:=tail_segment_length run _ _
    rw [cut,List.length_append,List.length_append,List.length_append,segmentLength,length,index]
        at lastNative
    omega
  · rw [cut,List.length_append,length,index] at lastNative
    have hn50 : n=50:=by omega
    exact ⟨pre,cut,hn50 ▸ index,previous⟩

theorem tail_final_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    r.localMove=(pos (-1) 18 0,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile
        r.frame.turn
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.headTile run.mode run.parity
          run.key
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch run.mode run.parity
            run.key) (-1) 0 tailLastHead)) := by
  obtain ⟨pre,cut,index,previous⟩:=tail_final_cut run phase key cont r source last
  have move:=tail_head_native_move run phase key cont r source pre 50 (by omega) cut index
  have native:=Tile.Construction.Passes.Delay.HeadIndexed.sourceMove_head run.mode run.parity
      run.finalState tailLastHead
  change Tile.Construction.Passes.Delay.HeadIndexed.sourceMove run.mode run.parity run.finalState
      50=_ at native
  have point:=(Tile.Construction.Passes.Delay.HeadGeometry.head_final_geometry tailLastHead
    (by simp only [tailLastHead,Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega)).1
  rw [native] at move
  simpa only [point,DelayRun.key] using move

theorem tail_next_parity (run : DelayRun) : run.next.parity=run.parity.flip := by
  rcases run with ⟨w,f,mu,p,g⟩
  have h : g%2=0 ∨ g%2=1:=by omega
  rcases h with h | h
  · have hn : (g+1)%2=1:=by omega
    cases p <;> simp [DelayRun.next,DelayRun.parity,Parity.flip,h,hn]
  · have hn : (g+1)%2=0:=by omega
    cases p <;> simp [DelayRun.next,DelayRun.parity,Parity.flip,h,hn]

theorem tail_next_target (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true) (r : Occurrence)
    (source : r.source=.delayIdle run phase key) (ref : EntryRef)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃after : Occurrence, SourceGraph r after ∧ after.ref=ref ∧ after.parent=r.ref ∧
      after.choice=none ∧ after.predecessorPosition=r.position ∧
      nbr r.position zp=after.position ∧
      after.tile=Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.Driver.luTile run.mode run.parity.flip
          (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextState run.key)) := by
  have hw : run.word.bits≠[] := by
    have h:=r.nonemptyWord
    rw [source] at h
    exact h
  have sameLength : run.next.word.bits.length=run.word.bits.length := by
    change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
        (run.generation+1)).length=
      (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length
    rw [Tile.Construction.Passes.Delay.Word.stageRow_length,
        Tile.Construction.Passes.Delay.Word.stageRow_length]
  have nonempty : 0<run.next.word.bits.length := by
    rw [sameLength]
    exact List.length_pos_of_ne_nil hw
  have hwNext : run.next.word.bits≠[]:=List.ne_nil_of_length_pos nonempty
  let col : Fin run.next.word.bits.length:=⟨0,nonempty⟩
  let piece:=SourcePiece.delayStation run.next col
  have column : columnOrigin run.next.word.bits.length 0=pos 0 0 0 := by
    simpa [pos] using Tile.Construction.Dispatch.Cube.columnOrigin_coords run.next.word.bits.length
        0 nonempty
  have head : (piece.moves run.next.frame.turn).head?=some
      (pos (-1) 1 1,delayTile run.next.frame.turn
        (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity run.next.initial
            (run.next.word.bits[0]'nonempty) .lu)) := by
    change ((Tile.Construction.Passes.Delay.Station.stationPiece run.next.mode run.next.parity
      (Engine.stateAt (.delay run.next.initial) run.next.word.bits 0)
          (run.next.word.bits[0]'nonempty)).map
      (fun m=>(Position.translate (columnOrigin run.next.word.bits.length 0) m.1,
        delayTile run.next.frame.turn m.2))).head?=_
    rw [List.head?_map]
    rw [Tile.Construction.Arm.Parents.delay_station_head run.next.mode run.next.parity
      (Engine.stateAt (.delay run.next.initial) run.next.word.bits 0)
          (run.next.word.bits[0]'nonempty)]
    rw [column]
    simp only [Option.map_some,Prod.fst,Prod.snd]
    apply congrArg some
    apply Prod.ext
    · funext axis
      fin_cases axis <;> rfl
    · rfl
  have pieceNonempty : 0<(piece.moves run.next.frame.turn).length := by
    cases he : piece.moves run.next.frame.turn with
    | nil => rw [he] at head; cases head
    | cons x xs => simp
  let after : Occurrence:=⟨ref,r.ref,piece,run.next.frame,rfl,hwNext,
    ⟨0,pieceNonempty⟩,none,rfl⟩
  have afterMove : after.localMove=(pos (-1) 1 1,delayTile run.next.frame.turn
      (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity run.next.initial
          (run.next.word.bits[0]'nonempty) .lu)) := by
    change (piece.moves run.next.frame.turn)[0]'pieceNonempty=_
    have lookup := head
    rw [List.head?_eq_getElem?] at lookup
    exact Option.some.inj ((List.getElem?_eq_getElem pieceNonempty).symm.trans lookup)
  have frame : r.frame=run.frame := by
    have h:=r.frame_eq
    rw [source] at h
    exact h
  have move:=tail_final_move run phase key cont r source last
  have old : r.position=r.frame.place (pos (-1) 18 0) := by rw [Occurrence.position,move]
  have predecessor : after.predecessorPosition=r.position := by
    change run.next.frame.place (Position.translate (columnOrigin run.next.word.bits.length 0)
        (pos (-1) 1 0))=r.position
    rw [column,Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame,← frame,old,
        Tile.Construction.Tower.PredSeams.frame_shift_place]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate_apply,pos]
  have edge : nbr r.position zp=after.position := by
    change nbr r.position zp=run.next.frame.place after.localMove.1
    rw [afterMove,old,Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame,← frame,
        Tile.Construction.Tower.PredSeams.frame_shift_place]
    rw [← Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp r.frame.turn]
    change nbr (r.frame.place (pos (-1) 18 0)) (Tile.Construction.Family.OwnedFrame.turnJ
        r.frame.turn zp)=_
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
    congr 1
    funext axis
    fin_cases axis <;> simp [Position.translate_apply,nbr,Direction.step,zp,pos,
      AxisSign.coefficient,Pi.single_apply]
  have hand : r.source.handoff r.frame=some (.outgoing after.source.context after.frame) := by
    rw [source]
    rfl
  refine ⟨after,SourceGraph.handoff r after hand last rfl rfl,rfl,rfl,rfl,predecessor,edge,?_⟩
  change after.localMove.2=_
  rw [afterMove]
  have turn : run.next.frame.turn=r.frame.turn := by rw [frame]; rfl
  rw [turn,tail_next_parity,← idle_next_control run phase key]
  rfl

open Tile.Construction.Select.SeamLifts

theorem raw_tail_final_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (cont : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (source : r.source=.delayIdle run phase key)
    (last : r.index.val+1=(r.source.moves r.frame.turn).length) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  obtain ⟨pre,cut,index,previous⟩:=tail_final_cut run phase key cont r source last
  have notMore :
      ¬tailLastHead.val+1<(Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
      0).length := by
    simp only [tailLastHead,Tile.Construction.Passes.Delay.HeadGeometry.head_length]
    omega
  have direction : (raw.parent c).direction.opposite=zp := by
    have h:=tail_head_direction T c hc a ha parent r registered run phase key cont source pre
        tailLastHead cut index previous
    rw [(Tile.Construction.Passes.Delay.HeadGeometry.head_final_geometry tailLastHead notMore).2.1,
      Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp] at h
    exact h
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  change (history.placement c).position=nbr r.position (raw.parent c).direction.opposite at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
    (history.placement c).tile (raw.parent c).direction.opposite at positive
  rw [direction] at position positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  let g : Label:=.north run.mode (.lo run.parity.flip
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextState run.key) 3)
  have output : r.tile zp=some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      g r.frame.turn) := by
    change r.localMove.2 zp=_
    rw [tail_final_move run phase key cont r source last]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
    rw [show ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm zp=zp
        from by
      apply ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).injective
      rw [Equiv.apply_symm_apply,Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp]]
    rw [Tile.Construction.Passes.Delay.HeadConsumer.head_final_output run.mode run.parity run.key
        tailLastHead notMore]
    rfl
  have labelEq : label=Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g
      r.frame.turn :=
    Option.some.inj (face.symm.trans output)
  obtain ⟨after,graph,href,hpar,none,pred,edge,tile⟩:=
    tail_next_target run phase key cont r source (.birth (history.rank c)) last
  have child : (history.placement c).tile=after.tile := by
    have member:=Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨stock,recv⟩
    rw [labelEq] at member
    change
        (history.placement
        c).tile∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r.frame.turn))
          at member
    rw [star_lo3_fibre] at member
    exact (Finset.mem_singleton.mp member).trans tile.symm
  have incoming : after.inputFace=zm := tail_input_of_neighbor after zm
    (by rw [pred,← edge]; exact nbr_nbr_opposite _ _)
  refine ⟨after,⟨graph,hpar,pred.symm,?_,?_⟩,href,hpar,none,
    Prod.ext (position.trans edge) child⟩
  · rw [incoming,← edge]; exact nbr_nbr_opposite _ _
  · refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r.frame.turn,?_,
      ?_⟩
    · rw [incoming,← child,← labelEq]; exact recv
    · rw [incoming]; exact output

theorem prefix_count (run : DelayRun) :
    prefixLength run=Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState := by
  change (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece run.mode run.parity
      run.key _ _).length=_
  rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift,List.length_map]
  simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece,List.length_map,
      List.length_finRange,
    Tile.Construction.Passes.Delay.PrefixIndexed.count,DelayRun.key]

theorem prefix_lookup (run : DelayRun) (n : Nat) (hn : n<prefixLength run) :
    (idlePrefix run)[n]?=some (translateMove (prefixShift run)
      (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity run.finalState
          n)) := by
  have bound : n<Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState := by
      rwa [←prefix_count]
  change (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece run.mode run.parity
      run.key _ _)[n]?=_
  rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift,List.getElem?_map]
  have h : n<(Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece run.mode run.parity
      run.key 31 0).length := by
    simpa only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece,List.length_map,
        List.length_finRange,
      Tile.Construction.Passes.Delay.PrefixIndexed.count,DelayRun.key] using bound
  dsimp only [DelayRun.key] at h
  simp only [Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove,List.getElem?_eq_getElem h,
    Option.getD_some,Option.map_some,DelayRun.key,prefixShift]

theorem prefix_native_lookup (run : DelayRun) (n : Nat) (hn : n<prefixLength run) :
    (native run)[n]?=some (translateMove (prefixShift run)
      (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity run.finalState
          n)) := by
  rw [source_decomposition,List.append_assoc,List.append_assoc,
    List.getElem?_append_left (show n<(idlePrefix run).length from hn)]
  exact prefix_lookup run n hn

theorem prefix_local_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key)
        (hn : r.index.val<prefixLength run) :
    r.localMove=(Position.translate (prefixShift run)
      (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity run.finalState
          r.index.val).1,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity run.finalState
            r.index.val).2) := by
  have move:=source_move run phase key r source
  have lookup:=prefix_native_lookup run r.index.val hn
  have bound:=(sourceIndex run phase key r source).isLt
  change r.index.val<(native run).length at bound
  have eq:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  simpa only [sourceIndex,eq,translateMove] using move

theorem translated_nbr (v q : Position 3) (d : Direction 3) :
    nbr (Position.translate v q) d=Position.translate v (nbr q d) := by
  funext a
  simp only [nbr,Position.translate_apply]
  omega

theorem prefix_back (run : DelayRun) (phase : Nat)
    (key : (keyOf run.finalState)=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key)
    (i : Fin (Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState))
        (index : r.index.val=i.val) :
    nbr r.position (r.frame.direction (Tile.Construction.Passes.Delay.PrefixReceivers.prefixIncoming
        (keyOf run.finalState) i))=
      r.predecessorPosition := by
  have hn : r.index.val<prefixLength run:=by rw [index,prefix_count];exact i.isLt
  have move:=prefix_local_move run phase key r source hn
  have hat:=Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode run.parity
      run.finalState i
  have hlive : (keyOf run.finalState).live=true:=by rw[key];rfl
  have canonical : nbr (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity
      run.finalState i.val).1
      (Tile.Construction.Passes.Delay.PrefixReceivers.prefixIncoming (keyOf run.finalState) i)=
        if i.val=0 then pos 31 1 0 else
          (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove run.mode run.parity
              run.finalState (i.val-1)).1 := by
    by_cases zero : i.val=0
    · rw [if_pos zero]
      have h:=Tile.Construction.Passes.Delay.PrefixIndexed.predecessor_occupied run.mode run.parity
          run.finalState hlive i
      rw [hat]
      change nbr _ _=pos 31 1 0
      simpa only [Tile.Construction.Passes.Delay.PrefixIndexed.prefixOccupied,
        Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied,zero,Finset.range_zero,
            Finset.image_empty,
        Finset.union_empty,Finset.mem_singleton] using h
    · rw [if_neg zero]
      have previous:=Tile.Construction.Passes.Delay.PrefixIndexed.internal_geometry run.finalState
        ⟨i.val-1,by have:=i.isLt;omega⟩
            (by change i.val-1+1<Tile.Construction.Passes.Delay.PrefixIndexed.count
                    run.finalState;have :=i.isLt;omega)
      have same : (⟨i.val-1+1,by have:=i.isLt;omega⟩ : Fin
          (Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState))=i :=
        Fin.ext (by change i.val-1+1=i.val;omega)
      rw [same] at previous
      rw [hat,previous.2,←previous.1,nbr_nbr_opposite]
      exact (congrArg Prod.fst (Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode
          run.parity run.finalState ⟨i.val-1,by omega⟩)).symm
  rw [Occurrence.position,move,index]
  change nbr (r.frame.place (Position.translate (prefixShift run) _))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn _)=_
  rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translated_nbr,canonical]
  change r.frame.place _=r.frame.place r.predecessorLocal
  congr 1
  unfold Occurrence.predecessorLocal
  by_cases zero : i.val=0
  · rw [dif_pos (index.trans zero),if_pos zero,source]
    change Position.translate (prefixShift run) (pos 31 1 0)=
      Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 1 0)
    have nonempty:=r.nonemptyWord
    rw [source] at nonempty
    change run.word.bits≠[] at nonempty
    have positive:=List.length_pos_of_ne_nil nonempty
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)]
    funext a
    fin_cases a <;> simp [prefixShift,Position.translate_apply,pos] <;> omega
  · rw [dif_neg (by omega),if_neg zero]
    have nbound : r.index.val-1<prefixLength run := by omega
    have lookup:=prefix_native_lookup run (r.index.val-1) nbound
    have moves : r.source.moves r.frame.turn=(native run).map fun m=>
        (m.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2) := by
      rw [source];simp only [SourcePiece.moves,native,DelayRun.key,key];rfl
    simp only [moves,List.getElem_map]
    have bound : r.index.val-1<(native run).length:=by
        have:=(sourceIndex run phase key r source).isLt;change r.index.val<(native run).length
        at this;omega
    have eq:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
    rw [eq,index]
    rfl

theorem prefix_noninput (run : DelayRun) (phase : Nat)
    (key : (keyOf run.finalState)=.idle phase)
    (i : Fin (Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState)) (d : Direction 3)
        (g : Label)
    (face : (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile run.mode run.parity
        (keyOf run.finalState) 31 0 i) d=some g)
    (notInput : d≠Tile.Construction.Passes.Delay.PrefixReceivers.prefixIncoming
        (keyOf run.finalState) i) :
    d=Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing (keyOf run.finalState) i := by
  rcases Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases _ _ _ _ _ i d g face
      with
    incoming | ⟨more,out,label⟩ | ⟨last,final⟩
  · exact False.elim (notInput incoming.1)
  · simpa only [Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing,more,↓reduceDIte]
      using out
  · have final':=final
    have pf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal run.mode run.parity
        (keyOf run.finalState)=
        some (xm,.route run.mode run.parity (keyOf run.finalState) .tailFork) := by rw[key];rfl
    have final' : xm=d ∧ .route run.mode run.parity (keyOf run.finalState) .tailFork=g :=
      Prod.mk.inj (Option.some.inj (pf.symm.trans final))
    have hf : (keyOf run.finalState).final=false := by rw[key];rfl
    simpa only [Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing,last,↓reduceDIte,hf,
        Bool.false_eq_true,ite_false] using final'.1.symm

theorem fork_native_lookup (run : DelayRun) :
    (native run)[prefixLength run]?=some (pos (-1+32*(run.word.bits.length : Int)) 8 5,
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
          (keyOf run.finalState)) := by
  rw [source_decomposition,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (by rfl : (idlePrefix run).length≤prefixLength run)]
  simp only [prefixLength,Nat.sub_self,List.singleton_append,List.getElem?_cons_zero]
  rfl

theorem prefix_cont_lookup (run : DelayRun) (n : Nat) (hn : n≤prefixLength run) :
    (native run)[n]?=some (translateMove (prefixShift run)
      (Tile.Construction.Passes.Delay.ContinuingIndexed.sourceMove run.mode run.parity
          run.finalState n)) := by
  by_cases more : n<prefixLength run
  · rw [Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
      run.finalState n
      (by rwa [←prefix_count])]
    exact prefix_native_lookup run n more
  · have eq : n=prefixLength run:=by omega
    rw [eq,fork_native_lookup,prefix_count,
        Tile.Construction.Passes.Delay.ContinuingIndexed.source_fork]
    congr 1
    apply Prod.ext
    · funext a
      fin_cases a <;> simp [prefixShift,translateMove,
        Tile.Construction.Passes.Delay.ContinuingIndexed.forkMove,Position.translate_apply,
            pos] <;> ring
    · rfl

/-- Actual prefix contacts use the complete original whole-star receiver;
its assigned input is excluded by the actual predecessor cell. -/
theorem raw_idle_prefix_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : (keyOf run.finalState)=.idle phase)
    (source : r.source=.delayIdle run phase key) (inside : r.index.val<prefixLength run) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have cont:=idle_cont run phase key
  let i : Fin (Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState):=⟨r.index.val,by
      rwa [←prefix_count]⟩
  have move:=prefix_local_move run phase key r source inside
  have hat:=Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode run.parity
      run.finalState i
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn d:=
    (Equiv.apply_symm_apply _ _).symm
  change r.localMove.2 e=some label at face
  rw [move,show r.index.val=i.val from rfl,hat,he] at face
  simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
      Equiv.symm_apply_apply] at face
  obtain ⟨g,nativeFace,labelEq⟩:=Option.map_eq_some_iff.mp face
  have notInput : d≠Tile.Construction.Passes.Delay.PrefixReceivers.prefixIncoming
      (keyOf run.finalState) i := by
    intro eq
    have back:=prefix_back run phase key r source i rfl
    rw [←eq] at back
    apply fresh
    rw [position,he]
    change nbr r.position (r.frame.direction d)∈_
    rw [back]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.outgoing r : AuthSource code hcode hseed)
  have out:=prefix_noninput run phase key i d g nativeFace notInput
  have direction : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn
      (Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing (keyOf run.finalState)
          i):=he.trans (congrArg _ out)
  let next:=translateMove (prefixShift run)
    (Tile.Construction.Passes.Delay.ContinuingIndexed.sourceMove run.mode run.parity run.finalState
        (i.val+1))
  have lookup : (native run)[r.index.val+1]?=some next:=prefix_cont_lookup run _
      (by change r.index.val+1≤prefixLength run;omega)
  have edge : nbr r.position e=r.frame.place next.1 := by
    rw [Occurrence.position,move,direction]
    change nbr (r.frame.place (Position.translate (prefixShift run) _))
      (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn _) = _
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr,translated_nbr]
    congr 1
    dsimp only [next,translateMove]
    congr 1
    by_cases more : i.val+1<Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState
    · rw [Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
        run.finalState (i.val+1) more,
        show r.index.val=i.val from rfl,hat,
        Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode run.parity
            run.finalState ⟨i.val+1,more⟩]
      exact (Tile.Construction.Passes.Delay.PrefixIndexed.internal_geometry run.finalState i more).1
    · have last : i.val+1=Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState:=by
        have:=i.isLt;omega
      rw [show r.index.val=i.val from rfl,
        ←Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
            run.finalState i.val i.isLt,
        Tile.Construction.Passes.Delay.ContinuingIndexed.last_position run.mode run.parity
            run.finalState cont i last,
        last,Tile.Construction.Passes.Delay.ContinuingIndexed.source_fork,
        Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing, dif_neg more]
      simp only [show (keyOf run.finalState).final=false from by rw[key];rfl,Bool.false_eq_true,
          ite_false]
      change nbr (pos 32 8 5) xm=pos 31 8 5
      decide
  apply raw_tail_serial_node T c hc a ha parent r registered run phase key cont source e next
      rfl lookup edge
  refine ⟨label,?_,?_⟩
  · change r.localMove.2 e=some label
    rw [move,show r.index.val=i.val from rfl,hat,he]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply,nativeFace,Option.map_some]
    exact congrArg some labelEq
  · rcases Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases _ _ _ _ _ i d g
      nativeFace with
      input | ⟨more,output,eq⟩ | ⟨last,final⟩
    · exact False.elim (notInput input.1)
    · have
        nativeReceiver:=Tile.Construction.Passes.Delay.PrefixReceivers.delayFamily_prefixEdge_fibre
        run.mode run.parity run.finalState (by rw [show keyOf run.finalState=(keyOf run.finalState)
                                                from rfl,key];rfl)
        i more (Tile.Construction.Passes.Delay.PrefixIndexed.internal_geometry run.finalState i
            more).2
      ext t
      rw [direction,←Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
      have outputDir : Tile.Construction.Passes.Delay.PrefixReceivers.prefixOutgoing
          (keyOf run.finalState) i=d:=out.symm
      rw [outputDir]
      rw [←labelEq,←eq]
      have edgeEq : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge run.mode
          run.parity (keyOf run.finalState) i.val=
          edgeLabel run.mode run.parity phase i.val := by
              simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,key];done
      rw [edgeEq]
      change t∈Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre _
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
            (edgeLabel run.mode run.parity phase i.val) r.frame.turn)) ↔ _
      rw [star_idle_edge_fibre]
      have incoming : d.opposite=Tile.Construction.Passes.Delay.PrefixReceivers.prefixIncoming
          (keyOf run.finalState) ⟨i.val+1,more⟩:=by
        rw [out];exact (Tile.Construction.Passes.Delay.PrefixIndexed.internal_geometry
            run.finalState i more).2.symm
      have fibre:=nativeReceiver
      rw [edgeEq] at fibre
      rw [out]
      rw [fibre]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨u,rfl,rfl⟩
        dsimp only [next,translateMove]
        rw [Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
            run.finalState (i.val+1) more,
          Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode run.parity
              run.finalState ⟨i.val+1,more⟩]
      · intro ht
        refine ⟨_,rfl,?_⟩
        rw [ht]
        dsimp only [next,translateMove]
        rw [Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
            run.finalState (i.val+1) more,
          Tile.Construction.Passes.Delay.PrefixIndexed.sourceMove_at run.mode run.parity
              run.finalState ⟨i.val+1,more⟩]
    · have pf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal run.mode run.parity
        (keyOf run.finalState)=
          some (xm,.route run.mode run.parity (keyOf run.finalState) .tailFork) := by rw[key];rfl
      have final' : xm=d ∧ .route run.mode run.parity (keyOf run.finalState) .tailFork=g :=
        Prod.mk.inj (Option.some.inj (pf.symm.trans final))
      have lastCount : i.val+1=Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState:=by
          change ¬i.val+1<Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState
          at last;have:=i.isLt;omega
      rw [he,←Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite,←labelEq,
          ←final'.2,←final'.1]
      change Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre _
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
            (.route run.mode run.parity (keyOf run.finalState) .tailFork) r.frame.turn))=_
      rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
      change Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
          ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn xp)
        (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.tail run.mode run.parity (keyOf run.finalState)) r.frame.turn))=_
      rw [Tile.Construction.Passes.Delay.DepositRepairFibres.continuing_tail_fibre r.frame.turn
          run.mode run.parity run.finalState cont]
      dsimp only [next,translateMove]
      rw [lastCount,Tile.Construction.Passes.Delay.ContinuingIndexed.source_fork]
      rfl

theorem fork_move (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key)
    (index : r.index.val=prefixLength run) :
    r.localMove=(pos (-1+32*(run.word.bits.length : Int)) 8 5,
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
            run.key)) := by
  have move:=source_move run phase key r source
  have bound:=(sourceIndex run phase key r source).isLt
  change r.index.val<(native run).length at bound
  have lookup:=fork_native_lookup run
  rw [←index] at lookup
  have eq:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans lookup)
  simpa only [sourceIndex,eq,DelayRun.key] using move

theorem fork_back (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (r : Occurrence) (source : r.source=.delayIdle run phase key)
    (index : r.index.val=prefixLength run) :
    nbr r.position (r.frame.direction xp)=r.predecessorPosition := by
  have live : run.key.live=true:=by rw[key];rfl
  have positive : 0<prefixLength run := by
    rw [prefix_count]
    exact Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_pos 31 0 run.key live
  have previous:=prefix_native_lookup run (r.index.val-1) (by omega)
  have bound : r.index.val-1<(native run).length:=by
    have:=(sourceIndex run phase key r source).isLt
    change r.index.val<(native run).length at this
    omega
  have eq:=Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans previous)
  have moves : r.source.moves r.frame.turn=(native run).map fun m=>
      (m.1,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn m.2) := by
    rw [source];simp only [SourcePiece.moves,native,key];rfl
  have pred : r.predecessorLocal=Position.translate (prefixShift run) (pos 32 8 5) := by
    unfold Occurrence.predecessorLocal
    rw [dif_neg (by omega)]
    simp only [moves,List.getElem_map,eq,translateMove]
    congr 1
    have endeq : r.index.val-1+1=Tile.Construction.Passes.Delay.PrefixIndexed.count
        run.finalState := by rw [←prefix_count];omega
    have last:=Tile.Construction.Passes.Delay.ContinuingIndexed.last_position run.mode run.parity
        run.finalState
      (idle_cont run phase key) ⟨r.index.val-1,by rw [←prefix_count];omega⟩ endeq
    rw [Tile.Construction.Passes.Delay.ContinuingIndexed.source_prefix run.mode run.parity
        run.finalState _
      (by change r.index.val-1<Tile.Construction.Passes.Delay.PrefixIndexed.count run.finalState;rw
              [←prefix_count];omega)] at last
    exact last
  rw [Occurrence.position,fork_move run phase key r source index,Occurrence.predecessorPosition,
      pred]
  change nbr (r.frame.place _) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn xp)=_
  rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
  congr 1
  funext a
  fin_cases a <;> simp [prefixShift,nbr,Position.translate_apply,Direction.step,xp,pos,
    AxisSign.coefficient] <;> ring

theorem raw_idle_fork_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (source : r.source=.delayIdle run phase key) (index : r.index.val=prefixLength run) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have cont:=idle_cont run phase key
  have move:=fork_move run phase key r source index
  obtain ⟨position,stock,positive,fresh⟩:=Tile.Construction.Select.InteriorLift.birth_contact T c hc
      a ha parent
  rw [registered] at position positive fresh
  let e:=(raw.parent c).direction.opposite
  change (history.placement c).position=nbr r.position e at position
  change 0<bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  obtain ⟨label,face,recv⟩:=Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  change r.localMove.2 e=some label at face
  rw [move] at face
  simp only [Prod.snd] at face
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at face
  let d:=((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn).symm e
  have he : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn
      d:=(Equiv.apply_symm_apply _ _).symm
  have choices : d=xp ∨ d=zm ∨ d=zp := by
    change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode
        run.parity run.key d).map _=some label at face
    by_contra h
    have hp : d≠xp:=fun hp=>h (Or.inl hp)
    have hm : d≠zm:=fun hm=>h (Or.inr (Or.inl hm))
    have hz : d≠zp:=fun hz=>h (Or.inr (Or.inr hz))
    simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile,hp,hm,hz,
        ite_false,Option.map_none] at face
    cases face
  have nonempty : 0<run.word.bits.length := by
    have h:=r.nonemptyWord
    rw [source] at h
    exact List.length_pos_of_ne_nil h
  have direction : e=(Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn
      zm := by
    rcases choices with hp | hm | hz
    · have back:=fork_back run phase key r source index
      apply False.elim
      apply fresh
      rw [position,he,hp]
      change nbr r.position (r.frame.direction xp)∈_
      rw [back]
      exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
          (AuthSource.outgoing r : AuthSource code hcode hseed)
    · exact he.trans (congrArg _ hm)
    · let column : Fin run.word.bits.length:=⟨run.word.bits.length-1,by omega⟩
      have col:=Tile.Construction.Passes.Fup.Links.columnOrigin_eq (L:=run.word.bits.length)
          (c:=column.val) column.isLt
      have cap : nbr r.position e=r.frame.place
          (Position.translate (columnOrigin run.word.bits.length column.val) (pos 31 8 6)) := by
        rw [he,hz,Occurrence.position,move]
        change nbr (r.frame.place _) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn zp)=_
        rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
        congr 1
        rw [col]
        funext a
        fin_cases a <;> simp [nbr,Position.translate_apply,Direction.step,zp,pos,
          AxisSign.coefficient,column] <;> omega
      exact False.elim (tail_guide_not_birth T c hc a (hc ▸ ha) r registered run phase key cont
          source
        column (cap.symm.trans position.symm))
  let next:=translateMove (prefixShift run)
    (Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove run.mode run.parity run.finalState)
  have first := (Tile.Construction.Passes.Delay.ReturnParents.segments_head_chain
    (Tile.Construction.Passes.Delay.StationParents.delayFrameMap run.frame (pos 0 0 0)) run.mode
        run.parity run.finalState
    cont run.word.bits.length run.word.bits.length le_rfl).2
  rw [if_neg (by omega : run.word.bits.length≠0),show decide
      (run.word.bits.length=run.word.bits.length)=true by simp] at first
  rw [←Tile.Construction.Passes.Delay.ReturnParents.prefix_lower_full run.mode run.parity
      run.finalState run.word.bits.length nonempty] at first
  change (tailSegments run run.word.bits.length++tailHead run).head?=some next at first
  obtain ⟨rest,first⟩:=List.head?_eq_some_iff.mp first
  have split : native run=idlePrefix run++
      (pos (-1+32*(run.word.bits.length : Int)) 8 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode run.parity
            run.key)::next::rest := by
    rw [source_decomposition]
    simp only [List.append_assoc]
    rw [first]
    rfl
  have lookup : (native run)[r.index.val+1]?=some next := by
    rw [split,index,List.getElem?_append_right (by change prefixLength run≤prefixLength
                                                    run+1;omega)]
    simp only [prefixLength,Nat.add_sub_cancel_left,List.getElem?_cons_succ,List.getElem?_cons_zero]
  have edge : nbr r.position e=r.frame.place next.1 := by
    rw [direction,Occurrence.position,move]
    change nbr (r.frame.place _) (Tile.Construction.Family.OwnedFrame.turnJ r.frame.turn zm)=_
    rw [Tile.Construction.Return.KeyedReturnContact.place_nbr]
    congr 1
    funext a
    fin_cases a <;> simp [next,prefixShift,translateMove,
        Tile.Construction.Passes.Delay.ContinuingIndexed.lowerMove_position,
      Position.translate_apply,nbr,Direction.step,zm,pos,AxisSign.coefficient] <;> ring
  have nativeReceiver:=Tile.Construction.Passes.Delay.SegmentStarts.delayFamily_lowerStart_fibre
      run.mode run.parity run.finalState cont true
  have receiver : Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      ((Tile.Construction.Family.FrameAction.standard String).rotDir r.frame.turn zp)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.route run.mode run.parity run.key (.lowerStart true)) r.frame.turn))=
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn next.2} := by
    ext t
    rw [star_retained_fibre (.route run.mode run.parity run.key (.lowerStart true)) (by trivial)
      r.frame.turn zp t]
    change (∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre zp
      (some (.route run.mode run.parity (keyOf run.finalState) (.lowerStart true))),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r.frame.turn u=t) ↔ _
    rw [nativeReceiver]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨u,rfl,rfl⟩;rfl
    · intro h;exact ⟨_,rfl,h.symm⟩
  apply raw_tail_serial_node T c hc a ha parent r registered run phase key cont source e next
      rfl lookup edge
  refine ⟨Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (.route run.mode run.parity run.key (.lowerStart true)) r.frame.turn,?_,?_⟩
  · change r.localMove.2 e=_
    rw [move,direction]
    simp only [Prod.snd,Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face,
        Equiv.symm_apply_apply]
    change (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile run.mode
        run.parity run.key zm).map _=_
    simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile,
        show zm≠xp from by decide,if_neg,if_pos rfl,Option.map_some]
    rfl
  · rw [direction,←Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
    exact receiver

/-- Every ordinal of the original complete idle continuation, including
its prefix, fork and actual next-generation station handoff. -/
theorem raw_delay_idle_node (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (source : r.source=.delayIdle run phase key) :
    ∃after : Occurrence, SourceSuccessor r after ∧ after.ref=.birth (history.rank c) ∧
      after.parent=r.ref ∧ after.choice=none ∧
      ((history.placement c).position,(history.placement c).tile)=(after.position,after.tile) := by
  have cont:=idle_cont run phase key
  by_cases more : r.index.val+1<(r.source.moves r.frame.turn).length
  · by_cases inPrefix : r.index.val<prefixLength run
    · exact raw_idle_prefix_node T c hc a ha parent r registered run phase key source inPrefix
    · by_cases fork : r.index.val=prefixLength run
      · exact raw_idle_fork_node T c hc a ha parent r registered run phase key source fork
      · rcases tail_source_cut run phase key cont r source (by omega) with
          ⟨m,pre,n,hm,hn,cut,index,previous⟩ | ⟨pre,n,hn,cut,index,previous⟩
        · exact raw_tail_segment_node T c hc a ha parent r registered run phase key cont source
            m hm pre n hn cut index previous
        · have length : (tailHead run).length=51:=by
            simp only
                [tailHead,Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,
                List.length_map,List.length_finRange,
              Tile.Construction.Passes.Delay.HeadGeometry.head_length]
          have sourceLength:=congrArg (fun P : SourcePiece=>(P.moves r.frame.turn).length) source
          rw [source_length] at sourceLength
          have next : n+1<51 := by
            have h : r.index.val+1<(native run).length:=lt_of_lt_of_eq more sourceLength
            rw [cut,List.length_append,length,index] at h
            omega
          let i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints (-1)
              0).length:=⟨n,by
            rw [Tile.Construction.Passes.Delay.HeadGeometry.head_length];omega⟩
          exact raw_tail_head_internal_node T c hc a ha parent r registered run phase key cont
              source
            pre i next cut index previous
  · have last : r.index.val+1=(r.source.moves r.frame.turn).length:=by have:=r.index.isLt;omega
    exact raw_tail_final_node T c hc a ha parent r registered run phase key cont source last

/-- Complete original delayIdle parent registration. All input occupancy,
word/control coupling and full child tiles come from the original raw
history and strict earlier Tower. -/
theorem raw_delay_idle_admitted_proof (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c=N)
    (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c)
    (parent : (raw.parent c).atom.ref=.birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r)
    (run : DelayRun) (phase : Nat) (key : run.key=.idle phase)
    (source : r.source=.delayIdle run phase key) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,none,node⟩:=
    raw_delay_idle_node T c hc a ha parent r registered run phase key source
  have binding:=(prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (outgoing_none_bound after c href none) trivial ?_ ?_ ?_
  · change after.parent=.birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered];exact AuthSourceEdge.outgoing r after successor
  · intro d hd;cases hd

end

end Tile.Construction.Passes.Delay.IdleRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.IdleRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Select.SeamLifts in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {N : Nat} (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c=N) (a : history.NonseedOccurrence) (ha : history.rank a<history.rank c) (parent : (raw.parent c).atom.ref=.birth (history.rank a)) (r : Occurrence) (registered : (prevOf T c hc a ha).source=.outgoing r) (run : DelayRun) (phase : Nat) (key : run.key=.idle phase) (source : r.source=.delayIdle run phase key),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Passes.Delay.IdleRegistration.raw_delay_idle_admitted_proof
end
