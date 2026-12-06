-- Prove2me | solution 1 for Tile.Construction.Orientation.Closure.existsCertificate_of_open
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T05:40:42.941918+00:00
-- url     : https://prove2.me/submissions/59f176b0-5544-453b-b5aa-76a3a6c6cce0

import Theorems.hex_f2.hex_51.Thm_Tile_Construction_Prefix_EvenStationOwnership_star_owned
import Theorems.hex_6f.hex_da.Thm_Tile_Construction_Prefix_EvenDoubleReturnReceivers_ReturnDirections_ordinal_edge
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_fa.hex_61.Thm_Tile_Construction_Orientation_Prefixe_segment_input_nonblank
import Theorems.hex_42.hex_db.Thm_Tile_Construction_Orientation_OrientationCertificate_hin
import Theorems.hex_f6.hex_cb.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_lo3_fibre
import Theorems.hex_f7.hex_61.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_continuing_tail_fibre
import Theorems.hex_2e.hex_23.Thm_Tile_Construction_Orientation_Trv_case
import Theorems.hex_70.hex_e1.Thm_Tile_Construction_Prefix_EvenDoubleReturnReceivers_double_positive_contact
import Theorems.hex_e3.hex_5c.Thm_Tile_Construction_Prefix_EvenTailReceivers_fork_positive_contact
import Theorems.hex_29.hex_73.Thm_Tile_Construction_Prefix_EvenLoMarkerReceivers_marker_positive_contact
import Theorems.hex_70.hex_76.Thm_Tile_Construction_Prefix_EvenStoreReceivers_store_positive_contact
import Theorems.hex_3b.hex_7d.Thm_Tile_Construction_Prefix_EvenReaderReceivers_reader_positive_contact
import Theorems.hex_8b.hex_1e.Thm_Tile_Construction_Prefix_EvenTailReceivers_guide_positive_contact
import Theorems.hex_25.hex_09.Thm_Tile_Construction_Prefix_EvenLoMarkerReceivers_lo_positive_contact
import Theorems.hex_13.hex_21.Thm_Tile_Construction_Prefix_EvenDoubleReturnReceivers_return_output_receiver
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_87.hex_87.Thm_Tile_Construction_Orientation_Closure_oddsel_case
import Theorems.hex_ea.hex_61.Thm_Tile_Construction_Orientation_Closure_originGate_case
import Theorems.hex_ed.hex_18.Thm_Tile_Construction_Orientation_Closure_base_case
import Theorems.hex_41.hex_33.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_travel_gate_fibre
import Theorems.hex_65.hex_c8.Thm_Tile_Construction_Orientation_Closure_existsCertificate_of_sumCase
import Mathlib.Tactic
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
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Basic
import Init.Core
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
import Mathlib.Data.List.Infix
import Std.Data.String.ToNat
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Chain
import Init.Data.Char.Basic
import Init.Data.Option.Basic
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
import Lean.Elab.Tactic
import Mathlib.Computability.Primrec.List
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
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
import Init.Data.Ord.Basic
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
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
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
import Mathlib.Algebra.Star.Basic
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
import Mathlib.Data.List.Monad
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
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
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
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Multiset.Range
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.Internal.Linear
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.SDiff
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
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
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Size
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
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Init.Control.StateRef
import Init.Data.Ord.UInt
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.ST
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.TreeMap.Basic
import Mathlib.Data.Nat.Nth
import Init.Coe
import Init.Control.Reader
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.System.IOError
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem signedStep_injective (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint ab cd hab)⟩

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Prefix.Transition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.State

theorem trigger_iff (s : State) (b : Bool) :
    isTrigger s b = true ↔
      ∃ p : Prefix bodyWords, s = .body p ∧ p.1 = [false, false] ∧ b = false := by
  cases s <;> simp [isTrigger]

end Tile.Construction.Prefix.Transition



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

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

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

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup :=
  Tile.Geometry.Segments.pairSegments_nodup segments h

/-- The sixty-three guide roles and their fork are exactly the half-open source
segments after LO. This identity leaves the segment interpolator opaque. -/
theorem guide_source_segments :
    Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
      (guideCorners.zip guideCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  exact polyline_drop_one_eq_pairSegments guideCorners

/-- Twelve guide segment boxes are disjoint, including the final fork. -/
theorem guide_segments_apart :
    (guideCorners.zip guideCorners.tail).Pairwise SegmentApart := by decide

/-- The actual guide roles and final fork have no repeated position after LO. -/
theorem guidePoints_drop_one_nodup : (Tile.Construction.Prefix.Guide.guidePoints.drop 1).Nodup := by
  rw [guide_source_segments]
  exact pairSegments_nodup _ guide_segments_apart

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Prefix.PolylineAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PolylineAdjacency

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment)

/-- A unit grid step reverses its `toward` face at the receiver. -/
theorem toward_reverse_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward b a = e.opposite := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp [nbr,ptPos,pos,toward,Direction.opposite,Direction.step,
      Position.translate,AxisSign.coefficient,xp,xm,yp,ym,zp,zm] at hx hy hz ⊢ <;>
    split_ifs <;> simp_all [Direction.opposite,AxisSign.opposite] <;> omega

theorem toward_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward a b = e := by
  have hrev : nbr (ptPos b) e.opposite = ptPos a := by
    rw [← h]
    exact nbr_nbr_opposite _ _
  have hr := toward_reverse_of_nbr b a e.opposite hrev
  simpa only [Direction.opposite_opposite] using hr

/-- Consecutive interpolated cells in an x-directed source segment form one
grid edge, independent of its length. -/
theorem axisSegment_x_step (a b : Pt) (hx : b.1 ≠ a.1)
    (j : Nat) (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.1 - a.1 then xp else xm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdx : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
  have hplus : Matrix.vecHead (Pi.single (0 : Fin 3) (1 : Int)) =
      (1 : Int) := by decide
  have hminus : Matrix.vecHead (Pi.single (0 : Fin 3) (-1 : Int)) =
      (-1 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hdx,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,xp,xm] at hj ⊢
  split_ifs <;> simp_all [hplus,hminus,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The analogous uniform step for a y-directed source segment. -/
theorem axisSegment_y_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 ≠ a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.1 - a.2.1 then yp else ym) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdy : b.2.1 - a.2.1 ≠ 0 := sub_ne_zero.mpr hy
  have hplusX : Matrix.vecHead (Pi.single (1 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (1 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int))) = (1 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int))) = (-1 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hx,hdy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,yp,ym] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The final interpolation branch moves along z, including a zero-length
segment where the successor bound makes this statement vacuous. -/
theorem axisSegment_z_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 = a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.2 - a.2.2 then zp else zm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hplusX : Matrix.vecHead (Pi.single (2 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (2 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int)))) = (1 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int)))) = (-1 : Int) := by decide
  simp [axisSegment,hx,hy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,zp,zm] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- Every consecutive pair inside a source interpolated segment is a lattice
edge, and the receiving `toward` face is its reverse. -/
theorem axisSegment_indexed_step (a b : Pt) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    let q := (axisSegment a b)[j]'(by omega)
    let r := (axisSegment a b)[j+1]'hj
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hstep : ∃ e : Direction 3,
      nbr (ptPos ((axisSegment a b)[j]'(by omega))) e =
        ptPos ((axisSegment a b)[j+1]'hj) := by
    by_cases hx : b.1 = a.1
    · by_cases hy : b.2.1 = a.2.1
      · exact ⟨if 0 < b.2.2 - a.2.2 then zp else zm,
          axisSegment_z_step a b hx hy j hj⟩
      · exact ⟨if 0 < b.2.1 - a.2.1 then yp else ym,
          axisSegment_y_step a b hx hy j hj⟩
    · exact ⟨if 0 < b.1 - a.1 then xp else xm,
        axisSegment_x_step a b hx j hj⟩
  obtain ⟨e,he⟩ := hstep
  rw [toward_of_nbr _ _ e he]
  exact ⟨he,toward_reverse_of_nbr _ _ e he⟩

theorem Link.geometry {q r : Pt} (h : Link q r) :
    nbr (ptPos q) (toward q r) = ptPos r := by
  funext k
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

/-- An indexed edge equation gives the source list's recursive chain proof. -/
theorem chain_of_indexed (xs : List Pt)
    (h : ∀ j (hj : j + 1 < xs.length),
      Link (xs[j]'(by omega)) (xs[j+1]'hj)) : Chain xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest =>
      constructor
      · simpa [Link] using h 0 (by simp)
      · apply ih
        intro j hj
        have hh := h (j+1) (by simp at hj ⊢; omega)
        simpa using hh

theorem chain_indexed (xs : List Pt) (h : Chain xs)
    (j : Nat) (hj : j + 1 < xs.length) :
    Link (xs[j]'(by omega)) (xs[j+1]'hj) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases xs with
    | nil => simp at hj
    | cons b rest =>
      cases j with
      | zero => simpa using h.1
      | succ k =>
        have hk : k + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        simpa using ih h.2 k hk

theorem axisSegment_chain (a b : Pt) : Chain (axisSegment a b) := by
  apply chain_of_indexed
  intro j hj
  obtain ⟨hg,hf⟩ := axisSegment_indexed_step a b j hj
  exact ⟨congrFun hg 0,congrFun hg 1,congrFun hg 2,hf⟩

/-- Concatenating adjacent source chains preserves every internal edge. -/
theorem chain_append (xs ys : List Pt) (hx : Chain xs) (hy : Chain ys)
    (hb : ∀ q r, xs.getLast? = some q → ys.head? = some r → Link q r) :
    Chain (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b rest =>
        exact ⟨hb a b rfl rfl,hy⟩
    | cons b rest =>
      have hab : Link a b := hx.1
      have htail : Chain (b :: rest) := hx.2
      have hb' : ∀ q r, (b :: rest).getLast? = some q →
          ys.head? = some r → Link q r := by
        intro q r hq hr
        exact hb q r hq hr
      exact ⟨hab, ih htail hb'⟩

open Tile.Construction.Prefix.PathGeometry (firstStep)

theorem goodSegments_head {ab : Pt × Pt} {tail : List (Pt × Pt)}
    (h : GoodSegments (ab :: tail)) : GoodSegment ab := by
  cases tail with
  | nil => exact h
  | cons _ _ => exact h.1

/-- A waypoint list whose consecutive source segments meet at their corners
expands to a chain. This theorem is independent of the concrete Q6 paths. -/
theorem flatMap_axisSegment_chain (segs : List (Pt × Pt))
    (h : GoodSegments segs) :
    Chain (segs.flatMap (fun ab => axisSegment ab.1 ab.2)) := by
  induction segs with
  | nil => trivial
  | cons ab tail ih =>
    cases tail with
    | nil => simpa using axisSegment_chain ab.1 ab.2
    | cons cd rest =>
      have hab : GoodSegment ab := h.1
      have hjoin : ab.2 = cd.1 := h.2.1
      have htail : GoodSegments (cd :: rest) := h.2.2
      have hcd : GoodSegment cd := goodSegments_head htail
      change Chain (axisSegment ab.1 ab.2 ++
        (cd :: rest).flatMap (fun x => axisSegment x.1 x.2))
      apply chain_append _ _ (axisSegment_chain _ _) (ih htail)
      intro q r hq hr
      have hq' : q = ab.2 := by
        rw [hab.2.2] at hq
        cases hq
        rfl
      have hr' : r = firstStep cd.1 cd.2 := by
        simp only [List.flatMap_cons] at hr
        simp [hcd.1] at hr
        cases hr
        rfl
      subst q
      subst r
      rw [hjoin]
      exact hcd.2.1

end Tile.Construction.Prefix.PolylineAdjacency



end

-- source: Tile.Construction.Family.OwnedSpellInjChars
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | done => rfl
  | d0 p =>
      change "Q6SER.D0.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '0', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | d1 p =>
      change "Q6SER.D1.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '1', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | mark p =>
      change "Q6SER.MARK.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'M', 'A', 'R', 'K', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | a i saved p =>
      change "Q6SER.A." ++ toString (i.val + 1) ++ "." ++ bitSpell saved ++ ".p" ++
          bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'A', '.'] ++ natChars (i.val + 1) ++ ['.'] ++
          boolChars saved ++ ['.', 'p'] ++ bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitSpell_eq, bitsCode_eq]
      rfl
  | b i p =>
      change "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', '.'] ++ natChars (i.val + 1) ++ ['.', '0', '.', 'p'] ++
          bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitsCode_eq]
      rfl
  | body p =>
      change "Q6SER.BODY.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', 'O', 'D', 'Y', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | probe p =>
      change "Q6SER.P.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'P', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | ending p =>
      change "Q6SER.E.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'E', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | complete => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
station label. Symbolic: recursion on the `downDown` wrapper, constructor cases otherwise;
no label, state or index is enumerated. Each `change` exposes one branch of the recursive
`labelSpell` without generating its equation lemmas. -/
theorem labelSpell_eq : ∀ l : Label, labelSpell l = String.ofList (labelChars l)
  | .north g => northPortSpell_eq g
  | .downDown g => by
      change "z9-down[z9-down[" ++ labelSpell g ++ "]]" =
        String.ofList (['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'])
      rewrite [String.ofList_append, String.ofList_append, labelSpell_eq g]
      rfl
  | .entryRoute => by rfl
  | .guide p s port => guidePortSpell_eq p s port
  | .resetStart p key => by
      change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
          resetKeyChars key ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleIn p s b => by
      change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleOut p s b => by
      change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleEdge p s b i => by
      change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
          "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
          [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
          natChars i.val ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markIn p s => by
      change "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s GuidePort.entrance ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++
          guidePortChars p s GuidePort.entrance ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markEdge p s i => by
      change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s GuidePort.entrance ++ "," ++
          toString i ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
          guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteIn => by rfl
  | .backwriteEdge i => by
      change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++
          [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteResume => by rfl

end Tile.Construction.Family.OwnedSpellInjChars



end

-- source: Tile.Construction.Prefix.EvenStation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

open Tile.Construction.Prefix.Tail (markerPiece)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem double_source_size (s : State) (b : Bool) : (doublePiece s b).length = 28 := by
  simp [doublePiece]

end Tile.Construction.Prefix.EvenStation



end

-- source: Tile.Construction.Family.OwnedSpellInjFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

theorem free_of_all {a : List Char} (h : a.all fldB = true) : Free a :=
  fun c hc => List.all_eq_true.mp h c hc

theorem free_append {a b : List Char} (ha : Free a) (hb : Free b) : Free (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

theorem fld_of_digit {c : Char} (h : c.isDigit = true) : fldB c = true := by
  have h1 : c ≠ ',' := by rintro rfl; exact absurd h (by decide)
  have h2 : c ≠ ']' := by rintro rfl; exact absurd h (by decide)
  have h3 : c ≠ '@' := by rintro rfl; exact absurd h (by decide)
  simp [fldB, h1, h2, h3]

theorem digits_isDigit (n : Nat) : ∀ c ∈ natChars n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

theorem free_nat (n : Nat) : Free (natChars n) :=
  fun c hc => fld_of_digit (digits_isDigit n c hc)

theorem free_bool (b : Bool) : Free (boolChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_bits : ∀ w : List Bool, Free (bitsChars w)
  | [] => free_of_all (by decide)
  | false :: xs =>
      show Free (['0'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)
  | true :: xs =>
      show Free (['1'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)

/-- A source state name has no separator, bracket or `@`: literal stems, decimal counters
and bit words. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_bits _
      | exact free_nat _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

end Tile.Construction.Family.OwnedSpellInjFree



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : NorthEven g1)
    (h2 : NorthEven g2) : PureE (tile2 d1 (.north g1) d2 (.north g2)) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h
  · cases h; exact ⟨_, rfl, h1⟩
  · cases h; exact ⟨_, rfl, h2⟩

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- A pure tile is even. -/
theorem allEven_of_pure {t : PhysicalTile 3 Label} (ht : PureE t) : AllEven t := by
  intro e l h
  obtain ⟨g, rfl, hg⟩ := ht e l h
  exact hg

/-- The double `downlabel` wrapper of a raw north cell is even. -/
theorem allEven_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureE t) :
    AllEven (wrapNative s t) := by
  intro e l h
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := ht e x hx
    exact hg
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, hg⟩ := ht e l h
    exact hg

theorem raw_pure (s : State) (b : Bool) (role : Role) : PureE (rawTile false s b role) := by
  intro e l h
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl⟩

/-- The patched even reader away from the initial LU cell: no entry route. -/
theorem patched_even (s : State) (b : Bool) (role : Role)
    (hc : ¬ (s = State.head ∧ role = Role.lu)) : AllEven (readerTile false s b role) := by
  intro e l h
  unfold Tile.Construction.Prefix.PrefixStructuralReader.readerTile at h
  split_ifs at h with h1 h2 h3
  · exfalso
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h2
    exact hc h2.1
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := raw_pure s b role e x hx
    exact hg
  · obtain ⟨g, rfl, hg⟩ := raw_pure s b role e l h
    exact hg

/-- The direct even reader (native initial LU, patched elsewhere). -/
theorem reader_even (s : State) (b : Bool) (role : Role) :
    AllEven (Tile.Construction.Prefix.EvenStation.reader s b role) := by
  by_cases hc : s = State.head ∧ role = Role.lu
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_pos hc]
    exact allEven_of_pure (raw_pure s b role)
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_neg hc]
    exact patched_even s b role hc

theorem northRun_pure (s : State) (b : Bool) (i : Fin (northRunCount b (step s b).1)) :
    PureE (northRunTile false s b i) := by
  intro e l h
  simp only [northRunTile, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem rawStore_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ rawStorePiece false s b) : PureE t := by
  have hh : ∀ a ∈ rawStorePiece false s b, PureE a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | exact fun _ he => absurd he List.not_mem_nil
      | (intro i hi; exact northRun_pure s b i)
      | (intro e l hl
         try simp only [startTile, bridgeStartTile, northCornerTile,
           Bool.false_eq_true, ↓reduceIte, tile2] at hl
         split_ifs at hl <;> (((cases hl <;> exact ⟨_, rfl, rfl⟩))))
  exact hh (q, t) hm

theorem storeBridge_pure (s : State) (b : Bool) : PureE (storeBridge false s b).2 := by
  intro e l h
  simp only [storeBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureE t) : PureE (shiftedStoreTile false s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureE t0 := rawStore_pure s b q0 t0 h0
  dsimp only at hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact storeBridge_pure s b
    · rw [List.mem_singleton] at hm
      subst hm
      exact shiftedStoreTile_pure s b q0 ht0
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedStoreTile_pure s b q0 ht0

theorem nativeStore_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeStoreTile false s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem double_even (s : State) (b : Bool) :
    ∀ m ∈ Tile.Construction.Prefix.EvenStation.doublePiece s b, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : Tile.Construction.Prefix.EvenStation.doubleTile s b i e = some l := h
  unfold Tile.Construction.Prefix.EvenStation.doubleTile at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) : PureE (returnTile false s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    PureE (shiftedReturnTile false s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem returnBridge_pure (s : State) (b : Bool) : PureE (returnBridge false s b).2 := by
  intro e l h
  simp only [returnBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedReturnPiece, List.mem_flatMap] at hm
  obtain ⟨i, -, hm⟩ := hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact shiftedReturnTile_pure s b i
    · rw [List.mem_singleton] at hm
      subst hm
      exact returnBridge_pure s b
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedReturnTile_pure s b i

theorem nativeReturn_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeReturnTile false s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem loTail_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail false s b) : PureE t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals exact pure_tile2 (by exact rfl) (by exact rfl)

theorem nativeLo_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeLoTile false s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem marker_even (next : State) : ∀ m ∈ markerPiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile false next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem guide_even (next : State) : ∀ m ∈ guidePiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile false next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem firstGuide_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : AllEven t) : AllEven (firstGuideTile false s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem fork_even (s : State) (b : Bool) : AllEven (forkTile false s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem native_even (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b) : AllEven t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r, -, he⟩ := List.mem_map.mp h
    cases he
    exact reader_even s b r
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeStore_even s b q0 (shiftedStore_pure s b _ hm)
  · exact double_even s b _ (mem_ite_nil h)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeReturn_even s b q0 (shiftedReturn_pure s b _ hm)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeLo_even s b q0 (loTail_pure s b q0 t0 hm)

end Tile.Construction.Prefix.PrefixeTypedEven



end

-- source: Tile.Construction.Passes.Delay.SpellingFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellingFields

/-- Decimal rendering followed by a nondigit delimiter preserves both the
numeric field and its suffix, with no bound or finite check on the number. -/
theorem nat_field_inj (sep : Char) (hsep : sep.isDigit = false)
    (m n : Nat) (s t : String)
    (h : toString m ++ String.singleton sep ++ s =
      toString n ++ String.singleton sep ++ t) : m = n ∧ s = t := by
  obtain ⟨hnum,htail⟩ := string_separator_inj sep _ _ _ _
    (nat_separator_absent m sep hsep) (nat_separator_absent n sep hsep) h
  exact ⟨Nat.repr_injective hnum, htail⟩

end Tile.Construction.Passes.Delay.SpellingFields



end

-- source: Tile.Construction.Family.OwnedSpellInjFields
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

/-- **Field separation.** Two `P`-lists, each followed by a character outside `P`, that give
the same list are equal, and so are the remainders. -/
theorem sep_gen {P : Char → Prop} {d d' : Char} {r r' : List Char}
    (hd : ¬ P d) (hd' : ¬ P d') :
    ∀ a a' : List Char, (∀ c ∈ a, P c) → (∀ c ∈ a', P c) →
      a ++ d :: r = a' ++ d' :: r' → a = a' ∧ d :: r = d' :: r' := by
  intro a
  induction a with
  | nil =>
      intro a' _ ha' h
      cases a' with
      | nil => exact ⟨rfl, h⟩
      | cons c a' =>
          have h : d :: r = c :: (a' ++ d' :: r') := h
          have h1 : d = c := (List.cons.inj h).1
          subst h1
          exact absurd (ha' _ (List.mem_cons.mpr (Or.inl rfl))) hd
  | cons c a ih =>
      intro a' ha ha' h
      cases a' with
      | nil =>
          have h : c :: (a ++ d :: r) = d' :: r' := h
          have h1 : c = d' := (List.cons.inj h).1
          subst h1
          exact absurd (ha _ (List.mem_cons.mpr (Or.inl rfl))) hd'
      | cons c' a' =>
          have h : c :: (a ++ d :: r) = c' :: (a' ++ d' :: r') := h
          obtain ⟨h1, h2⟩ := List.cons.inj h
          obtain ⟨h3, h4⟩ := ih a' (fun x hx => ha x (List.mem_cons.mpr (Or.inr hx)))
            (fun x hx => ha' x (List.mem_cons.mpr (Or.inr hx))) h2
          exact ⟨by rw [h1, h3], h4⟩

/-- Separation of a delimiter-free field from a following `,` or `]`. -/
theorem field_sep {a a' : List Char} {d : Char} {r r' : List Char}
    (ha : Free a) (ha' : Free a') (hd : fldB d = false)
    (h : a ++ d :: r = a' ++ d :: r') : a = a' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => fldB c = true) (by simp [hd]) (by simp [hd])
    a a' ha ha' h
  exact ⟨h1, (List.cons.inj h2).2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := congrArg String.ofList h
  simpa using h'

theorem nat_sep {n n' : ℕ} {d : Char} {r r' : List Char} (hd : d.isDigit = false)
    (h : natChars n ++ d :: r = natChars n' ++ d :: r') : n = n' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => c.isDigit = true) (by simp [hd]) (by simp [hd])
    _ _ (digits_isDigit n) (digits_isDigit n') h
  exact ⟨toDigits_inj h1, (List.cons.inj h2).2⟩

theorem parity_sep {p p' : Parity} {d : Char} {r r' : List Char}
    (h : parityChars p ++ d :: r = parityChars p' ++ d :: r') : p = p' ∧ r = r' := by
  cases p <;> cases p'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show 'e' :: d :: r = 'o' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show 'o' :: d :: r = 'e' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem bool_sep {b b' : Bool} {d : Char} {r r' : List Char}
    (h : boolChars b ++ d :: r = boolChars b' ++ d :: r') : b = b' ∧ r = r' := by
  cases b <;> cases b'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show '0' :: d :: r = '1' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show '1' :: d :: r = '0' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem dir_inj {b b' : Bool} {r r' : List Char}
    (h : dirChars b ++ r = dirChars b' ++ r') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd (List.cons.inj (show 'i' :: 'n' :: r = 'o' :: 'u' :: 't' :: r' from h)).1
      (by decide)
  · exact absurd (List.cons.inj (show 'o' :: 'u' :: 't' :: r = 'i' :: 'n' :: r' from h)).1
      (by decide)
  · rfl

theorem bitsChars_inj : ∀ w w' : List Bool, bitsChars w = bitsChars w' → w = w'
  | [], [], _ => rfl
  | [], false :: ys, h => by
      have h : ([] : List Char) = '0' :: bitsChars ys := h
      cases h
  | [], true :: ys, h => by
      have h : ([] : List Char) = '1' :: bitsChars ys := h
      cases h
  | false :: xs, [], h => by
      have h : '0' :: bitsChars xs = ([] : List Char) := h
      cases h
  | true :: xs, [], h => by
      have h : '1' :: bitsChars xs = ([] : List Char) := h
      cases h
  | false :: xs, false :: ys, h => by
      have h : '0' :: bitsChars xs = '0' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | true :: xs, true :: ys, h => by
      have h : '1' :: bitsChars xs = '1' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | false :: xs, true :: ys, h =>
      absurd (List.cons.inj (show '0' :: bitsChars xs = '1' :: bitsChars ys from h)).1
        (by decide)
  | true :: xs, false :: ys, h =>
      absurd (List.cons.inj (show '1' :: bitsChars xs = '0' :: bitsChars ys from h)).1
        (by decide)

theorem nameKey_eq (s : State) : nameKey (nameChars s) = nameIdx s := by
  cases s <;> rfl

/-- **Source state names are injective.** -/
theorem name_inj {s s' : State} (h : nameChars s = nameChars s') : s = s' := by
  have hk := congrArg nameKey h
  rw [nameKey_eq, nameKey_eq] at hk
  cases s with
  | head =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | bad =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | done =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | d0 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.d0 (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | d1 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.d1 (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | mark p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.mark (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | a i saved p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i i' saved' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hi, h⟩ := nat_sep (by decide) h
      obtain ⟨hs, h⟩ := bool_sep h
      have hp := bitsChars_inj _ _ (List.cons.inj h).2
      obtain rfl : i = i' := Fin.ext (by omega)
      subst hs
      obtain rfl : p = p' := Subtype.ext hp
      rfl
  | b i p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i i' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hi, h⟩ := nat_sep (by decide) h
      simp only [List.cons.injEq, true_and] at h
      obtain rfl : i = i' := Fin.ext (by omega)
      exact congrArg (State.b i) (Subtype.ext (bitsChars_inj _ _ h))
  | body p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.body (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | probe p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.probe (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | ending p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.ending (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))

theorem name_sep {s s' : State} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : nameChars s ++ d :: r = nameChars s' ++ d :: r') : s = s' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := field_sep (free_name s) (free_name s') hd h
  exact ⟨name_inj h1, h2⟩

theorem state_sep {p p' : Parity} {s s' : State} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : stateChars p s ++ d :: r = stateChars p' s' ++ d :: r') :
    p = p' ∧ s = s' ∧ r = r' := by
  dsimp only [stateChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨hs, h⟩ := name_sep hd (List.cons.inj h).2
  exact ⟨hp, hs, h⟩

/-- A transition key followed by `,` determines the transition. -/
theorem transition_sep {tr tr' : Transition} {r r' : List Char}
    (h : transitionChars tr ++ ',' :: r = transitionChars tr' ++ ',' :: r') :
    tr = tr' ∧ r = r' := by
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨p', c', rb', wb', n'⟩ := tr'
  dsimp only [transitionChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨-, hc, h⟩ := state_sep (by decide) h
  obtain ⟨hr, h⟩ := bool_sep h
  obtain ⟨hw, h⟩ := bool_sep h
  obtain ⟨-, hn, hfin⟩ := state_sep (by decide) h
  subst hp hc hr hw hn
  exact ⟨rfl, hfin⟩

theorem storeKey_eq (e : StoreEdge) (r : List Char) :
    storeKey (storeEdgeChars e ++ r) = storeIdx e := by
  cases e <;> rfl

theorem storeEdge_sep {e e' : StoreEdge} {r r' : List Char}
    (h : storeEdgeChars e ++ r = storeEdgeChars e' ++ r') : e = e' ∧ r = r' := by
  have hk := congrArg storeKey h
  rw [storeKey_eq, storeKey_eq] at hk
  cases e <;> cases e' <;> simp [storeIdx] at hk <;>
    exact ⟨rfl, List.append_cancel_left h⟩

theorem resetKeyKey_eq (k : ResetKey) (r : List Char) :
    resetKeyKey (resetKeyChars k ++ r) = resetKeyIdx k := by
  cases k <;> rfl

theorem resetKey_sep {k k' : ResetKey} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : resetKeyChars k ++ d :: r = resetKeyChars k' ++ d :: r') : k = k' ∧ r = r' := by
  have hk := congrArg resetKeyKey h
  rw [resetKeyKey_eq, resetKeyKey_eq] at hk
  cases k with
  | complete =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | dormant s =>
      cases k' <;> simp [resetKeyIdx] at hk
      rename_i s'
      dsimp only [resetKeyChars] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hs, h⟩ := name_sep hd h
      exact ⟨congrArg ResetKey.dormant hs, h⟩

end Tile.Construction.Family.OwnedSpellInjFields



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

-- source: Tile.Construction.Family.OwnedSpellInjNorth
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjNorth

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

theorem northKey_eq (g : NorthPort) : northKey (northPortChars g) = northIdx g := by
  cases g <;> rfl

/-- **The north-port spelling is injective.** -/
theorem north_inj {g g' : NorthPort} (h : northPortChars g = northPortChars g') : g = g' := by
  have hk := congrArg northKey h
  rw [northKey_eq, northKey_eq] at hk
  cases g with
  | lo p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      subst hp hs hn
      rfl
  | ln p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      obtain rfl : n = n' := Fin.ext hn
      subst hp hs
      rfl
  | bi p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | cp p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | branch p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | q p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | d p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | sa p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | store tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := storeEdge_sep h
      subst ht he
      rfl
  | northPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | evenJog tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | evenDrop tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | oddRepair tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | returnPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | bridge tr number outgoing =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' number' outgoing'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨hn, h⟩ := nat_sep (by decide) h
      have ho := dir_inj h
      obtain rfl : number = number' := Fin.ext hn
      subst ht ho
      rfl

end Tile.Construction.Family.OwnedSpellInjNorth



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

attribute [local irreducible] stockG

end Tile.Construction.Passes.Lift.Lift1J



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

end Tile.Construction.Passes.Delay.PrefixAdjacency



end

-- source: Tile.Construction.Prefix.ProbeTailSealGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSealGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline axisSegment)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.PolylineAdjacency

open Tile.Construction.Prefix.ProbeTailRoutePt (cp)

open Tile.Construction.Prefix.SealLN (Phase points producer)

/-- The coordinate embedding retains every component of the source point. -/
theorem cp_injective : Function.Injective cp := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  simp only [cp, pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

/-- At three consecutive distinct cells of a unit grid chain, the middle
cell's backward and forward directions differ. No finite index check is used. -/
theorem chain_no_backtrack (xs : List Pt) (hn : xs.Nodup) (hc : Chain xs)
    (j : Nat) (hj : j + 2 < xs.length) :
    toward (xs[j+1]'(by omega)) (xs[j]'(by omega)) ≠
      toward (xs[j+1]'(by omega)) (xs[j+2]'hj) := by
  intro he
  have hleft := chain_indexed xs hc j (by omega)
  have hright := chain_indexed xs hc (j+1) (by omega)
  have hforward : nbr (cp (xs[j]'(by omega)))
      (toward (xs[j]'(by omega)) (xs[j+1]'(by omega))) = cp (xs[j+1]'(by omega)) :=
    hleft.geometry
  have hback : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j]'(by omega))) = cp (xs[j]'(by omega)) := by
    rw [hleft.2.2.2, ← hforward]
    exact nbr_nbr_opposite _ _
  have hnext : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j+2]'hj)) = cp (xs[j+2]'hj) :=
    hright.geometry
  rw [he] at hback
  have hp : (xs[j]'(by omega)) = xs[j+2]'hj :=
    cp_injective (hback.symm.trans hnext)
  have hi : j = j + 2 := hn.getElem_inj_iff.mp hp
  omega

end Tile.Construction.Prefix.ProbeTailSealGeometry



end

-- source: Tile.Construction.Passes.Delay.DepositRepairGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners cleanCorners)

open Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Delay.PrefixAdjacency

theorem corners_aligned (v : Int) (bit first final : Bool)
    (hf : final = true → bit = true ∧ first = false) :
    List.IsChain Aligned (corners v bit first final) := by
  cases final with
  | false => cases first <;>
      simp [corners, repairedExcursionCorners, excursionCorners, translate,
        List.isChain_cons_cons, Aligned] <;> omega
  | true => obtain ⟨rfl,rfl⟩ := hf rfl
            simp [corners, repairedExcursionCorners, excursionCorners, translate,
              List.isChain_cons_cons, Aligned]
            omega

theorem points_chain (ph : Nat) (bit first final : Bool)
    (hf : final = true → bit = true ∧ first = false) :
    List.IsChain Adjacent (points ph bit first final) := by
  rw [points, polyline_cleanCorners]
  exact polyline_chain _ (corners_aligned _ _ _ _ hf)

end Tile.Construction.Passes.Delay.DepositRepairGeometry



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.Prefix.OddContinuation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddContinuation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

theorem pt_of_pos_eq {q r : Tile.Construction.Prefix.NativeReturn.Pt}
    (h : pos q.1 q.2.1 q.2.2 = pos r.1 r.2.1 r.2.2) : q = r := by
  apply Prod.ext
  · simpa [pos] using congr_fun h 0
  · apply Prod.ext
    · simpa [pos] using congr_fun h 1
    · simpa [pos] using congr_fun h 2

/-- The source guide positions identify their indices, independent of the
first-role input patch. -/
theorem guide_position_injective (s : State) (b : Bool) :
    Function.Injective (fun i : Fin 63 => (guideCell s b i).1) := by
  intro i j he
  have hp : Tile.Construction.Prefix.Guide.thisPoint i =
      Tile.Construction.Prefix.Guide.thisPoint j :=
    pt_of_pos_eq he
  have hnodup := Tile.Construction.Prefix.PathGeometry.guidePoints_drop_one_nodup
  have hi : i.val < (Tile.Construction.Prefix.Guide.guidePoints.drop 1).length := by
    simp [Tile.Construction.Prefix.Guide.guide_length]
    omega
  have hj : j.val < (Tile.Construction.Prefix.Guide.guidePoints.drop 1).length := by
    simp [Tile.Construction.Prefix.Guide.guide_length]
    omega
  have hp' : (Tile.Construction.Prefix.Guide.guidePoints.drop 1)[i.val]'hi =
      (Tile.Construction.Prefix.Guide.guidePoints.drop 1)[j.val]'hj := by
    simpa only [List.getElem_drop, Tile.Construction.Prefix.Guide.thisPoint,
      Tile.Construction.Prefix.Guide.sourcePoint, Nat.add_comm] using hp
  exact Fin.ext (hnodup.getElem_inj_iff.mp hp')

end Tile.Construction.Prefix.OddContinuation



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ entsT p b w, inOK p b en = true ∧ ∀ e, FaceF (entsT p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem modeCode_injective : Function.Injective modeCode := by
  intro a b h; cases a <;> cases b <;> simp_all [modeCode]

theorem parityCode_injective : Function.Injective parityCode := by
  intro a b h; cases a <;> cases b <;> simp_all [parityCode]

theorem bitName_injective : Function.Injective bitName := by
  intro a b h; cases a <;> cases b <;> simp_all [bitName]

theorem modeCode_no (μ : Mode) (c : Char) (hD : c ≠ 'D') (hT : c ≠ 'T') :
    c ∉ (modeCode μ).toList := by cases μ <;> simp [modeCode,hD,hT]

theorem parityCode_no (p : Parity) (c : Char) (he : c ≠ 'e') (ho : c ≠ 'o') :
    c ∉ (parityCode p).toList := by cases p <;> simp [parityCode,he,ho]

theorem bitName_no (b : Bool) (c : Char) (h0 : c ≠ '0') (h1 : c ≠ '1') :
    c ∉ (bitName b).toList := by cases b <;> simp [bitName,h0,h1]

theorem fields_injective : Function.Injective fields := by
  intro a b h
  have hm0 (μ : Mode) : '|' ∉ (modeCode μ).toList := modeCode_no μ _ (by decide) (by decide)
  have hp0 (p : Parity) : '|' ∉ (parityCode p).toList := parityCode_no p _ (by decide) (by decide)
  have hb0 (x : Bool) : '|' ∉ (bitName x).toList := bitName_no x _ (by decide) (by decide)
  unfold fields at h
  obtain ⟨hm,h⟩ := string_separator_inj '|' _ _ _ _ (hm0 _) (hm0 _) h
  obtain ⟨hp,h⟩ := string_separator_inj '|' _ _ _ _ (hp0 _) (hp0 _) h
  obtain ⟨hph,h⟩ := nat_field_inj '|' (by decide) _ _ _ _ h
  obtain ⟨hb,h⟩ := string_separator_inj '|' _ _ _ _ (hb0 _) (hb0 _) h
  obtain ⟨hf,h⟩ := string_separator_inj '|' _ _ _ _ (hb0 _) (hb0 _) h
  obtain ⟨hz,hi⟩ := string_separator_inj '|' _ _ _ _ (hb0 _) (hb0 _) h
  have hm := modeCode_injective hm
  have hp := parityCode_injective hp
  have hb := bitName_injective hb
  have hf := bitName_injective hf
  have hz := bitName_injective hz
  have hi := Nat.repr_injective hi
  cases a; cases b; simp_all

theorem freshBase_injective : Function.Injective freshBase := by
  intro a b h
  apply fields_injective
  exact (String.append_right_inj (bangs ++ "DLYFIX|")).mp h

theorem freshBase_no_at (a : Fields) : '@' ∉ (freshBase a).toList := by
  have hm := modeCode_no a.mode '@' (by decide) (by decide)
  have hp := parityCode_no a.parity '@' (by decide) (by decide)
  have hb (b : Bool) := bitName_no b '@' (by decide) (by decide)
  have hn (n : Nat) := nat_separator_absent n '@' (by decide)
  simp [freshBase,bangs,fields,String.toList_append,String.toList_ofList,
    List.mem_replicate,hm,hp,hb]
  exact ⟨by simpa using hn a.phase, by simpa using hn a.edgeIndex⟩

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

/-- The first at-sign determines the normalized outer frame before any
tuple fields are parsed. This proof permits arbitrary decimal edge indices. -/
theorem render_no_at_injective (a b : String) (j k : Fin 4)
    (ha : '@' ∉ a.toList) (hb : '@' ∉ b.toList)
    (h : Tile.Construction.Family.F0DelayTagged.render (a,j) =
        Tile.Construction.Family.F0DelayTagged.render (b,k)) :
    a = b ∧ j = k := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨by simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h,
        Fin.ext (by omega)⟩
    · have he : a = b ++ "@F" ++ toString k.val := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply ha
      rw [he]
      simp [String.toList_append]
  · by_cases hk : k.val = 0
    · have he : a ++ "@F" ++ toString j.val = b := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply hb
      rw [← he]
      simp [String.toList_append]
    · have hlit : "@F" = String.singleton '@' ++ "F" := by decide
      have he0 : a ++ "@F" ++ toString j.val = b ++ "@F" ++ toString k.val := by
        simpa only [Tile.Construction.Family.F0DelayTagged.render,if_neg hj,if_neg hk] using h
      rw [hlit] at he0
      have he : a ++ String.singleton '@' ++ ("F" ++ toString j.val) =
          b ++ String.singleton '@' ++ ("F" ++ toString k.val) := by
        simpa only [String.append_assoc] using he0
      obtain ⟨hab,hjk⟩ := string_separator_inj '@' _ _ _ _ ha hb he
      refine ⟨hab,Fin.ext ?_⟩
      exact Nat.repr_injective ((String.append_right_inj "F").mp hjk)

/-- Equality of physical fresh labels reflects the complete tuple and frame. -/
theorem freshRendered_injective (a b : Fields) (j k : Fin 4)
    (h : freshRendered a j = freshRendered b k) : a = b ∧ j = k := by
  obtain ⟨hab,hjk⟩ := render_no_at_injective _ _ j k
    (freshBase_no_at a) (freshBase_no_at b) h
  exact ⟨freshBase_injective hab,hjk⟩

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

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

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem query_char_zero (q : Query) : (querySpell q).toList[0]? = some 'c' := by
  cases q <;>
    dsimp only [querySpell,Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem gate_char_zero (μ : Mode) (p : Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[0]? = some 'c' := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

end Tile.Construction.Passes.Delay.DepositCatalogForeign



end

-- source: Tile.Construction.Orientation.SelectOccurrence
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOccurrence

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

namespace Occurrence

variable {D : Data}

/-- The predecessor accessor has no default at a noninitial occurrence. -/
theorem previous_at (o : Occurrence D) (h : o.index ≠ 0) :
    (D.slots o.row.b o.row.bp)[o.index - 1]? = some o.previous := by
  have hi : o.index - 1 < (D.slots o.row.b o.row.bp).length := by
    have := o.index_lt
    omega
  simp only [previous, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem sourcePred_zero (o : Occurrence D) (h : o.index = 0) :
    o.sourcePred = zm := by
  simp only [sourcePred, h, if_pos]

end Occurrence

namespace EvenOccurrence

variable {k : Fin 4}

end EvenOccurrence

end Tile.Construction.Orientation.SelectOccurrence



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

/-- This does not assume that the queried old spelling occurs in stock.
It therefore also covers the empty dormant and final boundary queries. -/
theorem fresh_ne_query (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) (j r : Fin 4)
    (q : Query) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j ≠ framedQuery q r := by
  intro h
  have hh := freshRendered_first a j
  rw [framedQuery,render_eq_frame] at h
  rw [h,frame_char (querySpell q) r 0 'c' (query_char_zero q)] at hh
  contradiction

theorem fresh_ne_gate (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) (j r : Fin 4)
    (μ : Mode) (p : Parity) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j ≠
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p,r) := by
  intro h
  have hh := freshRendered_first a j
  rw [render_eq_frame] at h
  rw [h,frame_char (Tile.Construction.Family.F0DelayTagged.gateBase μ p) r 0 'c'
      (gate_char_zero μ p)] at hh
  contradiction

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem newPoints_congr (a b : Params) (hk : key a = key b) :
    newPoints a = newPoints b := by
  dsimp only [newPoints]
  rw [hk]

theorem point_congr (xs ys : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (hs : xs = ys)
    (i : Fin xs.length) (j : Fin ys.length) (hi : i.val = j.val) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.point xs i =
        Tile.Construction.Passes.Delay.StructuralRoutePrefix.point ys j := by
  subst ys
  obtain rfl := Fin.ext hi
  rfl

theorem prior_congr (xs ys : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (hs : xs = ys)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt) (i : Fin xs.length)
        (j : Fin ys.length)
    (hi : i.val = j.val) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior xs producer i =
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior ys producer j := by
  subst ys
  obtain rfl := Fin.ext hi
  rfl

theorem newInputFace_congr (a b : Params) (i : Fin (newPoints a).length)
    (j : Fin (newPoints b).length) (hk : key a = key b) (hi : i.val = j.val) :
    newInputFace a i = newInputFace b j := by
  exact congrArg₂ Tile.Construction.Passes.Fan.StructuralGuide.toward
    (point_congr _ _ (newPoints_congr a b hk) i j hi)
    (prior_congr _ _ (newPoints_congr a b hk) _ i j hi)

/-- Control witnesses are retained in Params, but physical value
congruence needs only the data actually printed in the fresh labels. -/
theorem newTaggedTile_congr (a b : Params)
    (ia : Fin (newPoints a).length) (ib : Fin (newPoints b).length)
    (hμ : a.1 = b.1) (hp : a.2.1 = b.2.1) (hk : key a = key b)
    (hi : ia.val = ib.val) : newTaggedTile a ia = newTaggedTile b ib := by
  have hpts := newPoints_congr a b hk
  have hlen := congrArg List.length hpts
  have hf (n : Nat) : fields a n = fields b n := by
    unfold fields
    rw [hμ,hp,hk]
  have ht (m n : Nat) (hmn : m = n) : freshTag a m = freshTag b n := by
    subst n
    exact congrArg (fun f => (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase f,
                                (0 : Fin 4))) (hf m)
  have hin : newInput a ia = newInput b ib := by
    unfold newInput
    rw [hi]
    split_ifs
    · rw [hμ,hp,hk]
    · exact ht _ _ rfl
  have hout : newOutput a ia = newOutput b ib := by
    have hh : ia.val+1 < (newPoints a).length ↔ ib.val+1 < (newPoints b).length := by
      rw [hi,hlen]
    unfold newOutput
    by_cases ha : ia.val+1 < (newPoints a).length
    · have hb := hh.mp ha
      rw [dif_pos ha,dif_pos hb]
      apply congrArg some
      apply Prod.ext
      · exact congrArg₂ Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point_congr _ _ hpts ia ib hi)
          (point_congr _ _ hpts ⟨ia.val+1,ha⟩ ⟨ib.val+1,hb⟩ (by dsimp; omega))
      · exact ht _ _ hi
    · have hb : ¬ ib.val+1 < (newPoints b).length := fun h => ha (hh.mpr h)
      rw [dif_neg ha,dif_neg hb,hμ,hp,hk]
  unfold newTaggedTile
  rw [newInputFace_congr a b ia ib hk hi,hin,hout]

theorem newTile_congr (a b : Params) (j : Fin 4)
    (ia : Fin (newPoints a).length) (ib : Fin (newPoints b).length)
    (hμ : a.1 = b.1) (hp : a.2.1 = b.2.1) (hk : key a = key b)
    (hi : ia.val = ib.val) : newTile a j ia = newTile b j ib := by
  exact congrArg (renderTile j) (newTaggedTile_congr a b ia ib hμ hp hk hi)

theorem fields_reflect (a b : Params) (m n : Nat)
    (h : fields a m = fields b n) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ key a = key b ∧ m = n := by
  obtain ⟨ph,bit,first,final,hka⟩ := key_deposit a
  obtain ⟨ph',bit',first',final',hkb⟩ := key_deposit b
  have hh : a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ ph = ph' ∧ bit = bit' ∧
      first = first' ∧ final = final' ∧ m = n := by
    simpa only [fields,hka,hkb,Tile.Construction.Passes.Delay.DepositRepairLabels.Fields.mk.injEq]
        using h
  obtain ⟨hμ,hp,rfl,rfl,rfl,rfl,hn⟩ := hh
  exact ⟨hμ,hp,hka.trans hkb.symm,hn⟩

theorem fresh_label_reflect (a b : Params) (m n : Nat) (j r : Fin 4)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a m) j =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields b n) r) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ key a = key b ∧ m = n ∧ j = r := by
  obtain ⟨hf,hj⟩ := Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_injective _ _ j
      r h
  obtain ⟨hμ,hp,hk,hn⟩ := fields_reflect a b m n hf
  exact ⟨hμ,hp,hk,hn,hj⟩

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

theorem internalOut_congr (a b : Params) (i : Fin (newPoints a).length)
    (j : Fin (newPoints b).length) (ha : i.val+1 < (newPoints a).length)
    (hb : j.val+1 < (newPoints b).length) (hk : key a = key b) (hi : i.val = j.val) :
    internalOut a i ha = internalOut b j hb := by
  exact congrArg₂ Tile.Construction.Passes.Fan.StructuralGuide.toward
    (point_congr _ _ (newPoints_congr a b hk) i j hi)
    (point_congr _ _ (newPoints_congr a b hk) ⟨i.val+1,ha⟩ ⟨j.val+1,hb⟩ (by dsimp; omega))

theorem newPoints_chain (a : Params) :
    List.IsChain Tile.Construction.Passes.Delay.PrefixAdjacency.Adjacent (newPoints a) := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [newPoints,hk]
  apply Tile.Construction.Passes.Delay.DepositRepairGeometry.points_chain
  exact (Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions a.2.2.val ph bit
      first final hk).2.2.2

/-- Adjacent source sites use opposite faces at the exact successor index. -/
theorem successor_input (a : Params) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newInputFace a ⟨i.val+1,hi⟩ = (internalOut a i hi).opposite := by
  have hadj := List.isChain_iff_getElem.mp (newPoints_chain a) i.val hi
  have h := (Tile.Construction.Passes.Delay.PrefixAdjacency.adjacent_geometry _ _ hadj).2
  simpa only [newInputFace,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,Fin.val_mk,
    show ¬ i.val+1 = 0 from by omega,if_false,Nat.add_sub_cancel,
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,internalOut] using h

theorem frame_opposite (j : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.FrameAction.standard String).rotDir j e.opposite =
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem newTile_fresh_input (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (hi : 0 < i.val) :
    newTile a j i ((Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i)) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1))
          j) := by
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply,newTaggedTile,serialPort,ite_true,newInput,
    show ¬ i.val = 0 from by omega,if_false,Option.map_some,render_freshTag]

theorem newTile_successor_input (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newTile a j ⟨i.val+1,hi⟩
      (((Tile.Construction.Family.FrameAction.standard String).rotDir j
          (internalOut a i hi)).opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val)
          j) := by
  have h := newTile_fresh_input a j ⟨i.val+1,hi⟩ (by dsimp; omega)
  rw [successor_input,frame_opposite] at h
  simpa only [Fin.val_mk,Nat.add_sub_cancel] using h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

theorem reset_boundary_ne_fresh (μ : Mode) (p : Parity) (k : DKey) (j r : Fin 4)
    (f : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p (.live k))
        j ≠
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f r := by
  rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset]
  exact (fresh_ne_query f r j (.reset μ p (.live k))).symm

/-- The real final handoff is either the retained tail query or the gate
with its embedded frame-one tag. Neither can be a fresh internal label. -/
theorem final_boundary_ne_fresh (a : Params) (j r : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (f : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f r := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [hk] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    exact (fresh_ne_query f r j (.tail a.1 a.2.1 (.deposit ph bit first false))).symm
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    exact (fresh_ne_gate f r ((1 : Fin 4)+j) a.1 (uniformLaunch a.2.1 ph)).symm

/-- A physical fresh match decodes exactly the printed tuple and source
frame, followed by either the preceding input or the current internal output. -/
theorem fresh_face_source (a b : Params) (n : Nat) (j r : Fin 4)
    (i : Fin (newPoints b).length) (e : Direction 3)
    (h : newTile b j i e = some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
        (fields a n) r)) :
    b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ key b = key a ∧ j = r ∧
      ((0 < i.val ∧ i.val-1 = n ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir
          j (newInputFace b i)) ∨
       (∃ hi : i.val+1 < (newPoints b).length,
         i.val = n ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
             (internalOut b i hi))) := by
  rcases newTile_face_source b j i e _ h with hreset | hprev | hnext | hfinal
  · exact False.elim ((reset_boundary_ne_fresh b.1 b.2.1 (key b) j r (fields a n)) hreset.2.2.symm)
  · obtain ⟨hμ,hp,hk,hn,hj⟩ := fresh_label_reflect b a (i.val-1) n j r hprev.2.2.symm
    exact ⟨hμ,hp,hk,hj,Or.inl ⟨hprev.1,hn,hprev.2.1⟩⟩
  · obtain ⟨hi,he,hg⟩ := hnext
    obtain ⟨hμ,hp,hk,hn,hj⟩ := fresh_label_reflect b a i.val n j r hg.symm
    exact ⟨hμ,hp,hk,hj,Or.inr ⟨hi,hn,he⟩⟩
  · obtain ⟨d,l,_,hf,_,hg⟩ := hfinal
    exact False.elim ((final_boundary_ne_fresh b j r d l hf (fields a n)) hg.symm)

/-- At the opposite physical face, the emitting-index alternative is
impossible. The remaining source witness yields the same physical successor. -/
theorem fresh_receiver_eq (a b : Params) (j r : Fin 4)
    (i : Fin (newPoints a).length) (hi : i.val+1 < (newPoints a).length)
    (k : Fin (newPoints b).length)
    (h : newTile b j k (((Tile.Construction.Family.FrameAction.standard String).rotDir r
        (internalOut a i hi)).opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) r)) :
    newTile b j k = newTile a r ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hj,hprev | hnext⟩ := fresh_face_source a b i.val j r k _ h
  · subst j
    apply newTile_congr b a r k ⟨i.val+1,hi⟩ hμ hp hk
    dsimp only
    omega
  · subst j
    obtain ⟨hb,hn,he⟩ := hnext
    have hd := internalOut_congr b a k i hb hi hk hn
    rw [hd] at he
    exact False.elim (Direction.opposite_ne_self _ he)

/-- The entire new physical stock has exactly the actual next tile at
an emitted internal fresh edge, for every normalized source frame. -/
theorem newFibre_internal (a : Params) (r : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newFibre (((Tile.Construction.Family.FrameAction.standard String).rotDir r
        (internalOut a i hi)).opposite)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) r)) =
      {newTile a r ⟨i.val+1,hi⟩} := by
  ext t
  rw [mem_newFibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨b,j,k,rfl⟩ := (mem_N_iff t).mp ht
    exact fresh_receiver_eq a b j r i hi k hface
  · intro ht
    subst t
    exact ⟨(mem_N_iff _).mpr ⟨a,r,⟨i.val+1,hi⟩,rfl⟩,newTile_successor_input a r i hi⟩

/-- The maximum-length namespace rule excludes every retained old type,
so fresh receiver fibres in the repaired inventory are exactly those of N. -/
theorem star_fresh_eq_new (f : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (r : Fin 4) (e : Direction 3) :
    starInventory.fibre e (some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f
        r)) =
      newFibre e (some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered f r)) := by
  ext t
  rw [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,mem_newFibre]
  constructor
  · rintro ⟨hold | hnew,hface⟩
    · have ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
        rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
        exact Finset.mem_union_right _ hold.1
      exact False.elim
          ((Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face f r t ht e
          _ hface) rfl)
    · exact ⟨hnew,hface⟩
  · rintro ⟨hnew,hface⟩
    exact ⟨Or.inr hnew,hface⟩

/-- The installed repaired inventory has the same exact fresh successor. -/
theorem star_internal_fibre (a : Params) (r : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    starInventory.fibre (((Tile.Construction.Family.FrameAction.standard String).rotDir r
        (internalOut a i hi)).opposite)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) r)) =
      {newTile a r ⟨i.val+1,hi⟩} := by
  rw [star_fresh_eq_new,newFibre_internal]

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph Tile.Construction.Orientation.SelectOccurrence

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

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

/-- The receiving face of an entry carries a label. -/
theorem in_some (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) : (strTile p s b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesT p b (written s b)).ent en hen).1
  simp only [strTile, relabel, h, Option.map_some, Option.isSome_some]

end Tile.Construction.Travel.TrvStationOrient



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

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute allShapesT inFace_some)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem recvR_of_inPort (r : Role) : recvR (inPort r) = .role r := by
  cases r with
  | tailRest i => rfl
  | tailFork => rfl
  | lower ph i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | west i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | middleFork => rfl
  | head i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega

theorem role_in (p : Parity) (k : Key) (r : Role) :
    roleTile p k r (inR r) = some (portSpell p k (inPort r)) := by
  have h := Tile.Construction.Passes.Out.BtermLiftJ.recv_face (inPort r)
  rw [recvR_of_inPort] at h
  simp only [roleTile, relabel, inR]
  change (sourceFaces r (inDir (inPort r))).map (portSpell p k) = _
  rw [show sourceFaces r (inDir (inPort r)) = some (inPort r) from h]
  rfl

theorem tail0_ym (p : Parity) (k : Key) :
    tail0Tile p k ym = some (Tile.Construction.Travel.TrvRoute.resetStart p k) := rfl

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Prefix.EvenStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationHeads

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- **The literal list is the generated list.**  The grammar side is normalised by rewriting:
the character lists are concatenated (`List.cons_append`) and each is read back as a string
literal (`String.reduceOfList`); the literal side is only unfolded.  Nothing is decided. -/
theorem restE_chars : restE = restC.map String.ofList := by
  simp only [restE, restC, portsC, rolesC, northC, bridgeC, stateHeadsC, initialsC, wrapC, auxC,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, String.reduceOfList]

theorem ln0E_chars : ln0E = String.ofList ln0C := by rfl

theorem doneE_chars : doneE = String.ofList doneC := by rfl

theorem heads_chars : heads = headsChars.map String.ofList := by
  rw [heads, restE_chars, ln0E_chars, doneE_chars, headsChars, List.map_cons, List.map_cons]

theorem headIn_of_charsAny {H : List (List Char)} {ℓ : String}
    (h : (H.any fun c => c.isPrefixOf ℓ.toList) = true) : HeadIn (H.map String.ofList) ℓ := by
  obtain ⟨c, hc, hpre⟩ := List.any_eq_true.mp h
  refine ⟨String.ofList c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  rw [String.toList_ofList]
  exact List.isPrefixOf_iff_prefix.mp hpre

/-- A label one of whose generated heads is found by evaluation lies under `heads`. -/
theorem evenNs_of_chars {ℓ : String} (h : (headsChars.any fun c => c.isPrefixOf ℓ.toList) = true) :
    EvenNs ℓ := by
  change HeadIn heads ℓ
  rw [heads_chars]
  exact headIn_of_charsAny h

theorem backwriteResume_found :
    (headsChars.any fun c =>
      c.isPrefixOf Tile.Construction.Prefix.EvenStation.backwriteResume.toList) = true := by
  decide +kernel

theorem backwriteEdge_found :
    (headsChars.any fun c => c.isPrefixOf "c43-r1-edge[Q6SER,backwrite,e,".toList) = true := by
  decide +kernel

theorem backwriteResume_ns : EvenNs Tile.Construction.Prefix.EvenStation.backwriteResume :=
  evenNs_of_chars backwriteResume_found

theorem backwriteEdge_ns (k : Nat) : EvenNs (Tile.Construction.Prefix.EvenStation.backwriteEdge
    k) := by
  dsimp only [Tile.Construction.Prefix.EvenStation.backwriteEdge]
  exact ((evenNs_of_chars backwriteEdge_found).append _).append _

end Tile.Construction.Prefix.EvenStationHeads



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

-- source: Tile.Construction.Orientation.Deposit
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Deposit

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositRepairContacts

open Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock starInventory E N
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Platform.Construction.simulator

/-- Normalize the parameter-key wrapper before rewriting the installed fibre
theorem. The underlying state and actual whole U* fibre are unchanged. -/
theorem tail_fibre (a : Params) (turn : Fin 4)
    (hc : Tile.Construction.Passes.Delay.West.continuing (key a) = true) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir turn xp)
      (some (framedQuery (.tail a.1 a.2.1 (key a)) turn)) =
      {dlyRenderedTile turn
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile a.1 a.2.1
            (key a))} := by
  simpa only [key] using
    continuing_tail_fibre turn a.1 a.2.1 a.2.2.val hc

/-- Every positive neighbour in the whole U* is either on the designated
input, or is an actual structural successor with the back-pointing input. -/
theorem positive_contact (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (hstock : tile ∈ starInventory.stock)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (newTile a turn i) tile e) :
    (e = input a turn i ∧ ∃ label : String,
      newTile a turn i (input a turn i) = some label ∧
      tile (input a turn i).opposite = some label) ∨
    ∃ child : Exit a turn i, tile = child.tile ∧ e.opposite = child.input := by
  obtain ⟨label,hsource,hother⟩ := positive_faces _ _ _ hpositive
  rcases newTile_face_source a turn i e label hsource with hzero | hprev | hnext | hlast
  · exact Or.inl ⟨hzero.2.1,label,by simpa only [input,← hzero.2.1] using hsource,
      by simpa only [input,← hzero.2.1] using hother⟩
  · exact Or.inl ⟨hprev.2.1,label,by simpa only [input,← hprev.2.1] using hsource,
      by simpa only [input,← hprev.2.1] using hother⟩
  · obtain ⟨hi,he,hlabel⟩ := hnext
    have hm : tile ∈ starInventory.fibre
        (((Tile.Construction.Family.FrameAction.standard String).rotDir turn
            (internalOut a i hi)).opposite)
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val)
            turn)) := by
      exact Tile.Construction.Family.Inventory.mem_fibre.mpr
          ⟨hstock,by simpa only [he,hlabel] using hother⟩
    rw [star_internal_fibre a turn i hi,Finset.mem_singleton] at hm
    refine Or.inr ⟨.internal hi,hm,?_⟩
    change e.opposite = input a turn ⟨i.val+1,hi⟩
    rw [he,input,successor_input,frame_opposite]
  · obtain ⟨d,l,hfinal,hf,he,hlabel⟩ := hlast
    obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
    rw [hk] at hf
    cases final with
    | false =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
      have hd : xm = d := congrArg Prod.fst (Option.some.inj hf)
      have hl : Tile.Construction.Passes.Delay.Core.Label.route a.1 a.2.1
          (.deposit ph bit first false) .tailFork = l :=
        congrArg Prod.snd (Option.some.inj hf)
      subst d
      subst l
      have hc : Tile.Construction.Passes.Delay.West.continuing (key a) = true := by
        simp only [hk,Tile.Construction.Passes.Delay.West.continuing]
      have hdir : e.opposite = (Tile.Construction.Family.FrameAction.standard String).rotDir turn
          xp := by
        calc
          e.opposite = ((Tile.Construction.Family.FrameAction.standard String).rotDir turn
              xm).opposite :=
            congrArg Direction.opposite he
          _ = (Tile.Construction.Family.FrameAction.standard String).rotDir turn xm.opposite :=
            (frame_opposite turn xm).symm
          _ = (Tile.Construction.Family.FrameAction.standard String).rotDir turn xp := rfl
      have hlabel' : label = framedQuery (.tail a.1 a.2.1 (key a)) turn := by
        simpa only [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail,hk,
          framedQuery,querySpell] using hlabel
      have hm : tile ∈ starInventory.fibre ((Tile.Construction.Family.FrameAction.standard
          String).rotDir turn xp)
          (some (framedQuery (.tail a.1 a.2.1 (key a)) turn)) := by
        exact Tile.Construction.Family.Inventory.mem_fibre.mpr
            ⟨hstock,by simpa only [hdir,hlabel'] using hother⟩
      rw [tail_fibre a turn hc,Finset.mem_singleton] at hm
      exact Or.inr ⟨.tail ph bit first hk hfinal,hm,hdir⟩
    | true =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
      have hd : zp = d := congrArg Prod.fst (Option.some.inj hf)
      have hl : Tile.Construction.Passes.Delay.Core.Label.gate a.1 (uniformLaunch a.2.1 ph) = l :=
        congrArg Prod.snd (Option.some.inj hf)
      subst d
      subst l
      have hdir : e.opposite = zm := by
        calc
          e.opposite = ((Tile.Construction.Family.FrameAction.standard String).rotDir turn
              zp).opposite :=
            congrArg Direction.opposite he
          _ = zp.opposite := congrArg Direction.opposite (frame_zp turn)
          _ = zm := rfl
      have hlabel' : label = Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase a.1 (uniformLaunch a.2.1 ph),
              (1 : Fin 4)+turn) := by
        simpa only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate] using hlabel
      have hm : tile ∈ starInventory.fibre zm (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase a.1 (uniformLaunch a.2.1 ph),
              (1 : Fin 4)+turn))) := by
        exact Tile.Construction.Family.Inventory.mem_fibre.mpr
            ⟨hstock,by simpa only [hdir,hlabel'] using hother⟩
      rw [travel_gate_fibre,Finset.mem_singleton] at hm
      exact Or.inr ⟨.travel ph bit first hk hfinal,hm,hdir⟩

end Tile.Construction.Orientation.Deposit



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

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem kchain_get : ∀ (l : List Slot), KChain l →
    ∀ (i : Nat) (h : i + 1 < l.length), KLink (l[i]'(by omega)) (l[i + 1]'h)
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | x :: y :: rest, hc, i, h => by
    have hc' : KLink x y ∧ KChain (y :: rest) := hc
    cases i with
    | zero => exact hc'.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact kchain_get (y :: rest) hc'.2 i (by simp only [List.length_cons] at h ⊢; omega)

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Family.OwnedSpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInj

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Family.OwnedSpellInjNorth

theorem guideKey_eq (p : Parity) (s : State) (port : GuidePort) :
    guideKey (guidePortChars p s port) = guideIdx port := by
  cases port <;> rfl

theorem guide_inj {p p' : Parity} {s s' : State} {port port' : GuidePort}
    (h : guidePortChars p s port = guidePortChars p' s' port') :
    p = p' ∧ s = s' ∧ port = port' := by
  have hk := congrArg guideKey h
  rw [guideKey_eq, guideKey_eq] at hk
  cases port with
  | entrance =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩
  | edge i =>
      cases port' <;> simp [guideIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact ⟨hp, hs, congrArg GuidePort.edge (Fin.ext hi)⟩
  | fork =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩

theorem labelKey_eq (l : Label) : labelKey (labelChars l) = labelIdx l := by
  cases l with
  | north g => cases g <;> rfl
  | guide p s port => cases port <;> rfl
  | _ => rfl

theorem labelIdx_of_eq {l l' : Label} (h : labelChars l = labelChars l') :
    labelIdx l = labelIdx l' := by
  have hk := congrArg labelKey h
  rwa [labelKey_eq, labelKey_eq] at hk

/-- **The character grammar of the station labels is injective.** -/
theorem labelChars_inj : ∀ l l' : Label, labelChars l = labelChars l' → l = l' := by
  intro l
  induction l with
  | north g =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      exact congrArg Label.north (north_inj (show northPortChars g = northPortChars g' from h))
  | downDown g ih =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      have h : ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'] =
          ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g' ++ [']', ']'] := h
      exact congrArg Label.downDown
        (ih g' (List.append_cancel_left (List.append_cancel_right h)))
  | entryRoute  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | guide p s port =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' port'
      obtain ⟨hp, hs, hq⟩ := guide_inj
        (show guidePortChars p s port = guidePortChars p' s' port' from h)
      subst hp hs hq
      rfl
  | resetStart p key =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' key'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hq, -⟩ := resetKey_sep (by decide) h
      subst hp hq
      rfl
  | doubleIn p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleOut p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleEdge p s b i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b' i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, h⟩ := bool_sep h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      obtain rfl : i = i' := Fin.ext hi
      subst hp hs hb
      rfl
  | markIn p s =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      subst hp hs
      rfl
  | markEdge p s i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) (List.cons.inj h).2
      subst hp hs hi
      rfl
  | backwriteIn  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | backwriteEdge i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact congrArg Label.backwriteEdge (Fin.ext hi)
  | backwriteResume  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl

/-- **The string spelling of the typed Q6SER station labels is injective.** -/
theorem labelSpell_injective : Function.Injective labelSpell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [labelSpell_eq l, labelSpell_eq l', String.toList_ofList, String.toList_ofList] at h2
  exact labelChars_inj l l' h2

end Tile.Construction.Family.OwnedSpellInj



end

-- source: Tile.Construction.Prefix.EvenRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

theorem cell_eq (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    cell s b k = (route s b)[k] := by
  unfold cell
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem spellMoves_nil : spellMoves [] = [] := rfl

theorem spellMoves_length (l : List (Position 3 × PhysicalTile 3 Label)) :
    (spellMoves l).length = l.length := List.length_map ..

/-- **Indexing law**: occurrence `segStart X + i` of the route is cell `i` of segment `X`. -/
theorem cell_seg (s : State) (b : Bool) (X : Seg) (i : ℕ) (hi : i < (seg s b X).length) :
    cell s b (segStart s b X + i) = (seg s b X)[i] := by
  unfold cell segStart
  rw [route_split s b X, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

theorem outDir_eq {s : State} {b : Bool} {k : ℕ} {d : Direction 3}
    (h : nbr (cell s b k).1 d = (cell s b (k + 1)).1) : outDir s b k = d := by
  unfold outDir
  rw [dif_pos ⟨d, h⟩]
  exact nbr_dir_inj ((Classical.choose_spec (⟨d, h⟩ : ∃ d, nbr (cell s b k).1 d =
    (cell s b (k + 1)).1)).trans h.symm)

theorem mem_family_iff (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ) (hj : j < (route s b).length),
      ((route s b)[j]).2 = x := by
  change x ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  constructor
  · rintro ⟨⟨⟨s, b⟩, j⟩, rfl⟩
    exact ⟨s, b, j.val, j.isLt, rfl⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨⟨⟨s, b⟩, ⟨j, hj⟩⟩, rfl⟩

theorem mem_family_iff_cell (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ), j < (route s b).length ∧
      (cell s b j).2 = x := by
  rw [mem_family_iff]
  constructor
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩

theorem cell_mem (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    (cell s b k).2 ∈ family.stock :=
  (mem_family_iff_cell _).mpr ⟨s, b, k, hk, rfl⟩

theorem spellTile_face (t : PhysicalTile 3 Label) (d : Direction 3) :
    spellTile t d = (t d).map evenSpell := rfl

/-- `evenSpell` is `labelSpell` except at the two even-private detour ports. -/
theorem evenSpell_cases (l : Label) :
    evenSpell l = labelSpell l ∨ (l = .backwriteIn ∧ evenSpell l = backwriteIn) ∨
      (l = .backwriteResume ∧ evenSpell l = backwriteResume) := by
  cases l <;> simp [evenSpell]

theorem backwriteIn_ofList : backwriteIn = String.ofList backwriteInC := rfl

theorem backwriteResume_ofList : backwriteResume = String.ofList backwriteResumeC := rfl

theorem chars_of_spell_eq (l : Label) (cs : List Char)
    (h : labelSpell l = String.ofList cs) : Tile.Construction.Family.OwnedSpellInjChars.labelChars
        l = cs := by
  have h2 := congrArg String.toList h
  rwa [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq, String.toList_ofList,
      String.toList_ofList] at h2

theorem idx_of_spell_eq (l : Label) (cs : List Char)
    (h : labelSpell l = String.ofList cs) :
    Tile.Construction.Family.OwnedSpellInj.labelIdx l =
        Tile.Construction.Family.OwnedSpellInj.labelKey cs := by
  rw [← Tile.Construction.Family.OwnedSpellInj.labelKey_eq, chars_of_spell_eq l cs h]

/-- No typed station label spells the even-private BACKWRITE entry. -/
theorem labelSpell_ne_backwriteIn (l : Label) : labelSpell l ≠ backwriteIn := by
  intro h
  rw [backwriteIn_ofList] at h
  have hk := idx_of_spell_eq l _ h
  have hv : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteInC = 10 := by decide
  rw [hv] at hk
  cases l <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk
  exact absurd (chars_of_spell_eq _ _ h) (by decide)

/-- No typed station label spells the even-private BACKWRITE resume. -/
theorem labelSpell_ne_backwriteResume (l : Label) : labelSpell l ≠ backwriteResume := by
  intro h
  rw [backwriteResume_ofList] at h
  have hk := idx_of_spell_eq l _ h
  have hv : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteResumeC = 12 := by decide
  rw [hv] at hk
  cases l <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk
  exact absurd (chars_of_spell_eq _ _ h) (by decide)

theorem backwriteIn_ne_resume : backwriteIn ≠ backwriteResume := by
  intro h
  rw [backwriteIn_ofList, backwriteResume_ofList] at h
  have h2 := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at h2
  exact absurd h2 (by decide)

/-- **The even spelling of typed station labels is injective.** -/
theorem evenSpell_injective : Function.Injective evenSpell := by
  intro l l' h
  rcases evenSpell_cases l with hl | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;>
    rcases evenSpell_cases l' with hl' | ⟨rfl, hl'⟩ | ⟨rfl, hl'⟩
  · exact Tile.Construction.Family.OwnedSpellInj.labelSpell_injective (hl.symm.trans (h.trans hl'))
  · exact absurd (hl.symm.trans (h.trans hl')) (labelSpell_ne_backwriteIn l)
  · exact absurd (hl.symm.trans (h.trans hl')) (labelSpell_ne_backwriteResume l)
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) (labelSpell_ne_backwriteIn l')
  · rfl
  · exact absurd (hl.symm.trans (h.trans hl')) backwriteIn_ne_resume
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) (labelSpell_ne_backwriteResume l')
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) backwriteIn_ne_resume
  · rfl

/-- A spelled typed tile carries the even spelling of `l` on `d` exactly when the typed
tile carries `l` there. -/
theorem spell_face_iff (t : PhysicalTile 3 Label) (d : Direction 3) (l : Label) :
    spellTile t d = some (evenSpell l) ↔ t d = some l := by
  rw [spellTile_face]
  constructor
  · intro h
    obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.mp h
    rw [hl', evenSpell_injective he]
  · intro h
    rw [h]
    rfl

theorem spellTile_blank (t : PhysicalTile 3 Label) (d : Direction 3) :
    spellTile t d = none ↔ t d = none := by
  rw [spellTile_face]
  simp

end Tile.Construction.Prefix.EvenRoute



end

-- source: Tile.Construction.Prefix.EvenReaderGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

/-- Exact original reader entry at every one of its eight ordinals. -/
theorem reader_cell (s : State) (b : Bool) (i : Fin 8) :
    cell s b i.val =
      (readerPos b (readerRoles[i.val]),
        Tile.Construction.Prefix.EvenStation.spellTile
          (Tile.Construction.Prefix.EvenStation.reader s b (readerRoles[i.val]))) := by
  have bound : i.val < (seg s b .reader).length := by
    simpa only [seg, spellMoves, List.length_map, readerRoles, List.length_cons,
      List.length_nil] using i.isLt
  have entry := cell_seg s b .reader i.val bound
  simpa only [segStart, before, List.length_nil, Nat.zero_add, seg, spellMoves,
    List.getElem_map] using entry

theorem source_ordinal (k : Edge) : ordinal k < 8 := by cases k <;> decide

/-- The source edge's current cell is the same full emitted reader move. -/
theorem reader_current (s : State) (b : Bool) (k : Edge) :
    cell s b (ordinal k) =
      (readerPos b (sourceRole k), Tile.Construction.Prefix.EvenStation.spellTile
        (Tile.Construction.Prefix.EvenStation.reader s b (sourceRole k))) := by
  have entry := reader_cell s b ⟨ordinal k, source_ordinal k⟩
  cases k <;> exact entry

end Tile.Construction.Prefix.EvenReaderGeometry



end

-- source: Tile.Construction.Prefix.EvenStoreStart
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreStart

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.Guide (guideTile guidePiece)

open Tile.Construction.Prefix.EvenStation (reader native evenSpell spellTile family doubleTile doublePiece detour detourTile detourPiece backwriteIn backwriteResume backwriteEdge)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling (labelSpell)

theorem rawStore_eq (s : State) (b : Bool) :
    rawStorePiece false s b = rawFront s b ++ rawRun s b ++ evenTerminal false s b := by
  simp [rawStorePiece,rawFront,rawRun,storeX,List.append_assoc]

theorem evenEdge_spell (n : Nat) : backwriteEdge n = String.ofList (evenEdgeChars n) := by
  change "c43-r1-edge[Q6SER,backwrite,e," ++ toString n ++ "]" =
    String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'e', ','] ++
      Tile.Construction.Family.OwnedSpellInjChars.natChars n ++ [']'])
  rewrite [String.ofList_append,String.ofList_append,
      Tile.Construction.Family.OwnedSpellInjChars.toString_eq]
  rfl

theorem evenEdge_key (n : Nat) : Tile.Construction.Family.OwnedSpellInj.labelKey (evenEdgeChars n) =
    11 := by
  rfl

theorem start_ne_shift_site (b : Bool) (z : Int) :
    pos 0 (sourceStartY b) 0 ≠ pos (storeX false) z 2 := by
  intro h
  have hz := congrArg (fun q : Position 3 => q 2) h
  change (0 : Int) = 2 at hz
  omega

theorem rawStore_prefix (s : State) (b : Bool) :
    ∃ rest, rawStorePiece false s b =
      (pos 0 (sourceStartY b) 0, startTile false s b) :: rest := by
  refine ⟨[(pos 0 (sourceStartY b) 1, bridgeStartTile false s b),
    (pos 0 (sourceStartY b) 2, northCornerTile false s b)] ++
      rawRun s b ++ evenTerminal false s b, ?_⟩
  exact rawStore_eq s b

theorem store_prefix (s : State) (b : Bool) :
    ∃ rest, seg s b .store =
      ((startCell s b).1, spellTile (startCell s b).2) :: rest := by
  obtain ⟨rawRest, hr⟩ := rawStore_prefix s b
  have shifted_prefix : ∃ rest, shiftedStorePiece false s b =
      (northShift (sourceStoreY (step s b).1) (pos 0 (sourceStartY b) 0),
        shiftedStoreTile false s b (pos 0 (sourceStartY b) 0)
          (startTile false s b)) :: rest := by
    dsimp only [shiftedStorePiece]
    rw [hr, List.flatMap_cons]
    dsimp only
    rw [if_neg (start_ne_shift_site b (sourceStoreY (step s b).1))]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ := shifted_prefix
  refine ⟨spellMoves (rest.map (fun (q, t) =>
    (q, nativeStoreTile false s b q t))), ?_⟩
  simp only [seg, spellMoves, hrest, List.map_cons, startCell]

theorem store_nonempty (s : State) (b : Bool) :
    0 < (seg s b .store).length := by
  obtain ⟨rest, hr⟩ := store_prefix s b
  rw [hr]
  exact Nat.zero_lt_succ _

theorem store_start_index (s : State) (b : Bool) :
    segStart s b .store = 8 := by
  simp [segStart, before, seg, spellMoves, readerRoles]

end Tile.Construction.Prefix.EvenStoreStart



end

-- source: Tile.Construction.Prefix.EvenStoreReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile)

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

theorem source_bounds (b w : Bool) :
    12 ≤ northRunCount b w ∧
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w ∧
    sourceStartY b < sourceStoreY w - 1 := by
  cases b <;> cases w <;> decide

theorem pos_eq_iff (x y z x' y' z' : Int) :
    pos x y z = pos x' y' z' ↔ x=x' ∧ y=y' ∧ z=z' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0,
      by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem northShift_pos (y x a z : Int) :
    northShift y (pos x a z) = pos x (a + if y≤a then 1 else 0) z := rfl

theorem wrap_pair (s : State) (d e : Direction 3) (l m : Label) :
    wrapNative s (tile2 d l e m) = tile2 d (wrapped s l) e (wrapped s m) := by
  funext f
  cases h : hasTail s <;> by_cases hd : f=d <;> by_cases he : f=e <;>
    simp [wrapNative,wrapped,h,tile2,hd,he] <;> split_ifs <;> rfl

theorem native_away (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hq : q ≠ storeSite s b) : nativeStoreTile false s b q t = wrapNative s t := by
  funext e
  simp [nativeStoreTile,hq]

theorem native_flatMap (s : State) (b : Bool) :
    (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t)) =
      (rawStorePiece false s b).flatMap (liftRaw s b) := by
  have generic {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ) :
      (l.flatMap f).map g = l.flatMap (fun a => (f a).map g) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons,List.map_append,ih]
  rw [shiftedStorePiece,generic]
  apply congrArg (fun f => (rawStorePiece false s b).flatMap f)
  funext a
  rcases a with ⟨q,t⟩
  simp only [liftRaw,storeX,Bool.false_eq_true,if_false,height]
  by_cases hq : q=pos 0 (sourceStoreY (step s b).1) 2 <;>
    simp only [hq,if_true,if_false,List.map_cons,List.map_nil]

theorem lift_front (s : State) (b : Bool) :
    (Tile.Construction.Prefix.EvenStoreStart.rawFront s b).flatMap (liftRaw s b) =
      [move s b .start,move s b .up,move s b .corner] := by
  have h := source_bounds b (step s b).1
  have low : ¬ height s b ≤ sourceStartY b := by dsimp [height]; omega
  have ne : sourceStartY b ≠ height s b := by dsimp [height]; omega
  have ne' : sourceStartY b ≠ height s b-1 := by dsimp [height]; omega
  have patched (z : Int) (t : PhysicalTile 3 Label) :
      shiftedStoreTile false s b (pos 0 (sourceStartY b) z) t = t := by
    funext e
    simp [shiftedStoreTile,storeX,pos_eq_iff,ne,ne']
  have native (z : Int) (t : PhysicalTile 3 Label) :
      nativeStoreTile false s b (pos 0 (sourceStartY b) z) t = wrapNative s t := by
    apply native_away
    simp [storeSite,pos_eq_iff]
  simp only [Tile.Construction.Prefix.EvenStoreStart.rawFront,List.flatMap_cons,List.flatMap_nil,
    liftRaw,northShift_pos,if_neg low,add_zero,patched,native,
    show ¬pos 0 (sourceStartY b) 0=pos 0 (height s b) 2 by simp [pos_eq_iff],
    show ¬pos 0 (sourceStartY b) 1=pos 0 (height s b) 2 by simp [pos_eq_iff],
    show ¬pos 0 (sourceStartY b) 2=pos 0 (height s b) 2 by simp [pos_eq_iff,ne],
    if_false,List.singleton_append,List.cons_append,List.nil_append]
  simp only [startTile,Bool.false_eq_true,if_false,bridgeStartTile,northCornerTile,
    wrap_pair,move,position,tile,input,output,inputPort,query]

theorem lift_run (s : State) (b : Bool) (j : Fin (count s b)) :
    liftRaw s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2,northRunTile false s b j) =
      [move s b (.run j.val)] := by
  have h := source_bounds b (step s b).1
  have low : sourceStartY b+1+(j.val:Int) < height s b := by
    have hj := j.isLt
    dsimp [height,count] at *
    omega
  have below : sourceStartY b+1+(j.val:Int)=height s b-1 ↔ j.val+1=count s b := by
    dsimp [height,count] at *
    omega
  have shift : northShift (height s b) (pos 0 (sourceStartY b+1+(j.val:Int)) 2) =
      pos 0 (sourceStartY b+1+(j.val:Int)) 2 := by
    simp [northShift_pos,not_le_of_gt low]
  have native (t : PhysicalTile 3 Label) :
      nativeStoreTile false s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2) t =
        wrapNative s t := by
    apply native_away
    simp [storeSite,pos_eq_iff]
  have shiftTile :
      shiftedStoreTile false s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2)
        (northRunTile false s b j) =
      tile2 ym (.north (.northPath (trans s b) j.val)) yp
        (if j.val+1<count s b then .north (.northPath (trans s b) (j.val+1))
          else .north (.bridge (trans s b) 0 false)) := by
    funext e
    by_cases hj : j.val+1<count s b
    · have hn : j.val+1≠count s b := by omega
      simp [shiftedStoreTile,storeX,pos_eq_iff,below,ne_of_lt low,hn,
        northRunTile,tile2,hj]
    · have heq : j.val+1=count s b := by have := j.isLt; omega
      by_cases he : e=yp
      · subst e
        simp [shiftedStoreTile,storeX,pos_eq_iff,below,heq,tile2,hj,yp,ym]
      · simp [shiftedStoreTile,storeX,pos_eq_iff,below,ne_of_lt low,he,
          northRunTile,tile2,hj]
  simp only [liftRaw,shift,shiftTile,native,
    show ¬pos 0 (sourceStartY b+1+(j.val:Int)) 2=pos 0 (height s b) 2 by
      simp [pos_eq_iff,ne_of_lt low],if_false]
  rw [wrap_pair]
  by_cases hj : j.val+1<count s b <;>
    simp [move,position,tile,input,output,inputPort,query,hj]

theorem lift_terminal (s : State) (b : Bool) :
    (evenTerminal false s b).flatMap (liftRaw s b) =
      [move s b .bridge,move s b .turn,move s b .jog,
       move s b .dropTop,move s b .drop,move s b .last] := by
  have shift (x z : Int) : northShift (height s b) (pos x (height s b) z) =
      pos x (height s b+1) z := by simp [northShift_pos]
  have away (x z : Int) (t : PhysicalTile 3 Label)
      (h : ¬(x=2 ∧ z=0)) :
      nativeStoreTile false s b (pos x (height s b+1) z) t=wrapNative s t := by
    apply native_away
    simpa [storeSite,pos_eq_iff] using h
  have bridgeNative : nativeStoreTile false s b (storeBridge false s b).1
      (storeBridge false s b).2=wrapNative s (storeBridge false s b).2 := by
    apply native_away
    simp [storeBridge,storeSite,storeX,pos_eq_iff]
  have shiftTile (x z : Int) (t : PhysicalTile 3 Label) :
      shiftedStoreTile false s b (pos x (height s b) z) t =
        fun e => if x=0 ∧ z=2 ∧ e=ym then
          some (.north (.bridge (trans s b) 0 true)) else t e := by
    funext e
    have hy : height s b≠height s b-1 := by omega
    simp [shiftedStoreTile,storeX,pos_eq_iff,hy,and_assoc,trans]
  have lastNative :
      nativeStoreTile false s b (pos 2 (height s b+1) 0)
        (tile2 zp (.north (.evenDrop (trans s b) 1)) xp
          (.north (.returnPath (trans s b) 0))) = tile s b .last := by
    funext e
    cases ht : hasTail s <;> by_cases hz : e=zp <;> by_cases hx : e=xp <;>
      by_cases hm : e=zm <;>
      simp_all [nativeStoreTile,storeSite,wrapNative,wrapped,tile,tile2,
        input,output,inputPort,query,ht,xp,zp,zm]
  simp only [evenTerminal,List.flatMap_cons,List.flatMap_nil,liftRaw,shift,
    shiftTile,storeX,bridgeNative]
  simp only [pos_eq_iff]
  simp only [show (0:Int)≠2 by decide,show (1:Int)≠0 by decide,
    show (1:Int)≠2 by decide,show (2:Int)≠0 by decide,
    and_self,true_and,and_true,false_and,and_false,if_true,if_false,
    List.cons_append,List.nil_append]
  have no00 : ¬((0:Int)=2 ∧ (2:Int)=0) := by decide
  have no12 : ¬((1:Int)=2 ∧ (2:Int)=0) := by decide
  have no22 : ¬((2:Int)=2 ∧ (2:Int)=0) := by decide
  have no21 : ¬((2:Int)=2 ∧ (1:Int)=0) := by decide
  have away02 := fun t => away 0 2 t no00
  have away12 := fun t => away 1 2 t no12
  have away22 := fun t => away 2 2 t no22
  have away21 := fun t => away 2 1 t no21
  simp only [away02,away12,away22,away21]
  have first : (fun e => if e=ym then some (.north (.bridge (trans s b) 0 true))
      else tile2 ym (.north (.northPath (trans s b) (count s b))) xp
        (.north (.evenJog (trans s b) 0)) e) =
      tile2 ym (.north (.bridge (trans s b) 0 true)) xp
        (.north (.evenJog (trans s b) 0)) := by
    funext e; simp only [tile2]; split_ifs <;> rfl
  rw [first,lastNative]
  simp [storeBridge,wrap_pair,move,position,tile,input,output,inputPort,query,storeX]

theorem store_source (s : State) (b : Bool) :
    (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t)) = (roles s b).map (move s b) := by
  rw [native_flatMap,Tile.Construction.Prefix.EvenStoreStart.rawStore_eq]
  simp only [List.flatMap_append,lift_front,lift_terminal]
  have run : (Tile.Construction.Prefix.EvenStoreStart.rawRun s b).flatMap (liftRaw s b) =
      (List.finRange (count s b)).map (fun j => move s b (.run j.val)) := by
    change ((List.finRange (count s b)).map _).flatMap _ = _
    rw [List.flatMap_map]
    have hf : (fun j : Fin (count s b) => liftRaw s b
        (pos 0 (sourceStartY b+1+(j.val:Int)) 2,northRunTile false s b j)) =
        fun j => [move s b (.run j.val)] := by funext j; exact lift_run s b j
    rw [hf]
    have singleton_map {α β : Type} (l : List α) (f : α → β) :
        (l.flatMap fun x => [f x]) = l.map f := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons,List.map_cons,List.singleton_append,ih]
    exact singleton_map _ _
  rw [run]
  simp [roles,List.map_append,List.map_map]

theorem returnFirst_position (s : State) (b : Bool) :
    (returnFirst s b).1=pos 3 (height s b+1) 0 := by
  cases hw : (step s b).1 <;>
    simp [returnFirst,returnPoint,returnPoints,evenReturnPoints,hw,height,sourceStoreY,
      northShift_pos]

theorem finRange_map_prefix {α : Type} (n : Nat) (hn : 0<n) (f : Fin n → α) :
    ∃ rest, (List.finRange n).map f=f ⟨0,hn⟩::rest := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ,List.map_cons]
    exact ⟨_,rfl⟩

theorem finRange_flatMap_prefix {α : Type} (n : Nat) (hn : 0<n)
    (f : Fin n → List α) (a : α) (l : List α) (hf : f ⟨0,hn⟩=a::l) :
    ∃ rest, (List.finRange n).flatMap f=a::rest := by
  cases n with
  | zero => omega
  | succ n =>
    have hz : (0 : Fin (n+1))=⟨0,hn⟩ := Fin.ext (by simp)
    have hf0 : f (0 : Fin (n+1))=a::l := (congrArg f hz).trans hf
    rw [List.finRange_succ,List.flatMap_cons,hf0]
    exact ⟨_,rfl⟩

theorem double_prefix (s : State) (b : Bool) :
    ∃ rest, Tile.Construction.Prefix.EvenStation.doublePiece s b=doubleFirst s b::rest := by
  let f : Fin 28 → PhysicalMove 3 Label := fun i =>
    let pt := Tile.Construction.Prefix.EvenStation.doublePoint (height s b+1) i
    (pos pt.1 pt.2.1 pt.2.2,Tile.Construction.Prefix.EvenStation.doubleTile s b i)
  have h := finRange_map_prefix 28 (by decide) f
  have hz : (⟨0, by decide⟩ : Fin 28) = 0 := Fin.ext (by simp)
  rw [hz] at h
  simpa only [Tile.Construction.Prefix.EvenStation.doublePiece,doubleFirst,height,f] using h

theorem return_prefix (s : State) (b : Bool) :
    ∃ rest, (shiftedReturnPiece false s b).map (fun (q,t) =>
      (q,nativeReturnTile false s b q t))=returnFirst s b::rest := by
  have firstNotDown : crossesDown false (step s b).1 ⟨0,return_count_pos _⟩=false := by
    cases hw : (step s b).1 <;>
      simp [crossesDown,returnPoint,returnPoints,evenReturnPoints,successor,hw,sourceStoreY]
  have head : ∃ rest, shiftedReturnPiece false s b =
      (let i : Fin (returnPoints false (step s b).1).length := ⟨0,return_count_pos _⟩
       let pt := returnPoint false (step s b).1 i
       (northShift (height s b) (pos pt.1 pt.2.1 pt.2.2),shiftedReturnTile false s b i))::rest := by
    unfold shiftedReturnPiece
    apply finRange_flatMap_prefix _ (return_count_pos _) _ _ []
    simp only [firstNotDown,Bool.false_eq_true,if_false]
  obtain ⟨rest,he⟩ := head
  rw [he,List.map_cons]
  exact ⟨_,rfl⟩

theorem after_store_prefix (s : State) (b : Bool) :
    ∃ rest, after s b .store=spellMove (exitMove s b)::rest := by
  cases ht : hasTail s with
  | true =>
    obtain ⟨rest,he⟩ := double_prefix s b
    simp only [after,seg,exitMove,ht,if_true,spellMoves,he,List.map_cons,List.cons_append]
    exact ⟨_,rfl⟩
  | false =>
    obtain ⟨rest,he⟩ := return_prefix s b
    simp only [after,seg,exitMove,ht,Bool.false_eq_true,if_false,spellMoves,List.map_nil,
      List.nil_append,he,List.map_cons,List.cons_append]
    exact ⟨_,rfl⟩

end Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

theorem roles_valid (s : State) (b : Bool) (r : StoreRole) (h : r ∈ roles s b) :
    Valid s b r := by
  simp only [roles,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h | h) | h
  · rcases h with rfl | rfl | rfl <;> trivial
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact j.isLt
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem store_source_cases (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t))) :
    ∃ r, Valid s b r ∧ t=tile s b r := by
  rw [store_source] at h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  exact ⟨r,roles_valid s b r hr,(congrArg Prod.snd he).symm⟩

end Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenStoreReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Prefix propagation through a right append (no string evaluation). -/
theorem pre_app {p s : String} (x : String) : (∃ r, s = p ++ r) → ∃ r, s ++ x = p ++ r
  | ⟨r, hr⟩ => ⟨r ++ x, by subst hr; exact String.append_assoc⟩

theorem self_pre (s : String) : ∃ r, s = s ++ r := ⟨"", String.append_empty.symm⟩

/-- The actual successor is within the original finite source list, including
the last STORE occurrence. This is a source-list fact, not a placement premise. -/
theorem store_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .store).length) :
    segStart s b .store + i + 1 < (route s b).length := by
  obtain ⟨rest, hrest⟩ := after_store_prefix s b
  have hlen : (route s b).length =
      (before s b .store).length + (seg s b .store).length + (rest.length + 1) := by
    rw [route_split s b .store, hrest]
    simp only [List.length_append, List.length_cons] <;> omega
  dsimp only [segStart]
  omega

end Tile.Construction.Prefix.EvenStoreReceivers



end

-- source: Tile.Construction.Orientation.SelectOddExtras
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOddExtras

open Tile.ATAM Tile.Geometry

open Tile.Checker.CBPDescriptor (Template)

open Tile.Construction.Select.StoreSpelling (NoB NoByte)

open Tile.Construction.Select.Select (PTile Label xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index spell stem keyName)

open Tile.Construction.Orientation.SelectExtras (keyCode)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

attribute [local irreducible] Tile.Construction.Select.Select.Data.stock
    Tile.Construction.Select.Select.Data.rows

theorem source_input (key : Key) :
    sourceHead key ym = some (42, [keyCode key]) := rfl

end Tile.Construction.Orientation.SelectOddExtras



end

-- source: Tile.Construction.Prefix.EvenLoMarkerReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.OutputLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute (evenSpell_injective)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

open Tile.Construction.Prefix.EvenStoreReceivers (pre_app self_pre)

end Tile.Construction.Prefix.EvenLoMarkerReceivers.OutputLabels

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

theorem lo_marker_prefix (next : State) :
    ∃ rest,spellMoves (Tile.Construction.Prefix.Tail.markerPiece false next)=lo_markerFirst
        next::rest := by
  unfold spellMoves Tile.Construction.Prefix.Tail.markerPiece
  rw [List.map_map]
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.finRange_map_prefix 90
      (by decide) _

theorem lo_detour_prefix :
    ∃ rest,Tile.Construction.Prefix.EvenStation.detourPiece=lo_detourFirst::rest := by
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.finRange_map_prefix
    Tile.Construction.Prefix.EvenStation.detour.length lo_detour_pos _

theorem lo_guide_prefix (s : State) (b : Bool) :
    ∃ rest,spellMoves (patchedGuidePiece false s b)=lo_guideFirst s b::rest := by
  unfold spellMoves patchedGuidePiece Tile.Construction.Prefix.Guide.guidePiece
  rw [List.map_map,List.map_map]
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.finRange_map_prefix 63
      (by decide) _

theorem lo_after_prefix (s : State) (b : Bool) :
    ∃ rest,after s b .lo=lo_exitMove s b::rest := by
  cases ht : hasTail s with
  | true =>
    obtain ⟨rest,he⟩ := lo_marker_prefix (step s b).2
    simp only [after,seg,lo_exitMove,ht,if_true,he,List.cons_append]
    exact ⟨_,rfl⟩
  | false =>
    cases hb : isTrigger s b with
    | true =>
      obtain ⟨rest,he⟩ := lo_detour_prefix
      simp only [after,seg,lo_exitMove,ht,hb,Bool.false_eq_true,if_false,if_true,
        spellMoves_nil,List.nil_append,he,List.cons_append]
      exact ⟨_,rfl⟩
    | false =>
      obtain ⟨rest,he⟩ := lo_guide_prefix s b
      simp only [after,seg,lo_exitMove,ht,hb,Bool.false_eq_true,if_false,
        spellMoves_nil,List.nil_append,he,List.cons_append]
      exact ⟨_,rfl⟩

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

theorem marker_tail_not_trigger (s : State) (b : Bool)
    (ht : hasTail s = true) : isTrigger s b = false := by
  cases hh : isTrigger s b
  · rfl
  · obtain ⟨p,rfl,hp,hb⟩ := (trigger_iff s b).mp hh
    simp [hasTail,hp] at ht

theorem marker_tail_of_bound (s : State) (b : Bool) (k : Nat)
    (hk : k < (seg s b .marker).length) : hasTail s = true := by
  cases ht : hasTail s
  · simp [seg,ht,spellMoves] at hk
  · rfl

theorem marker_segment (s : State) (b : Bool) (ht : hasTail s = true) :
    seg s b .marker = (List.finRange 90).map (marker_spelledMove s b) := by
  simp only [seg,ht,if_true,spellMoves,markerPiece,List.map_map]
  rfl

theorem marker_length (s : State) (b : Bool) (ht : hasTail s = true) :
    (seg s b .marker).length = 90 := by
  rw [marker_segment s b ht]
  simp only [List.length_map,List.length_finRange]

theorem marker_guide_prefix (s : State) (b : Bool) :
    ∃ rest, seg s b .guide =
      marker_spellMove (marker_guideFirst s b) :: rest := by
  have hp := Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.finRange_map_prefix
    63 (by decide)
    (fun i : Fin 63 =>
      let q := Tile.Construction.Prefix.Guide.thisPoint i
      (pos q.1 q.2.1 q.2.2,
        spellTile (firstGuideTile false s b (pos q.1 q.2.1 q.2.2)
          (Tile.Construction.Prefix.Guide.guideTile false (step s b).2 i))))
  have hz : (⟨0, by decide⟩ : Fin 63) = 0 := Fin.ext rfl
  rw [hz] at hp
  have hq : Tile.Construction.Prefix.Guide.thisPoint 0 = (8, 1, 0) := by decide
  rw [hq] at hp
  simpa only [seg, spellMoves, patchedGuidePiece, Tile.Construction.Prefix.Guide.guidePiece,
    List.map_map, Function.comp_def, marker_spellMove, marker_guideFirst] using hp

theorem marker_guide_start (s : State) (b : Bool) (ht : hasTail s = true) :
    segStart s b .guide = segStart s b .marker + 90 := by
  have hd : seg s b .detour = [] := by
    simp only [seg, marker_tail_not_trigger s b ht, Bool.false_eq_true, if_false]
  have hm := marker_length s b ht
  simp only [segStart, before, List.length_append, hd, List.length_nil, add_zero]
  omega

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.PrefixeTypedEven (PureE)

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (reader native evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

theorem lo_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i<(seg s b .lo).length) :
    segStart s b .lo+i+1<(route s b).length := by
  obtain ⟨rest,he⟩ := lo_after_prefix s b
  have hlen : (route s b).length=
      (before s b .lo).length+(seg s b .lo).length+(rest.length+1) := by
    rw [route_split s b .lo,he]
    simp only [List.length_append,List.length_cons]
  dsimp only [segStart]
  omega

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenLoMarkerReceivers

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open NativeGeometry

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem lo_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .lo).length) :
    segStart s b .lo + i + 1 < (route s b).length :=
  NativeGeometry.lo_next_bound s b i hi

theorem marker_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .marker).length) :
    segStart s b .marker + i + 1 < (route s b).length := by
  have ht := marker_tail_of_bound s b i hi
  have hm := marker_length s b ht
  have hg : 0 < (seg s b .guide).length := by
    obtain ⟨rest, hr⟩ := marker_guide_prefix s b
    rw [hr]
    simp only [List.length_cons]
    omega
  have hb := segStart_le s b .guide 0 hg
  rw [marker_guide_start s b ht, Nat.add_zero] at hb
  omega

end Tile.Construction.Prefix.EvenLoMarkerReceivers



end

-- source: Tile.Construction.Prefix.EvenReaderReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenReaderRoute

open Tile.Construction.Prefix.EvenReaderGeometry

open Tile.Construction.Prefix.EvenStoreStart (saKey startPort)

open Tile.Construction.Prefix.Spelling (northPortSpell)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The reader is the unchanged eight-cell prefix of the original source. -/
theorem reader_length (s : State) (b : Bool) :
    (seg s b .reader).length = 8 := by
  simp only [seg, spellMoves, List.length_map, readerRoles,
    List.length_cons, List.length_nil]

theorem reader_start_index (s : State) (b : Bool) :
    segStart s b .reader = 0 := by
  simp only [segStart, before, List.length_nil]

/-- Every reader successor remains inside the original station, including
the first STORE cell after branchLow. -/
theorem reader_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length) :
    segStart s b .reader + i + 1 < (route s b).length := by
  have hstore := segStart_le s b .store 0
    (Tile.Construction.Prefix.EvenStoreStart.store_nonempty s b)
  rw [Tile.Construction.Prefix.EvenStoreStart.store_start_index, Nat.add_zero] at hstore
  rw [reader_length] at hi
  rw [reader_start_index, Nat.zero_add]
  omega

end Tile.Construction.Prefix.EvenReaderReceivers



end

-- source: Tile.Construction.Prefix.EvenDoubleReturnReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem returnPoints_cons (w : Bool) :
    returnPoints false w = (3,sourceStoreY w,0) :: tailPoints w := by
  cases w <;> simp [returnPoints,evenReturnPoints,tailPoints]

/-- No point after the source head is translated to the native return site. -/
theorem tail_not_start (w : Bool) (p : Pt) (hp : p ∈ tailPoints w) :
    northShift (sourceStoreY w) (pos p.1 p.2.1 p.2.2) ≠
      pos 3 (sourceStoreY w+1) 0 := by
  intro he
  have hx := congrArg (fun q : Position 3 => q 0) he
  have hy := congrArg (fun q : Position 3 => q 1) he
  have hz := congrArg (fun q : Position 3 => q 2) he
  simp only [tailPoints,List.mem_append,or_assoc] at hp
  rcases hp with hr | ht | hd | hb
  · cases w with
    | false => simp at hr
    | true =>
      simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [sourceStoreY,northShift,pos] at hy
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
    · norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
    · cases w <;> norm_num [sourceStoreY,northShift,pos] at hy
    · norm_num [northShift,pos] at hx

/-- Only source index zero can occupy the native return entrance. -/
theorem return_first_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hq : northShift (sourceStoreY w)
      (pos (returnPoint false w i).1 (returnPoint false w i).2.1
        (returnPoint false w i).2.2) = pos 3 (sourceStoreY w+1) 0) :
    i.val=0 := by
  rcases i with ⟨i,hi⟩
  cases i with
  | zero => rfl
  | succ n =>
    have hn : n < (tailPoints w).length := by
      simpa only [returnPoints_cons,List.length_cons,Nat.succ_lt_succ_iff] using hi
    have he : returnPoint false w ⟨n+1,hi⟩ = (tailPoints w)[n] := by
      simp only [returnPoint,returnPoints_cons,List.getElem_cons_succ]
    rw [he] at hq
    exact (tail_not_start w _ (List.getElem_mem hn) hq).elim

theorem crossed_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesIn false w i=true) : i.val=if w then 8 else 4 := by
  have hh : (returnPoint false w i).2.1=sourceStoreY w-1 ∧
      (predecessor false w i).2.1=sourceStoreY w := by
    simpa only [crossesIn,decide_eq_true_eq] using hc
  exact below_index w i hh.1

theorem returnPoints_suffix (w : Bool) :
    returnPoints false w = stemPoints w ++ [(3,1,0),(4,1,0)] := by
  simp only [returnPoints_sections,stemPoints,lowPoints,List.append_assoc,
    List.cons_append,List.nil_append]

theorem last_point (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) :
    returnPoint false w i=(4,1,0) := by
  have hlen : (returnPoints false w).length=(stemPoints w).length+2 := by
    rw [returnPoints_suffix]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have hv : i.val=(stemPoints w).length+1 := by omega
  have he : (returnPoints false w)[i.val]?=some ((4 : Int),(1 : Int),(0 : Int)) := by
    rw [hv,returnPoints_suffix,List.getElem?_append_right (by omega)]
    simp only [show (stemPoints w).length+1-(stemPoints w).length=1 by omega]
    rfl
  rw [List.getElem?_eq_getElem i.isLt] at he
  exact Option.some.inj he

theorem last_successor (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) : successor false w i=(5,1,0) := by
  have hn : ¬ i.val+1<(returnPoints false w).length := by omega
  simp only [successor,dif_neg hn,Bool.false_eq_true,if_false]

/-- Exact raw last RETURN direction, used in the LO receiver exclusion. -/
theorem last_direction (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) :
    toward (returnPoint false w i) (successor false w i)=xp := by
  rw [last_point w i hl,last_successor w i hl]
  simp [toward]

theorem low_shift (w : Bool) (x z : Int) :
    northShift (sourceStoreY w) (pos x 1 z)=pos x 1 z := by
  cases w <;> simp [northShift,sourceStoreY,pos]

theorem native_return_away (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hq : q≠returnSite s b) :
    nativeReturnTile false s b q t=wrapNative s t := by
  funext d
  simp [nativeReturnTile,hq]

theorem bridge_tile (s : State) (b : Bool) :
    (bridgeMove s b).2=
      tile2 yp (wrapped s (.north (.bridge (transition false s b) 1 false)))
        ym (wrapped s (.north (.bridge (transition false s b) 1 true))) := by
  have hq : (returnBridge false s b).1≠returnSite s b := by
    intro he
    have hz := congrArg (fun q : Position 3 => q 2) he
    norm_num [returnBridge,returnSite,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
  change nativeReturnTile false s b (returnBridge false s b).1
    (returnBridge false s b).2=_
  rw [native_return_away s b _ _ hq]
  change wrapNative s
    (tile2 yp (.north (.bridge (transition false s b) 1 false))
      ym (.north (.bridge (transition false s b) 1 true)))=_
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair s yp ym _ _

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The authentic no-tail branch contributes no DOUBLE occurrence. -/
theorem double_segment_empty (s : State) (b : Bool) (ht : hasTail s=false) :
    seg s b .double=[] := by
  simp only [seg,ht,Bool.false_eq_true,if_false,spellMoves_nil]

/-- The authentic tail branch retains all twenty-eight original DOUBLE cells. -/
theorem double_segment_length (s : State) (b : Bool) (ht : hasTail s=true) :
    (seg s b .double).length=28 := by
  simp only
      [seg,ht,if_true,spellMoves_length,Tile.Construction.Prefix.EvenStation.double_source_size]

/-- Original source concatenation, independently of tail presence. -/
theorem return_start_eq_double_end (s : State) (b : Bool) :
    segStart s b .ret=segStart s b .double+(seg s b .double).length := by
  simp only [segStart,before,List.length_append]

/-- All twenty-eight original DOUBLE occurrences precede the RETURN head. -/
theorem return_start_eq_double_add28 (s : State) (b : Bool) (ht : hasTail s=true) :
    segStart s b .ret=segStart s b .double+28 := by
  rw [return_start_eq_double_end,double_segment_length s b ht]

/-- The native, shifted RETURN source always begins with the installed returnFirst. -/
theorem return_segment_prefix (s : State) (b : Bool) :
    ∃ rest,seg s b .ret=spellMove (returnFirst s b)::rest := by
  obtain ⟨rest,he⟩ := return_prefix s b
  refine ⟨spellMoves rest,?_⟩
  simp only [seg,he,spellMoves,List.map_cons,spellMove]

/-- RETURN is nonempty in every original state and read bit. -/
theorem return_segment_positive (s : State) (b : Bool) :
    0<(seg s b .ret).length := by
  obtain ⟨rest,he⟩ := return_segment_prefix s b
  rw [he]
  simp

/-- The first RETURN cell is an actual occurrence, not the getD default. -/
theorem return_first_bound (s : State) (b : Bool) :
    segStart s b .ret<(route s b).length := by
  simpa only [Nat.add_zero] using segStart_le s b .ret 0 (return_segment_positive s b)

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

open Tile.Construction.Prefix.EvenStoreReceivers (pre_app self_pre)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- A two-face original occurrence needs no additional positive-contact certificate. -/
theorem positive_contact (turn : Fin 4) (s : State) (b : Bool) (k : Nat)
    (hsupport : ∀ d, (cell s b k).2 d ≠ none →
      d = inDir s b k ∨ d = outDir s b k)
    (hreceiver : ∀ u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock,
      u (turnJ turn (outDir s b k)).opposite =
        ((cell s b k).2 (outDir s b k)).map (Tile.Construction.Frames.Frozen.label turn) →
      u = Tile.Construction.Frames.Frozen.tile turn (cell s b (k + 1)).2)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b k).2) u e) :
    e = turnJ turn (inDir s b k) ∨
      (u = Tile.Construction.Frames.Frozen.tile turn (cell s b (k + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (k + 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hs, hf⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have hnonblank : (cell s b k).2 d ≠ none := by
    intro hn
    rw [tile_face, hn] at hs
    cases hs
  rcases hsupport d hnonblank with hin | hout
  · exact Or.inl (congrArg (turnJ turn) hin)
  · subst d
    right
    constructor
    · apply hreceiver u hu
      rw [tile_face] at hs
      exact hf.trans hs.symm
    · change (turnJ turn (outDir s b k)).opposite = turnJ turn (outDir s b k).opposite
      exact (turnJ_opp turn (outDir s b k)).symm

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile returnSite firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell doubleTile)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Tail presence is recovered from an actual DOUBLE ordinal. -/
theorem double_hasTail (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .double).length) : hasTail s = true := by
  cases ht : hasTail s with
  | false => rw [double_segment_empty s b ht] at hi; simp at hi
  | true => rfl

/-- Every DOUBLE successor, including the original RETURN head, is in bounds. -/
theorem double_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .double).length) :
    segStart s b .double + i + 1 < (route s b).length := by
  have ht := double_hasTail s b i hi
  rw [double_segment_length s b ht] at hi
  have hret := return_first_bound s b
  rw [return_start_eq_double_add28 s b ht] at hret
  omega

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open ReturnSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnLoFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnLoFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped pos_eq_iff)

/-- The original shifted/native LO list begins at x=5 with both original labels. -/
theorem native_lo_prefix (s : State) (b : Bool) :
    ∃ rest,(shiftedLoTail false s b).map (fun (q,t) =>
      (q,nativeLoTile false s b q t))=loFirst s b::rest := by
  have firstAway : nativeLoTile false s b (pos 5 1 0)
      (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1)))=
      wrapNative s (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1))) := by
    funext d
    simp [nativeLoTile,pos_eq_iff]
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,low_shift,firstAway,
        Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair]
  exact ⟨_,rfl⟩

/-- The actual route suffix after RETURN starts with the original native LO head. -/
theorem after_return_prefix (s : State) (b : Bool) :
    ∃ rest,after s b .ret=spellMove (loFirst s b)::rest := by
  obtain ⟨rest,he⟩ := native_lo_prefix s b
  simp only [after,seg,spellMoves,he,List.map_cons,List.cons_append]
  exact ⟨_,rfl⟩

/-- The successor after every RETURN ordinal, including the last, is an actual cell. -/
theorem return_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i<(seg s b .ret).length) :
    segStart s b .ret+i+1<(route s b).length := by
  obtain ⟨rest,he⟩ := after_return_prefix s b
  have hlen : (route s b).length=(before s b .ret).length+(seg s b .ret).length+
      (rest.length+1) := by
    rw [route_split s b .ret,he]
    simp only [List.length_append,List.length_cons] <;> omega
  dsimp only [segStart]
  omega

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnOrdinary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

open ReturnSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem length_eq (w : Bool) : (returnPoints false w).length=rise w+25 := by
  cases w <;> simp [returnPoints,evenReturnPoints,rise]

theorem prefix_length_eq (w : Bool) : (prefixPoints w).length=rise w+4 := by
  cases w <;> simp [prefixPoints,rise]

/-- Only the short literal corner blocks are split. The seventeen-cell
straight section is handled by its arbitrary source range index. -/
theorem point_eq (w : Bool) (i : Fin (returnPoints false w).length) :
    returnPoint false w i=point w i.val := by
  rcases i with ⟨n,hn⟩
  apply Option.some.inj
  change some ((returnPoints false w)[n]'hn)=some (point w n)
  rw [← List.getElem?_eq_getElem hn,returnPoints_sections_nat,List.append_assoc]
  by_cases hp : n<(prefixPoints w).length
  · rw [List.getElem?_append_left hp,List.getElem?_eq_getElem hp]
    apply congrArg some
    cases w with
    | false =>
      have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by
        simp only [prefix_length_eq,rise,Bool.false_eq_true,if_false] at hp
        omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp [prefixPoints,point,rise,sourceStoreY]
    | true =>
      have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by
        simp only [prefix_length_eq,rise,if_true] at hp
        omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [prefixPoints,point,rise,sourceStoreY]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hp)]
    by_cases hm : n-(prefixPoints w).length<17
    · have hm' : n-(prefixPoints w).length <
          ((List.range 17).map (fun (k : Nat) => ((3:Int),17-(k:Int),(3:Int)))).length := by
        simpa only [List.length_map,List.length_range] using hm
      rw [List.getElem?_append_left hm',List.getElem?_eq_getElem hm']
      apply congrArg some
      simp only [List.getElem_map,List.getElem_range,prefix_length_eq]
      have hlo : rise w+4≤n := by rw [prefix_length_eq] at hp; omega
      have hhi : n≤rise w+20 := by rw [prefix_length_eq] at hm; omega
      have h0 : ¬n≤rise w := by omega
      have h1 : ¬n≤rise w+3 := by omega
      simp only [point,h0,h1,hhi,if_false,if_true]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · dsimp only
          omega
        · rfl
    · have hm' : ((List.range 17).map
          (fun (k : Nat) => ((3:Int),17-(k:Int),(3:Int)))).length ≤ n-(prefixPoints w).length := by
        simpa only [List.length_map,List.length_range] using Nat.le_of_not_gt hm
      rw [List.getElem?_append_right hm']
      simp only [List.length_map,List.length_range,prefix_length_eq]
      have hlo : rise w+21≤n := by rw [prefix_length_eq] at hp hm; omega
      have hhi : n<rise w+25 := by simpa only [length_eq] using hn
      have hc : n=rise w+21 ∨ n=rise w+22 ∨ n=rise w+23 ∨ n=rise w+24 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        cases w <;> simp [lowPoints,point,rise,sourceStoreY]

theorem crossing_direction (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) :
    toward (returnPoint false w i) (successor false w i)=ym := by
  have hv := crossing_index w i hc
  rcases i with ⟨n,hn⟩
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hv
  · subst n
    simp [successor,point_eq,point,rise,length_eq,toward,sourceStoreY]
  · subst n
    simp [successor,point_eq,point,rise,length_eq,toward,sourceStoreY]

theorem crossed_direction (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesIn false w i=true) :
    toward (returnPoint false w i) (predecessor false w i)=yp := by
  have hv := crossed_index w i hc
  rcases i with ⟨n,hn⟩
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hv
  · subst n
    simp [predecessor,point_eq,point,rise,toward,sourceStoreY]
  · subst n
    simp [predecessor,point_eq,point,rise,toward,sourceStoreY]

theorem shifted_support (s : State) (b : Bool) (i : PathIndex s b) (d : Direction 3)
    (hd : shiftedReturnTile false s b i d≠none) :
    d=toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i) ∨
    d=toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i) := by
  by_cases ho : crossesDown false (step s b).1 i=true ∧ d=ym
  · exact Or.inr (ho.2.trans (crossing_direction _ i ho.1).symm)
  by_cases hi : crossesIn false (step s b).1 i=true ∧ d=yp
  · exact Or.inl (hi.2.trans (crossed_direction _ i hi.1).symm)
  have hr : returnTile false s b i d≠none := by
    simpa only [shiftedReturnTile,ho,hi,if_false] using hd
  by_cases hin : d=toward (returnPoint false (step s b).1 i)
      (predecessor false (step s b).1 i)
  · exact Or.inl hin
  by_cases hout : d=toward (returnPoint false (step s b).1 i)
      (successor false (step s b).1 i)
  · exact Or.inr hout
  · simp only [returnTile,hin,hout,if_false] at hr
    exact (hr rfl).elim

theorem wrap_nonblank (s : State) (t : PhysicalTile 3 Label) (d : Direction 3)
    (hd : wrapNative s t d≠none) : t d≠none := by
  intro he
  cases ht : hasTail s <;> simp [wrapNative,ht,he] at hd

theorem raw_first_input (w : Bool) (i : Fin (returnPoints false w).length) (hi : i.val=0) :
    toward (returnPoint false w i) (predecessor false w i)=xm := by
  simp [predecessor,point_eq,point,hi,toward]

theorem zero_site (s : State) (b : Bool) (i : PathIndex s b) (hi : i.val=0) :
    (pathMove s b i).1=returnSite s b := by
  have he : i=(⟨0,Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.return_count_pos _⟩ :
      PathIndex s b) :=
    Fin.ext hi
  subst i
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.returnFirst_position s b

/-- Native support keeps the first tail input edit and all bridge face edits. -/
theorem native_path_support (s : State) (b : Bool) (i : PathIndex s b) (d : Direction 3)
    (hd : (pathMove s b i).2 d≠none) :
    d=sourceInput s b i ∨
      d=toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i) := by
  let q := (pathMove s b i).1
  have htile : (pathMove s b i).2=nativeReturnTile false s b q (shiftedReturnTile false s b i) :=
      rfl
  rw [htile] at hd
  by_cases hq : q=returnSite s b
  · have hi : i.val=0 := return_first_index (step s b).1 i hq
    by_cases ht : hasTail s=true
    · by_cases hz : d=zm
      · left
        simpa [sourceInput,hi,ht] using hz
      · have hx : d≠xm := by
          intro he
          simp [nativeReturnTile,ht,hq,he] at hd
        have hw : wrapNative s (shiftedReturnTile false s b i) d≠none := by
          simpa [nativeReturnTile,ht,hq,hz,hx] using hd
        rcases shifted_support s b i d (wrap_nonblank s _ d hw) with hin | hout
        · rw [raw_first_input _ i hi] at hin
          exact (hx hin).elim
        · exact Or.inr hout
    · have hw : wrapNative s (shiftedReturnTile false s b i) d≠none := by
        simpa [nativeReturnTile,ht] using hd
      rcases shifted_support s b i d (wrap_nonblank s _ d hw) with hin | hout
      · left
        simpa [sourceInput,ht] using hin
      · exact Or.inr hout
  · have hi : i.val≠0 := fun hi => hq (zero_site s b i hi)
    rw [native_return_away s b q _ hq] at hd
    rcases shifted_support s b i d (wrap_nonblank s _ d hd) with hin | hout
    · left
      simpa only [sourceInput,hi,false_and,if_false] using hin
    · exact Or.inr hout

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnOrdinary

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Face support of the authentic source current, including the native head
edit and both bridge edits. `input` is still a semantic direction here. -/
theorem edge_support (s : State) (b : Bool) (e : Edge s b) (d : Direction 3)
    (hd : (current s b e).2 d≠none) : d=input s b e ∨ d=out s b e := by
  cases e with
  | ordinary i hn hc => exact ReturnOrdinary.native_path_support s b i d hd
  | intoBridge i hc =>
    have h := ReturnOrdinary.native_path_support s b i d hd
    simpa only [input,out,ReturnOrdinary.crossing_direction _ i hc] using h
  | outOfBridge i hc =>
    change (bridgeMove s b).2 d≠none at hd
    rw [bridge_tile] at hd
    by_cases hi : d=yp
    · exact Or.inl hi
    · right
      change d=ym
      by_contra ho
      simp [Tile.Construction.Prefix.Store.tile2,hi,ho] at hd
  | toLo i hl =>
    have h := ReturnOrdinary.native_path_support s b i d hd
    simpa only [input,out,last_direction _ i hl] using h

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Every original RETURN successor, including its final LO hand-off, is in range. -/
theorem return_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i<(seg s b .ret).length) :
    segStart s b .ret+i+1<(route s b).length :=
  ReturnExit.return_next_bound s b i hi

/-- Each original RETURN occurrence has exactly its authentic two possible faces. -/
theorem return_two_face_support (s : State) (b : Bool) (i : Nat)
    (hi : i<(seg s b .ret).length) :
    ∀ d,(cell s b (segStart s b .ret+i)).2 d≠none →
      d=inDir s b (segStart s b .ret+i) ∨
      d=outDir s b (segStart s b .ret+i) := by
  obtain ⟨e,hcurrent,_,hout,hin⟩ := ReturnDirections.ordinal_edge s b i hi
  intro d hd
  rw [hcurrent] at hd
  have htyped : (current s b e).2 d≠none := (spellTile_blank _ _).not.mp hd
  rcases edge_support s b e d htyped with hd | hd
  · exact Or.inl (hd.trans hin.symm)
  · exact Or.inr (hd.trans hout.symm)

/-- Every positive RETURN contact is its original input or the exact next tile,
on that successor's original designated input. -/
theorem return_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i<(seg s b .ret).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .ret+i)).2) u e) :
    e=turnJ turn (inDir s b (segStart s b .ret+i)) ∨
      (u=Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .ret+i+1)).2 ∧
        e.opposite=turnJ turn (inDir s b (segStart s b .ret+i+1))) :=
  Transfer.positive_contact turn s b (segStart s b .ret+i)
    (return_two_face_support s b i hi)
    (fun v hv hface => return_output_receiver turn s b i hi v hv hface)
    u e hu hp

end Tile.Construction.Prefix.EvenDoubleReturnReceivers



end

-- source: Tile.Construction.Prefix.EvenTailReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Construction.Prefix.Spelling (labelSpell)

open Tile.Construction.Prefix.EvenStoreStart (evenEdgeChars evenEdge_spell evenEdge_key)

theorem edge_injective : Function.Injective backwriteEdge := by
  intro n m h
  rw [evenEdge_spell, evenEdge_spell] at h
  have hc := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at hc
  simp only [evenEdgeChars, List.append_assoc] at hc
  have ht := List.append_cancel_left hc
  exact (Tile.Construction.Family.OwnedSpellInjFields.nat_sep (by decide) ht).1

theorem in_ne_edge (n : Nat) : backwriteIn ≠ backwriteEdge n := by
  intro h
  rw [backwriteIn_ofList, evenEdge_spell] at h
  have hc := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at hc
  have hk := congrArg Tile.Construction.Family.OwnedSpellInj.labelKey hc
  have hin : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteInC = 10 := by decide
  rw [hin, evenEdge_key] at hk
  omega

theorem resume_ne_edge (n : Nat) : backwriteResume ≠ backwriteEdge n := by
  intro h
  rw [backwriteResume_ofList, evenEdge_spell] at h
  have hc := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at hc
  have hk := congrArg Tile.Construction.Family.OwnedSpellInj.labelKey hc
  have hres : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteResumeC = 12 := by decide
  rw [hres, evenEdge_key] at hk
  omega

theorem evenLabel_ne_edge (l : Label) (hl : EvenL l) (n : Nat) :
    evenSpell l ≠ backwriteEdge n := by
  intro he
  rcases evenSpell_cases l with hspell | ⟨rfl, hspell⟩ | ⟨rfl, hspell⟩
  · rw [hspell, evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq, String.toList_ofList,
      String.toList_ofList] at hc
    have hk := congrArg Tile.Construction.Family.OwnedSpellInj.labelKey hc
    rw [Tile.Construction.Family.OwnedSpellInj.labelKey_eq, evenEdge_key] at hk
    cases l <;> simp only [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk <;>
      first | omega | exact hl
  · exact in_ne_edge n (hspell.symm.trans he)
  · exact resume_ne_edge n (hspell.symm.trans he)

theorem typed_ne_edge (t : PhysicalTile 3 Label) (ht : AllEven t)
    (e : Direction 3) (n : Nat) :
    spellTile t e ≠ some (backwriteEdge n) := by
  intro hf
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hf
  exact evenLabel_ne_edge l (ht e l hl) n he

/-- A resume label can occur on a detour tile only at its upward exit. -/
theorem resume_face (i : Fin detour.length) (e : Direction 3)
    (hf : detourTile i e = some backwriteResume) : e = zp := by
  unfold detourTile at hf
  split_ifs at hf
  all_goals first
    | assumption
    | exact (backwriteIn_ne_resume (Option.some.inj hf)).elim
    | exact (resume_ne_edge _ (Option.some.inj hf).symm).elim
    | cases hf

theorem resume_zm_none (i : Fin detour.length) :
    detourTile i zm ≠ some backwriteResume := by
  intro hf
  have hd := resume_face i zm hf
  exact (show zm ≠ zp by decide) hd

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment polyline guideTile thisPoint)

open Tile.Construction.Prefix.PathGeometry Tile.Construction.Prefix.PolylineAdjacency

/-- The 63 actual source runs are joined at their original corners. -/
theorem source_good : GoodSegments sourceSegments := by
  dsimp only [sourceSegments, Tile.Construction.Prefix.EvenStation.corners, List.zip, List.zipWith,
    List.tail, GoodSegments]
  repeat' apply And.intro
  all_goals decide

/-- The same source runs with their actual producer and final receiver. -/
theorem segments_good : GoodSegments segments := by
  dsimp only [segments, sourceSegments, Tile.Construction.Prefix.EvenStation.corners,
    List.zip, List.zipWith, List.tail, List.append, GoodSegments]
  repeat' apply And.intro
  all_goals decide

/-- Separation is checked at the source corner intervals; each interval's
interpolated cells remain symbolic. -/
theorem segments_apart : segments.Pairwise SegmentApart := by
  decide

theorem source_points :
    detour = sourceSegments.flatMap (fun ab => axisSegment ab.1 ab.2) :=
  polyline_drop_one_eq_pairSegments Tile.Construction.Prefix.EvenStation.corners

theorem extended_source :
    (7,1,0) :: (detour ++ [(8,1,0)]) =
      segments.flatMap (fun ab => axisSegment ab.1 ab.2) := by
  simp only [segments, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [← source_points]
  change (7,1,0) :: (detour ++ [(8,1,0)]) =
    [(7,1,0)] ++ detour ++ [(8,1,0)]
  rfl

theorem extended_chain : Chain ((7,1,0) :: (detour ++ [(8,1,0)])) := by
  rw [extended_source]
  exact flatMap_axisSegment_chain _ segments_good

theorem extended_nodup : ((7,1,0) :: (detour ++ [(8,1,0)])).Nodup := by
  rw [extended_source]
  exact pairSegments_nodup _ segments_apart

theorem last_exists {α : Type} (a : α) (xs : List α) :
    ∃ z, (a :: xs).getLast? = some z := by
  induction xs generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons b rest ih => exact ih b

theorem flatMap_last (xs : List (Pt × Pt)) (hg : GoodSegments xs) :
    (xs.flatMap (fun ab => axisSegment ab.1 ab.2)).getLast? =
      xs.getLast?.map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons ab xs ih =>
    cases xs with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hg.2.2
    | cons cd rest =>
      have ht : GoodSegments (cd :: rest) := hg.2.2
      obtain ⟨z, hz⟩ := last_exists cd rest
      rw [List.flatMap_cons, List.getLast?_append, ih ht, hz]
      simp only [List.getLast?_cons_cons, hz, Option.map_some, Option.some_or]

theorem points_last : detour.getLast? = some ((8,1,-1) : Pt) := by
  rw [source_points, flatMap_last _ source_good]
  have hlast : sourceSegments.getLast? =
      some (((8,1,-10) : Pt),((8,1,-1) : Pt)) := by decide
  rw [hlast]
  rfl

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

theorem finRange_get {n : Nat} (i : Fin n) :
    (List.finRange n)[i.val]'(by
      simpa only [List.length_finRange] using i.isLt) = i := by
  apply Fin.ext
  simp only [List.getElem_finRange, Fin.val_cast, Fin.val_mk]

theorem extended_bound (i : Fin detour.length) :
    i.val + 2 < ((7,1,0) :: (detour ++ [(8,1,0)])).length := by
  simpa only [List.length_cons, List.length_append, List.length_nil,
    Nat.add_zero, Nat.add_assoc] using Nat.add_lt_add_right i.isLt 2

theorem middle_get (i : Fin detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val+1]'
      (Nat.lt_trans (Nat.lt_succ_self _) (extended_bound i)) = point i := by
  simp only [List.getElem_cons_succ, List.getElem_append_left i.isLt, point]

theorem previous_get (i : Fin detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val]'
      (Nat.lt_trans (Nat.lt_succ_self _)
        (Nat.lt_trans (Nat.lt_succ_self _) (extended_bound i))) = previous i := by
  by_cases hi : i.val = 0
  · simp only [List.getElem_cons, dif_pos hi, previous, if_pos hi]
  · simp only [List.getElem_cons, dif_neg hi, previous, if_neg hi,
      List.getElem_append_left (show i.val-1 < detour.length by omega)]

theorem next_get (i : Fin detour.length) (hi : i.val+1 < detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val+2]'(extended_bound i) =
      detour[i.val+1]'hi := by
  simp only [List.getElem_cons_succ, List.getElem_append_left hi]

theorem final_get (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val+2]'(extended_bound i) = (8,1,0) := by
  simp only [List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have he : i.val+1-detour.length=0 := by omega
  simp only [he, List.getElem_cons_zero]

theorem last_point (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    point i = (8,1,-1) := by
  have h := points_last
  rw [List.getLast?_eq_getElem?] at h
  have hn : detour.length-1=i.val := by omega
  rw [hn, List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

theorem final_toward (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    toward (point i) (8,1,0) = zp := by
  rw [last_point i hi]
  rfl

theorem input_ne_output (i : Fin detour.length) : incoming i ≠ outgoing i := by
  have h := Tile.Construction.Prefix.ProbeTailSealGeometry.chain_no_backtrack
    ((7,1,0) :: (detour ++ [(8,1,0)])) extended_nodup extended_chain
    i.val (extended_bound i)
  rw [middle_get i, previous_get i] at h
  by_cases hi : i.val+1 < detour.length
  · rw [next_get i hi] at h
    simpa only [incoming, outgoing, dif_pos hi] using h
  · rw [final_get i hi, final_toward i hi] at h
    simpa only [incoming, outgoing, dif_neg hi] using h

theorem tile_eq (i : Fin detour.length) :
    detourTile i = tile2 (incoming i) (inputLabel i) (outgoing i) (outputLabel i) := by
  funext e
  change
    (if e = incoming i then some (inputLabel i)
     else if h : i.val+1 < detour.length then
       if e = toward (point i) (detour[i.val+1]'h) then
         some (backwriteEdge i.val) else none
     else if e = zp then some backwriteResume else none) =
    (if e = incoming i then some (inputLabel i)
     else if e = outgoing i then some (outputLabel i) else none)
  by_cases hi : i.val+1 < detour.length
  · simp only [outgoing, outputLabel, dif_pos hi, if_pos hi]
  · simp only [outgoing, outputLabel, dif_neg hi, if_neg hi]

theorem output_face (i : Fin detour.length) :
    detourTile i (outgoing i) = some (outputLabel i) := by
  rw [tile_eq, tile2, if_neg (Ne.symm (input_ne_output i)), if_pos rfl]

theorem support (i : Fin detour.length) (d : Direction 3)
    (hf : detourTile i d ≠ none) : d = incoming i ∨ d = outgoing i := by
  rw [tile_eq] at hf
  unfold tile2 at hf
  split_ifs at hf with hin hout
  · exact Or.inl hin
  · exact Or.inr hout
  · exact (hf rfl).elim

theorem next_geometry (i : Fin detour.length) (hi : i.val+1 < detour.length) :
    nbr (position i) (outgoing i) = position ⟨i.val+1,hi⟩ ∧
      incoming ⟨i.val+1,hi⟩ = (outgoing i).opposite := by
  have h := chain_indexed ((7,1,0) :: (detour ++ [(8,1,0)]))
    extended_chain (i.val+1) (extended_bound i)
  rw [middle_get i, next_get i hi] at h
  have hz : i.val+1 ≠ 0 := by omega
  constructor
  · have hg :
        nbr (position i) (toward (point i) (detour[i.val+1]'hi)) =
          position ⟨i.val+1,hi⟩ := by
      exact h.geometry
    simpa only [outgoing, dif_pos hi] using hg
  · simpa only [incoming, previous, point, outgoing, dif_pos hi, Fin.val_mk,
      if_neg hz, Nat.add_one_sub_one] using h.2.2.2

theorem final_geometry (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    nbr (position i) (outgoing i) = pos 8 1 0 := by
  have h := chain_indexed ((7,1,0) :: (detour ++ [(8,1,0)]))
    extended_chain (i.val+1) (extended_bound i)
  rw [middle_get i, final_get i hi] at h
  have hg :
      nbr (position i) (toward (point i) (8,1,0)) = pos 8 1 0 := by
    exact h.geometry
  rw [final_toward i hi] at hg
  simpa only [outgoing, dif_neg hi] using hg

theorem predecessor_geometry (i : Fin detour.length) :
    nbr (pos (previous i).1 (previous i).2.1 (previous i).2.2)
      (toward (previous i) (point i)) = position i ∧
      incoming i = (toward (previous i) (point i)).opposite := by
  have h := chain_indexed ((7,1,0) :: (detour ++ [(8,1,0)]))
    extended_chain i.val (Nat.lt_trans (Nat.lt_succ_self _) (extended_bound i))
  rw [previous_get i, middle_get i] at h
  exact ⟨h.geometry, h.2.2.2⟩

theorem trigger_not_tail (s : State) (b : Bool) (hs : isTrigger s b = true) :
    hasTail s = false := by
  obtain ⟨p, rfl, hp, rfl⟩ := (trigger_iff s b).mp hs
  simp only [hasTail, hp]
  rfl

theorem segment_length (s : State) (b : Bool) (hs : isTrigger s b = true) :
    (seg s b .detour).length = detour.length := by
  simp only [seg, hs, if_true, detourPiece, List.length_map, List.length_finRange]

theorem trigger_of_ordinal (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length) : isTrigger s b = true := by
  by_cases hs : isTrigger s b = true
  · exact hs
  · simp only [seg, if_neg hs, List.length_nil] at hi
    omega

theorem cell_detour (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    cell s b (segStart s b .detour + i.val) = move i := by
  have hi : i.val < (seg s b .detour).length := by
    rw [segment_length s b hs]
    exact i.isLt
  rw [cell_seg s b .detour i.val hi]
  simp only [seg, hs, if_true, detourPiece, List.getElem_map,
    finRange_get i, move, position, point]

theorem guide_length (s : State) (b : Bool) : (seg s b .guide).length = 63 := by
  simp only [seg, spellMoves, Tile.Construction.Prefix.Station.patchedGuidePiece,
    Tile.Construction.Prefix.Guide.guidePiece, List.length_map, List.length_finRange]

theorem cell_guide_first (s : State) (b : Bool) :
    cell s b (segStart s b .guide) = guideFirst s b := by
  have h := cell_seg s b .guide 0 (by rw [guide_length]; decide)
  have hfirst : (List.finRange 63)[0]'(by
      simpa only [List.length_finRange] using (show 0 < 63 by decide)) = (0 : Fin 63) :=
    finRange_get (0 : Fin 63)
  have hpoint : thisPoint (0 : Fin 63) = ((8,1,0) : Pt) := rfl
  simpa only [Nat.add_zero, seg, spellMoves, Tile.Construction.Prefix.Station.patchedGuidePiece,
    Tile.Construction.Prefix.Guide.guidePiece, List.getElem_map, hfirst, hpoint, guideFirst] using h

theorem guide_start (s : State) (b : Bool) (hs : isTrigger s b = true) :
    segStart s b .guide = segStart s b .detour + detour.length := by
  simp only [segStart, before, List.length_append]
  rw [segment_length s b hs]

theorem cell_after (s : State) (b : Bool) (hs : isTrigger s b = true) :
    cell s b (segStart s b .detour + detour.length) = guideFirst s b := by
  rw [← guide_start s b hs]
  exact cell_guide_first s b

theorem detour_adjacent (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    nbr (cell s b (segStart s b .detour+i.val)).1 (outgoing i) =
      (cell s b (segStart s b .detour+i.val+1)).1 := by
  rw [cell_detour s b hs i]
  by_cases hi : i.val+1 < detour.length
  · rw [Nat.add_assoc, cell_detour s b hs ⟨i.val+1,hi⟩]
    exact (next_geometry i hi).1
  · have hn : i.val+1=detour.length := by omega
    rw [Nat.add_assoc, hn, cell_after s b hs]
    exact final_geometry i hi

theorem detour_outDir (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    outDir s b (segStart s b .detour+i.val) = outgoing i :=
  outDir_eq (detour_adjacent s b hs i)

theorem lo_length (s : State) (b : Bool) : (seg s b .lo).length = 3 := by
  simp only [seg, spellMoves, Tile.Construction.Prefix.StationShift.shiftedLoTail,
    Tile.Construction.Prefix.NativeReturn.evenLoTail, Bool.false_eq_true, if_false,
    List.length_map, List.length_cons, List.length_nil]

theorem detour_start (s : State) (b : Bool) (hs : isTrigger s b = true) :
    segStart s b .detour = segStart s b .lo + 3 := by
  have ht := trigger_not_tail s b hs
  have hm : (seg s b .marker).length=0 := by
    simp only [seg, spellMoves, ht, Bool.false_eq_true, if_false, List.map_nil, List.length_nil]
  simp only [segStart, before, List.length_append, lo_length, hm]

theorem last_lo_position (s : State) (b : Bool) :
    (cell s b (segStart s b .lo+2)).1 = pos 7 1 0 := by
  rw [cell_seg s b .lo 2 (by rw [lo_length]; decide)]
  have hshift (w : Bool) :
      Tile.Construction.Prefix.StationShift.northShift (Tile.Construction.Prefix.Store.sourceStoreY
          w)
        (pos 7 1 0) = pos 7 1 0 := by cases w <;> rfl
  simpa only [seg, spellMoves, Tile.Construction.Prefix.StationShift.shiftedLoTail,
    Bool.false_eq_true, if_false, Tile.Construction.Prefix.NativeReturn.evenLoTail,
    List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero, hshift]

theorem before_position (s : State) (b : Bool) (hs : isTrigger s b = true) :
    0 < segStart s b .detour ∧
    (cell s b (segStart s b .detour-1)).1 = pos 7 1 0 := by
  rw [detour_start s b hs]
  constructor
  · omega
  · rw [show segStart s b .lo+3-1=segStart s b .lo+2 by omega]
    exact last_lo_position s b

theorem detour_inDir (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    inDir s b (segStart s b .detour+i.val) = incoming i := by
  have hstart := (before_position s b hs).1
  by_cases hi : i.val=0
  · have hpre := (before_position s b hs).2
    have hp := predecessor_geometry i
    have hprev : previous i = ((7,1,0) : Pt) := if_pos hi
    have hpoint : (cell s b (segStart s b .detour)).1=position i := by
      simpa only [hi, Nat.add_zero, move] using congrArg Prod.fst (cell_detour s b hs i)
    have hstep : nbr (cell s b (segStart s b .detour-1)).1
        (toward (previous i) (point i)) =
        (cell s b (segStart s b .detour-1+1)).1 := by
      rw [show segStart s b .detour-1+1=segStart s b .detour by omega,
        hpre, hpoint]
      simpa only [hprev] using hp.1
    have hd := outDir_eq hstep
    rw [hi, Nat.add_zero, show segStart s b .detour =
      (segStart s b .detour-1)+1 by omega, inDir, hd]
    exact hp.2.symm
  · let j : Fin detour.length := ⟨i.val-1, by omega⟩
    have hj : j.val+1 < detour.length := by dsimp [j]; omega
    have he : j.val+1=i.val := by dsimp [j]; omega
    have hdir := (next_geometry j hj).2
    have hji : (⟨j.val+1,hj⟩ : Fin detour.length)=i := Fin.ext he
    rw [hji] at hdir
    rw [show segStart s b .detour+i.val =
      (segStart s b .detour+j.val)+1 by omega, inDir, detour_outDir s b hs j]
    exact hdir.symm

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.PrefixeTypedEven

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

theorem station_edge_source (s : State) (b : Bool) (m : PhysicalMove 3 String)
    (hm : m ∈ stationPiece s b) (e : Direction 3) (n : Nat)
    (hf : m.2 e = some (backwriteEdge n)) :
    ∃ j : Fin detour.length, m.2 = detourTile j := by
  simp only [stationPiece, List.mem_append, or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,ht,he⟩ := List.mem_map.mp hn
    cases he
    have htyped : AllEven t := by
      rcases List.mem_append.mp ht with ht | ht
      · exact native_even s b q t ht
      · exact marker_even _ _ (mem_ite_nil ht)
    exact (typed_ne_edge t htyped e n hf).elim
  · obtain ⟨j,hj,he⟩ := List.mem_map.mp (mem_ite_nil hd)
    cases he
    exact ⟨j,rfl⟩
  · obtain ⟨⟨q,t⟩,ht,he⟩ := List.mem_map.mp hg
    cases he
    have htyped : AllEven t := by
      rcases List.mem_append.mp ht with hg | hf
      · obtain ⟨⟨q0,t0⟩,hguide,he⟩ := List.mem_map.mp hg
        cases he
        exact firstGuide_even s b _ (guide_even _ _ hguide)
      · have he := congrArg Prod.snd (List.mem_singleton.mp hf)
        dsimp only at he
        rw [he]
        exact fork_even s b
    exact (typed_ne_edge t htyped e n hf).elim

theorem family_edge_source (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (n : Nat)
    (hf : t e = some (backwriteEdge n)) :
    ∃ j : Fin detour.length, t = detourTile j := by
  obtain ⟨s,b,k,hk,rfl⟩ := (mem_family_iff t).mp ht
  exact station_edge_source s b _ (List.getElem_mem hk) e n hf

theorem edge_receiver_index (i j : Fin detour.length)
    (hi : i.val+1 < detour.length)
    (hf : detourTile j (outgoing i).opposite = some (backwriteEdge i.val)) :
    j.val = i.val+1 := by
  rw [tile_eq] at hf
  unfold tile2 at hf
  split_ifs at hf with hin hout
  · have hl := Option.some.inj hf
    unfold inputLabel at hl
    split_ifs at hl with hz
    · exact (in_ne_edge i.val hl).elim
    · have he := edge_injective hl
      omega
  · have hl := Option.some.inj hf
    unfold outputLabel at hl
    split_ifs at hl with hj
    · have hv := edge_injective hl
      have he : j=i := Fin.ext hv
      subst j
      exact (Direction.opposite_ne_self _ hout).elim
    · exact (resume_ne_edge i.val hl).elim

theorem family_edge_unique (i : Fin detour.length) (hi : i.val+1 < detour.length)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (hf : t (outgoing i).opposite = some (backwriteEdge i.val)) :
    t = detourTile ⟨i.val+1,hi⟩ := by
  obtain ⟨j,rfl⟩ := family_edge_source t ht _ _ hf
  have he : j = ⟨i.val+1,hi⟩ := Fin.ext (edge_receiver_index i j hi hf)
  rw [he]

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

theorem position_zero : position 0 = pos 8 1 0 := rfl

theorem position_injective : Function.Injective position := by
  exact Tile.Construction.Prefix.OddContinuation.guide_position_injective .head false

theorem nonzero_position (i : Fin 63) (hi : i ≠ 0) :
    position i ≠ pos 8 1 0 := by
  intro h
  exact hi (position_injective (h.trans position_zero.symm))

theorem raw_input_zero : toward (thisPoint 0) (prevPoint 0) = xm := rfl

theorem nonzero_tile (s : State) (b : Bool) (i : Fin 63) (hi : i ≠ 0) :
    tile s b i = guideTile false (step s b).2 i := by
  funext d
  simp [tile, firstGuideTile, nonzero_position i hi]

theorem length (s : State) (b : Bool) : (seg s b .guide).length = 63 := by
  simp only [seg, spellMoves_length, patchedGuidePiece, guidePiece, List.length_map,
    List.length_finRange]

theorem fork_start (s : State) (b : Bool) :
    segStart s b .fork = segStart s b .guide + 63 := by
  unfold segStart
  have he : before s b .fork = before s b .guide ++ seg s b .guide := by
    simp only [before, List.append_assoc]
  rw [he, List.length_append, length]

theorem next_bound (s : State) (b : Bool) (i : Fin 63) :
    segStart s b .guide + i.val + 1 < (route s b).length := by
  have hbound : 0 < (seg s b .fork).length := by
    change 0 < 1
    exact Nat.zero_lt_succ 0
  have h := segStart_le s b .fork 0 hbound
  rw [Nat.add_zero, fork_start] at h
  have := i.isLt
  omega

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible]
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.segStart
  Tile.Construction.Prefix.EvenRoute.outDir
  Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.position

attribute [local irreducible] Tile.Construction.Prefix.EvenRoute.inDir
  Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.move

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

theorem noKey_contra (t : PhysicalTile 3 Label) (h : NoKey t)
    (d : Direction 3) (l : Label) (hl : key l = some ()) (hf : t d = some l) : False := by
  have hh := h d
  rw [hf, Option.bind_some, hl] at hh
  cases hh

theorem wrap_noKey (s : State) (t : PhysicalTile 3 Label)
    (h : NoKey t) : NoKey (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · change ((t d).map Label.downDown).bind key = none
    cases ht : t d <;> rfl
  · exact h d

theorem rawReader_noKey (s : State) (b : Bool) (r : Role) :
    NoKey (rawTile false s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

theorem map_downDown_noKey (o : Option Label) :
    (o.map Label.downDown).bind key = none := by
  cases o <;> rfl

theorem reader_noKey (s : State) (b : Bool) (r : Role) :
    NoKey (reader s b r) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStation.reader
  split_ifs
  · exact rawReader_noKey s b r d
  · unfold readerTile
    split_ifs <;> first
      | exact rawReader_noKey s b r d
      | exact map_downDown_noKey (rawTile false s b r d)
      | rfl

theorem store_noKey (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole) :
    NoKey (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.tile s b r) := by
  intro d
  cases r <;>
    simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.tile,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.inputPort,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.query,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped, tile2]
  all_goals split_ifs <;> rfl

theorem double_noKey (s : State) (b : Bool) (i : Fin 28) :
    NoKey (Tile.Construction.Prefix.EvenStation.doubleTile s b i) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStation.doubleTile
  split_ifs <;> rfl

theorem return_path_noKey (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoKey (shiftedReturnTile false s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturn_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoKey t) :
    NoKey (nativeReturnTile false s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noKey s t h d

theorem return_source_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece false s b) :
    NoKey (nativeReturnTile false s b q t) := by
  apply nativeReturn_noKey
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      exact return_path_noKey s b i
    · cases hm
      intro d
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · cases hm
    exact return_path_noKey s b i

theorem nativeLo_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoKey t) :
    NoKey (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noKey s t h d

theorem lo_source_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail false s b) :
    NoKey (nativeLoTile false s b q t) := by
  apply nativeLo_noKey
  simp only [shiftedLoTail, Bool.false_eq_true, if_false, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro d <;> simp only [tile2] <;> split_ifs <;> rfl

theorem native_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ native s b) :
    NoKey t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append, or_assoc] at h
  rcases h with hr | hs | hd | ht | hl
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_noKey s b r
  · obtain ⟨r,hr,rfl⟩ :=
      Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.store_source_cases s b q t hs
    exact store_noKey s b r
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact double_noKey s b i
    · simp at hd
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact return_source_noKey s b q0 t0 hm
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact lo_source_noKey s b q0 t0 hm

theorem marker_noKey (next : State) (i : Fin 90) :
    NoKey (Tile.Construction.Prefix.Tail.markerTile false next i) := by
  intro d
  unfold Tile.Construction.Prefix.Tail.markerTile Tile.Construction.Prefix.Tail.markerIncoming
    Tile.Construction.Prefix.Tail.markerOutgoing
  split_ifs <;> rfl

/-- A wanted typed face in the actual even station is a patched guide face,
a fork face, or a face of the String-only detour. -/
theorem station_source (s : State) (b : Bool) (m : PhysicalMove 3 String)
    (hm : m ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (d : Direction 3) (l : Label) (hl : key l = some ())
    (hf : m.2 d = some (evenSpell l)) :
    (∃ i : Fin 63, m.2 = spellTile (tile s b i)) ∨
    m.2 = spellTile (forkTile false s b) ∨
    ∃ i : Fin Tile.Construction.Prefix.EvenStation.detour.length,
      m.2 = Tile.Construction.Prefix.EvenStation.detourTile i := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append, or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t d l).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · exact (noKey_contra t (native_noKey s b q t hn) d l hl typed).elim
    · split_ifs at hmark
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmark
        cases he
        exact (noKey_contra _ (marker_noKey (step s b).2 i) d l hl typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact Or.inr (Or.inr ⟨i,rfl⟩)
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0
      cases he
      exact Or.inl ⟨i,rfl⟩
    · cases List.mem_singleton.mp hfork
      exact Or.inr (Or.inl rfl)

theorem family_source (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (l : Label) (hl : key l = some ())
    (hf : t d = some (evenSpell l)) :
    (∃ s b i, t = spellTile (tile s b i)) ∨
    (∃ s b, t = spellTile (forkTile false s b)) ∨
    ∃ i : Fin Tile.Construction.Prefix.EvenStation.detour.length,
      t = Tile.Construction.Prefix.EvenStation.detourTile i := by
  obtain ⟨s,b,j,hj,rfl⟩ := (mem_family_iff t).mp ht
  rcases station_source s b _ (List.getElem_mem hj) d l hl hf with
    ⟨i,he⟩ | he | ⟨i,he⟩
  · exact Or.inl ⟨s,b,i,he⟩
  · exact Or.inr (Or.inl ⟨s,b,he⟩)
  · exact Or.inr (Or.inr ⟨i,he⟩)

theorem trigger_unique (s s' : State) (b b' : Bool)
    (h : isTrigger s b = true) (h' : isTrigger s' b' = true) :
    s = s' ∧ b = b' := by
  obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp h
  obtain ⟨p',rfl,hp',rfl⟩ := (trigger_iff s' b').mp h'
  have he : p = p' := Subtype.ext (hp.trans hp'.symm)
  exact ⟨congrArg State.body he,rfl⟩

theorem guide_resume_shape (s : State) (b : Bool) (i : Fin 63)
    (hf : tile s b i zm = some Label.backwriteResume) :
    i = 0 ∧ isTrigger s b = true := by
  by_cases hi : i = 0
  · subst i
    cases ht : hasTail s <;> cases hr : isTrigger s b
    all_goals first
      | exact ⟨rfl,hr⟩
      | exact ⟨rfl,rfl⟩
      | (simp [tile, firstGuideTile, position_zero, guideTile, raw_input_zero,
          show toward (thisPoint 0) (nextPoint 0) = xp from rfl,
          incoming, ht, hr, xp, xm, zm] at hf)
  · rw [nonzero_tile s b i hi] at hf
    unfold guideTile at hf
    split_ifs at hf <;> cases hf

/-- The unique first guide tile reached by the even BACKWRITE resume. -/
theorem family_resume_unique (s : State) (b : Bool) (hs : isTrigger s b = true)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t zm = some Tile.Construction.Prefix.EvenStation.backwriteResume) :
    t = spellTile (tile s b 0) := by
  rcases family_source t ht zm Label.backwriteResume rfl hf with
    ⟨s',b',j,rfl⟩ | ⟨s',b',rfl⟩ | ⟨j,rfl⟩
  · obtain ⟨rfl,htr⟩ := guide_resume_shape s' b' j ((spell_face_iff _ _ _).mp hf)
    obtain ⟨rfl,rfl⟩ := trigger_unique s s' b b' hs htr
    rfl
  · have hraw := (spell_face_iff (forkTile false s' b') zm Label.backwriteResume).mp hf
    unfold forkTile at hraw
    split_ifs at hraw <;> cases hraw
  · exact (Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour.resume_zm_none j hf).elim

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.Guide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

open Tile.Construction.Prefix.EvenStoreReceivers (pre_app self_pre)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem guide_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .guide).length) :
    segStart s b .guide + i + 1 < (route s b).length := by
  rw [NativeGeometry.Guide.length] at hi
  exact NativeGeometry.Guide.next_bound s b ⟨i,hi⟩

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

/-- The exact receiving tile for every detour output, including resume. -/
theorem family_output_unique (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (hf : t (outgoing i).opposite = some (outputLabel i)) :
    t = (cell s b (segStart s b .detour+i.val+1)).2 := by
  by_cases hi : i.val+1 < detour.length
  · have he : t (outgoing i).opposite = some (backwriteEdge i.val) := by
      simpa only [outputLabel, if_pos hi] using hf
    rw [Nat.add_assoc, cell_detour s b hs ⟨i.val+1,hi⟩]
    exact family_edge_unique i hi t ht he
  · have he : t zm = some backwriteResume := by
      simpa only [outgoing, outputLabel, dif_neg hi, if_neg hi,
        show zp.opposite = zm from rfl] using hf
    have hn : i.val+1=detour.length := by omega
    rw [Nat.add_assoc, hn, cell_after s b hs]
    exact NativeFibre.Guide.family_resume_unique s b hs t ht he

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour NativeFibre.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

open Tile.Construction.Prefix.EvenStoreReceivers (pre_app self_pre)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem detour_role_mem (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    detourTile i ∈ Tile.Construction.Prefix.EvenStation.family.stock := by
  have hi : i.val < (seg s b .detour).length := by
    rw [segment_length s b hs]
    exact i.isLt
  have hm := cell_mem s b (segStart s b .detour+i.val)
    (segStart_le s b .detour i.val hi)
  rw [cell_detour s b hs i] at hm
  exact hm

theorem detour_query_evenNs (i : Fin detour.length) : EvenNs (outputLabel i) := by
  unfold outputLabel
  split_ifs with hi
  · exact Tile.Construction.Prefix.EvenStationHeads.backwriteEdge_ns i.val
  · exact Tile.Construction.Prefix.EvenStationHeads.backwriteResume_ns

theorem detour_query_not_done (i : Fin detour.length) :
    ¬HeadIn [doneE] (outputLabel i) := by
  unfold outputLabel
  split_ifs with hi
  · have hp : ∃ suffix, backwriteEdge i.val =
        "c43-r1-edge[Q6SER,backwrite,e," ++ suffix :=
      pre_app _ (pre_app _ (self_pre "c43-r1-edge[Q6SER,backwrite,e,"))
    obtain ⟨suffix,he⟩ := hp
    rw [he]
    exact not_headIn_of_sep (by dsimp only [doneE]; decide)
  · have h : ¬HeadIn [doneE] (backwriteResume ++ "") :=
      not_headIn_of_sep (by dsimp only [doneE, backwriteResume]; decide)
    simpa only [String.append_empty] using h

theorem detour_query_not_head (i : Fin detour.length) :
    outputLabel i ≠ Tile.Construction.Orientation.Heads.outputLabel false := by
  unfold outputLabel
  split_ifs with hi
  · exact (evenLabel_ne_edge (.north (.ln false .head 0)) rfl i.val).symm
  · intro he
    have htyped : (Label.backwriteResume : Label) = .north (.ln false .head 0) :=
      evenSpell_injective he
    cases htyped

/-- Framed whole-star ownership followed by the exact source-level inverse. -/
theorem detour_role_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outgoing i)).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel i))) :
    u = Tile.Construction.Frames.Frozen.tile turn
      (cell s b (segStart s b .detour+i.val+1)).2 := by
  have hf' : u (turnJ turn (outgoing i).opposite) =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel i)) := by
    simpa only [turnJ_opp] using hf
  rcases Tile.Construction.Prefix.EvenStationOwnership.star_owned turn _ (detour_role_mem s b hs i)
    (outgoing i) _ (output_face i) (detour_query_evenNs i)
    (outgoing i).opposite u hu hf' with ⟨y,hy,he⟩ | ⟨hdone,_⟩ | ⟨_,_,hhead⟩
  · obtain ⟨hm,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
    exact he.trans (congrArg (Tile.Construction.Frames.Frozen.tile turn)
      (family_output_unique s b hs i y hm hf))
  · exact (detour_query_not_done i hdone).elim
  · exact (detour_query_not_head i hhead).elim

/-- Every successor remains in the original source list; the last one is GUIDE zero. -/
theorem detour_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length) :
    segStart s b .detour+i+1 < (route s b).length := by
  have hfork : (seg s b .fork).length=1 := by
    simp only [seg, spellMoves, List.length_map, List.length_cons, List.length_nil]
  have hlen : (route s b).length =
      (before s b .detour).length + (seg s b .detour).length + (63+1) := by
    rw [route_split s b .detour]
    simp only [List.length_append, after, NativeGeometry.Detour.guide_length, hfork, Nat.add_assoc]
  dsimp only [segStart]
  omega

/-- Every positive contact is the chronological input or the exact next
original even-core source, on that next source's designated input. -/
theorem detour_positive_contact
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .detour+i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .detour+i)) ∨
    (u = Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .detour+i+1)).2 ∧
      e.opposite = turnJ turn (inDir s b (segStart s b .detour+i+1))) := by
  have hs := trigger_of_ordinal s b i hi
  have hi' : i<detour.length := by rwa [segment_length s b hs] at hi
  let j : Fin detour.length := ⟨i,hi'⟩
  obtain ⟨d,rfl⟩ : ∃ d,e=turnJ turn d := ⟨(turnJ turn).symm e,by simp⟩
  obtain ⟨l,hsource,hreceiver⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have hraw : detourTile j d ≠ none := by
    intro hn
    rw [cell_detour s b hs j] at hsource
    change Tile.Construction.Frames.Frozen.tile turn (detourTile j) (turnJ turn d)=some l at hsource
    rw [tile_face,hn] at hsource
    cases hsource
  rcases support j d hraw with hin | hout
  · exact Or.inl (congrArg (turnJ turn) (hin.trans (detour_inDir s b hs j).symm))
  · subst d
    have hsout : Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .detour+i)).2
        (turnJ turn (outgoing j))=some (Tile.Construction.Frames.Frozen.label turn
            (outputLabel j)) := by
      rw [cell_detour s b hs j]
      change Tile.Construction.Frames.Frozen.tile turn (detourTile j) (turnJ turn (outgoing j))=_
      simp only [tile_face, output_face j, Option.map_some]
    have hlabel := Option.some.inj (hsource.symm.trans hsout)
    refine Or.inr ⟨detour_role_output_receiver turn s b hs j u hu
      (hreceiver.trans (congrArg some hlabel)), ?_⟩
    change (turnJ turn (outgoing j)).opposite =
      turnJ turn (outDir s b (segStart s b .detour+i)).opposite
    rw [detour_outDir s b hs j,turnJ_opp]

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStoreReceivers (pre_app self_pre)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

namespace Tile.Construction.Prefix.EvenTailReceivers.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station (forkTile resetKey)

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

open Tile.Construction.Prefix.EvenStoreReceivers (pre_app self_pre)

open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers.Fork

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.Handoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers.Handoff



end

-- source: Tile.Construction.Orientation.OriginGate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OriginGate

open Tile.ATAM Tile.Geometry Tile.Checker Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Row Slot Label PTile Data Mode Kind evalSel)

open Tile.Construction.Family.SelectKeyedRoute (xm xp ym yp zm zp)

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem input_face (j : Fin 4) : tile j (input j)=some
    (Tile.Construction.Family.OriginE.frameLabel j (Tile.Construction.Family.OriginE.tag
        "c43-r1-RET:ret[D,gate]")) := by
  fin_cases j <;> rfl

theorem hin (j : Fin 4) : (tile j (input j)).isSome=true := by rw [input_face];rfl

end Tile.Construction.Orientation.OriginGate



end

-- source: Tile.Construction.Orientation.Oddsel
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Oddsel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Select.Select.Data (occList)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk)

open Tile.Construction.Orientation.SelectOccurrence (Occurrence)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

noncomputable section

namespace Transport

open Tile.Construction.Odd.CbpRegistration.Elbow

open Tile.Construction.Passes.Cbp.StationLinks

theorem chain_pair (l : List Slot) (hc : KChain l)
    (j : Nat) (x y : Slot) (hx : l[j]? = some x) (hy : l[j + 1]? = some y) :
    KLink x y := by
  obtain ⟨hxlt, hxeq⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hylt, hyeq⟩ := List.getElem?_eq_some_iff.mp hy
  have hh := kchain_get l hc j hylt
  simpa only [hxeq, hyeq] using hh

theorem preceding_link {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index ≠ 0) : KLink o.previous o.slot := by
  have hnext : (D.slots o.row.b o.row.bp)[o.index - 1 + 1]? = some o.slot := by
    have heq : o.index - 1 + 1 = o.index := by omega
    simpa only [heq] using o.slot_at
  exact chain_pair _ (G.chain o.row.b o.row.bp)
    (o.index - 1) o.previous o.slot (o.previous_at hi) hnext

theorem input_zero {D : Data} (G : Good D) (o : Occurrence D)
    (hi : o.index = 0) :
    o.sourceTile o.sourcePred = some (D.launchClass, [o.row.s]) := by
  obtain ⟨x, hx, _, hf⟩ := G.head o.row.b o.row.bp
  have ho : (D.slots o.row.b o.row.bp).head? = some o.slot := by
    rw [List.head?_eq_getElem?]
    simpa only [hi] using o.slot_at
  have hxs : x = o.slot := Option.some.inj (hx.symm.trans ho)
  subst x
  rw [o.sourcePred_zero hi]
  change (o.slot.2.1.face zm).map
    (fun f => (f.1, f.2.map (evalSel D.keyOf o.row))) = _
  rw [hf]
  rfl

theorem input_exists {D : Data} (G : Good D) (o : Occurrence D) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l := by
  by_cases hi : o.index = 0
  · exact ⟨_, input_zero G o hi⟩
  · obtain ⟨e, he, F, _, hf⟩ := preceding_link G o hi
    have hd := Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr
      o.previous.1 o.slot.1 e he
    have hp : o.sourcePred = e.opposite := by
      simp only [Occurrence.sourcePred, if_neg hi, hd]
    refine ⟨(F.1, F.2.map (evalSel D.keyOf o.row)), ?_⟩
    rw [hp]
    change (o.slot.2.1.face e.opposite).map _ = _
    rw [hf]
    rfl

theorem new_good (k : Fin 4) : Good (Tile.Construction.Family.Select.oddData k).elbow :=
  good_elbow (odd_wf k)

end Transport

namespace OddOccurrence

variable {k : Fin 4}

theorem input_face (o : OddOccurrence k) :
    o.tile o.pred = (o.sourceTile o.sourcePred).map
      (fun l =>
          Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  unfold tile pred renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Labels.SelExhaustion.σk_symm]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem input_of_source (o : OddOccurrence k) (l : Label)
    (hl : o.sourceTile o.sourcePred = some l) :
    o.tile o.pred = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  rw [o.input_face, hl]
  rfl

theorem source_input_exists (o : OddOccurrence k) :
    ∃ l : Label, o.sourceTile o.sourcePred = some l :=
  Transport.input_exists (Transport.new_good k) o

theorem input_exists (o : OddOccurrence k) :
    ∃ l : String, o.tile o.pred = some l := by
  obtain ⟨l, hl⟩ := o.source_input_exists
  exact ⟨_, o.input_of_source l hl⟩

end OddOccurrence

namespace OddSupport

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

end OddSupport

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OddHead

open Tile.Construction.Orientation.SelectOddExtras (sourceHead sourceBlank source_input)

open Tile.Construction.Family.SelectKeyedRoute (Key)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

theorem rendered_face (k : Fin 4) (v : Tile.Construction.Select.Select.PTile)
    (d : Direction 3) :
    renderSelect k true v (σk k d) =
      (v d).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (Tile.Construction.Family.SelectSpelling.spell k (true, l))) := by
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def]

theorem input_face (k : Fin 4) (key : Key) :
    tile k key (pred k) = some (inputLabel k key) := by
  rw [tile, pred, rendered_face, source_input] <;> rfl

end OddHead

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station _ o => Option.isSome_iff_exists.mpr o.input_exists
  | .head k key => by
      change (OddHead.tile k key (OddHead.pred k)).isSome = true
      rw [OddHead.input_face]
      rfl

end

end Tile.Construction.Orientation.Oddsel



end

-- source: Tile.Construction.Orientation.Tdm
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

open Tile.Construction.Orientation.Projection (positive_faces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem delayChild_mem (u : PhysicalTile 3 String) (e : Direction 3)
    (h : DelayChild u e) : u ∈ starInventory.stock := by
  rcases h with ⟨f, mu, p, rfl, _⟩
  have member :
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
        (Tile.Construction.Passes.Delay.Driver.luTile mu p
            Tile.Construction.Passes.Delay.Control.initial) ∈
      starInventory.fibre zm
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p Tile.Construction.Passes.Delay.Control.initial 3)) f)) := by
    rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre]
    exact Finset.mem_singleton_self _
  exact (Tile.Construction.Family.Inventory.mem_fibre.mp member).1

namespace StationOwner

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end StationOwner

end Tile.Construction.Orientation.Tdm



end

-- source: Tile.Construction.Orientation.Delay
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Delay

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.Stage.J (refDly)

open Tile.Construction.Passes.Delay.DepositFBoundary (dlyRenderedTile)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem station_input_of_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) (d : Direction 3)
    (h : nbr ((stationList μ p s b)[i.val]'i.isLt).1 d =
      stationPrior μ p s b i) : stationInput μ p s b i = d :=
  Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ h

theorem station_input_zero (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (h : 0 < (stationList μ p s b).length) :
    stationInput μ p s b ⟨0,h⟩ = zm := by
  apply station_input_of_geometry
  funext axis
  fin_cases axis <;> rfl

theorem lu_index_tile (μ : Mode) (p : Parity) (s : DState) :
    nativeTile (.inl (lu_index μ p s)) =
      Tile.Construction.Passes.Delay.Reader.readerTile μ p s false .lu := rfl

theorem lu_index_input (μ : Mode) (p : Parity) (s : DState) :
    nativeInput (.inl (lu_index μ p s)) = zm :=
  station_input_zero μ p s false _

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Guide Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

end StationSupport

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Station

end StationSupport

theorem rot_zm (j : Fin 4) : rot j zm = zm := by fin_cases j <;> rfl

namespace DecisionFork

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

end DecisionFork

namespace Travel

open Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.Construction.Travel.TrvStationOrient (strTile)

open Tile.Construction.Passes.Lift.Lift1J (Ent readerTileL)

open Tile.Construction.Travel.J (entsT)

open Tile.Construction.Travel.TrvControl (written)

end Travel

/-- **The TDM block's first-DELAY child is a source of this block.**  The exact first repaired
DELAY tile `dlyRenderedTile f (luTile mu p initial)` is the native LU occurrence of the station
index zero, whose designated input is `zm`; this is the `DelayChild` handoff proved by
`Tile.Construction.Orientation.Tdm` (row 23). -/
theorem delayChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : Tile.Construction.Orientation.Tdm.DelayChild u e) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  obtain ⟨f, mu, p, hu, hd⟩ := h
  have hmem : dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile mu p
          Tile.Construction.Passes.Delay.Control.initial)
      ∈ starInventory.stock :=
    Tile.Construction.Orientation.Tdm.delayChild_mem _ _ ⟨f, mu, p, rfl, hd⟩
  refine ⟨.native f ⟨.inl (lu_index mu p Tile.Construction.Passes.Delay.Control.initial), ?_⟩, ?_,
      ?_⟩
  · simpa only [InStar, lu_index_tile, Tile.Construction.Passes.Delay.Driver.luTile] using hmem
  · show dlyRenderedTile f (nativeTile (.inl (lu_index mu p
      Tile.Construction.Passes.Delay.Control.initial))) = u
    rw [hu, lu_index_tile, Tile.Construction.Passes.Delay.Driver.luTile]
  · show e.opposite = rot f (nativeInput (.inl (lu_index mu p
      Tile.Construction.Passes.Delay.Control.initial)))
    rw [lu_index_input, rot_zm]
    exact hd

theorem ofRetained_tile (s : Tile.Construction.Orientation.DelayRetained.Src) :
    tileRaw (ofRetained s) = Tile.Construction.Orientation.DelayRetained.tileRaw s := by
  cases s <;> rfl

theorem ofRetained_input (s : Tile.Construction.Orientation.DelayRetained.Src) :
    input (ofRetained s) = Tile.Construction.Orientation.DelayRetained.input s := by
  cases s <;> rfl

end

end Tile.Construction.Orientation.Delay



end

-- source: Tile.Construction.Orientation.DepositBlock
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.DepositBlock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock starInventory E N
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Platform.Construction.simulator

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true := by
  intro s
  exact congrArg Option.isSome
    (Tile.Construction.Orientation.Deposit.input_face s.a s.turn s.i)

/-- Preserve the original complete child tile and designated input for each
of the three source-specified exit constructors. -/
theorem exit_src (s : Src)
    (child : Tile.Construction.Orientation.Deposit.Exit s.a s.turn s.i) :
    (∃ s' : Src, tileRaw s' = child.tile ∧ input s' = child.input) ∨
    (∃ s' : Tile.Construction.Orientation.Delay.Src,
      Tile.Construction.Orientation.Delay.tileRaw s' = child.tile ∧
      Tile.Construction.Orientation.Delay.input s' = child.input) := by
  cases child with
  | internal next =>
      exact Or.inl
        ⟨⟨s.a, s.turn, ⟨s.i.val + 1, next⟩⟩, rfl, rfl⟩
  | tail ph bit first hk last =>
      have hc :
          Tile.Construction.Passes.Delay.West.continuing (keyOf s.a.2.2.val) = true := by
        change Tile.Construction.Passes.Delay.West.continuing (key s.a) = true
        simp only [hk, Tile.Construction.Passes.Delay.West.continuing]
      refine Or.inr
        ⟨Tile.Construction.Orientation.Delay.ofRetained
          (.tailFork s.a.1 s.a.2.1 s.a.2.2.val hc s.turn), ?_, ?_⟩
      · exact Tile.Construction.Orientation.Delay.ofRetained_tile
          (.tailFork s.a.1 s.a.2.1 s.a.2.2.val hc s.turn)
      · exact Tile.Construction.Orientation.Delay.ofRetained_input
          (.tailFork s.a.1 s.a.2.1 s.a.2.2.val hc s.turn)
  | travel ph bit first hk last =>
      exact Or.inr
        ⟨.travelLU ((1 : Fin 4) + s.turn) s.a.1
          (uniformLaunch s.a.2.1 ph), rfl, rfl⟩

theorem case : ∀ s : Src, Case s := by
  intro s u e hu hpos
  rcases Tile.Construction.Orientation.Deposit.positive_contact
      s.a s.turn s.i u e hu hpos with hback | ⟨child, ht, hi⟩
  · exact Or.inl hback.1
  · rcases exit_src s child with ⟨s', htile, hinput⟩ |
        ⟨s', htile, hinput⟩
    · exact Or.inr (Or.inl
        ⟨s', htile.trans ht.symm, hi.trans hinput.symm⟩)
    · exact Or.inr (Or.inr
        ⟨s', htile.trans ht.symm, hi.trans hinput.symm⟩)

end Tile.Construction.Orientation.DepositBlock



end

-- source: Tile.Construction.Orientation.Prefixe
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Prefixe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.stationPiece
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.seg
      Tile.Construction.Prefix.EvenRoute.segStart

/-- Every in-range occurrence belongs to one of the nine original segments.
This is an arithmetic partition of concatenated list lengths. -/
theorem segment_of_index (s : State) (b : Bool) (k : Nat)
    (hk : k < (route s b).length) :
    ∃ X : Seg, ∃ i : Nat, i < (seg s b X).length ∧ k = segStart s b X + i := by
  have hlen := congrArg List.length (route_eq s b)
  simp only [List.length_append] at hlen
  by_cases h0 : k < segStart s b .reader + (seg s b .reader).length
  · refine ⟨.reader, k - segStart s b .reader, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h1 : k < segStart s b .store + (seg s b .store).length
  · refine ⟨.store, k - segStart s b .store, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h2 : k < segStart s b .double + (seg s b .double).length
  · refine ⟨.double, k - segStart s b .double, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h3 : k < segStart s b .ret + (seg s b .ret).length
  · refine ⟨.ret, k - segStart s b .ret, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h4 : k < segStart s b .lo + (seg s b .lo).length
  · refine ⟨.lo, k - segStart s b .lo, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h5 : k < segStart s b .marker + (seg s b .marker).length
  · refine ⟨.marker, k - segStart s b .marker, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h6 : k < segStart s b .detour + (seg s b .detour).length
  · refine ⟨.detour, k - segStart s b .detour, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  by_cases h7 : k < segStart s b .guide + (seg s b .guide).length
  · refine ⟨.guide, k - segStart s b .guide, ?_, ?_⟩ <;>
      simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega
  refine ⟨.fork, k - segStart s b .fork, ?_, ?_⟩ <;>
    simp only [segStart, before, List.length_nil, List.length_append] at * <;> omega

section Reader

open Tile.Construction.Prefix.ReaderSchedule (Edge ordinal out targetRole)

open Tile.Construction.Prefix.EvenReaderGeometry Tile.Construction.Prefix.EvenReaderRoute

open Tile.Construction.Prefix.EvenReaderReceivers

end Reader

section Return

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (returnFirst returnFirst_position)

open Tile.Construction.Prefix.EvenDoubleReturnReceivers

end Return

/-- Every source has its authentic, nonblank designated input. -/
theorem hin (s : Src) : (tileRaw s (input s)).isSome = true := by
  obtain ⟨X, i, hi, hk⟩ := segment_of_index s.state s.bit s.index.val s.index.isLt
  have hn : (cell s.state s.bit s.index.val).2
      (inDir s.state s.bit s.index.val) ≠ none := by
    rw [hk]
    exact segment_input_nonblank s.state s.bit X i hi
  rw [tileRaw, input, tile_face]
  cases hv : (cell s.state s.bit s.index.val).2 (inDir s.state s.bit s.index.val) with
  | none => exact (hn hv).elim
  | some l => rfl

/-- Every station contains its first reader occurrence. -/
theorem zero_bound (s : State) (b : Bool) : 0 < (route s b).length := by
  have hi : 0 < (seg s b .reader).length := by
    rw [Tile.Construction.Prefix.EvenReaderReceivers.reader_length]
    omega
  simpa only [Tile.Construction.Prefix.EvenReaderReceivers.reader_start_index, Nat.add_zero]
    using segStart_le s b .reader 0 hi

/-- The FORK launch is the actual next-state, false-bit LU occurrence. -/
theorem fork_launch_cell (s : State) (b : Bool) :
    (cell (step s b).2 false 0).2 = Tile.Construction.Prefix.EvenTailReceivers.Fork.nextTile s
        b := by
  have h := Tile.Construction.Prefix.EvenReaderGeometry.reader_current (step s b).2 false
    Tile.Construction.Prefix.ReaderSchedule.Edge.lu
  exact congrArg Prod.snd h

/-- The nine checked receivers supply a closed clause at every segment ordinal. -/
theorem segment_case (turn : Fin 4) (s : State) (b : Bool) (X : Seg)
    (i : Nat) (hi : i < (seg s b X).length) : Case (ofSegment turn s b X i hi) := by
  intro u e hu hp
  cases X with
  | reader =>
      rcases Tile.Construction.Prefix.EvenReaderReceivers.reader_positive_contact
        turn s b i hi u e hu hp with hin | ⟨c, _, ht, hd⟩
      · exact Or.inl hin
      · have hic : i < (seg s c .reader).length := by
          simpa only [Tile.Construction.Prefix.EvenReaderReceivers.reader_length] using hi
        exact Or.inr (Or.inl
          ⟨⟨turn, s, c, ⟨segStart s c .reader + i + 1,
            Tile.Construction.Prefix.EvenReaderReceivers.reader_next_bound s c i hic⟩⟩, ht.symm,
                hd⟩)
  | store =>
      rcases Tile.Construction.Prefix.EvenStoreReceivers.store_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .store + i + 1,
            Tile.Construction.Prefix.EvenStoreReceivers.store_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | double =>
      rcases Tile.Construction.Prefix.EvenDoubleReturnReceivers.double_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .double + i + 1,
            Tile.Construction.Prefix.EvenDoubleReturnReceivers.double_next_bound s b i hi⟩⟩,
                ht.symm, hd⟩)
  | ret =>
      rcases Tile.Construction.Prefix.EvenDoubleReturnReceivers.return_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .ret + i + 1,
            Tile.Construction.Prefix.EvenDoubleReturnReceivers.return_next_bound s b i hi⟩⟩,
                ht.symm, hd⟩)
  | lo =>
      rcases Tile.Construction.Prefix.EvenLoMarkerReceivers.lo_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .lo + i + 1,
            Tile.Construction.Prefix.EvenLoMarkerReceivers.lo_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | marker =>
      rcases Tile.Construction.Prefix.EvenLoMarkerReceivers.marker_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .marker + i + 1,
            Tile.Construction.Prefix.EvenLoMarkerReceivers.marker_next_bound s b i hi⟩⟩, ht.symm,
                hd⟩)
  | detour =>
      rcases Tile.Construction.Prefix.EvenTailReceivers.detour_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .detour + i + 1,
            Tile.Construction.Prefix.EvenTailReceivers.detour_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | guide =>
      rcases Tile.Construction.Prefix.EvenTailReceivers.guide_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl
          ⟨⟨turn, s, b, ⟨segStart s b .guide + i + 1,
            Tile.Construction.Prefix.EvenTailReceivers.guide_next_bound s b i hi⟩⟩, ht.symm, hd⟩)
  | fork =>
      rcases Tile.Construction.Prefix.EvenTailReceivers.fork_positive_contact
        turn s b i hi u e hu hp with hin | ⟨ht, hd⟩ | ⟨_, hs⟩
      · exact Or.inl hin
      · refine Or.inr (Or.inl
          ⟨⟨turn, (step s b).2, false, ⟨0, zero_bound (step s b).2 false⟩⟩, ?_, hd⟩)
        change Tile.Construction.Frames.Frozen.tile turn (cell (step s b).2 false 0).2 = u
        rw [fork_launch_cell]
        exact ht.symm
      · exact Or.inr (Or.inr hs)

/-- Unconditional full-block contact law. No caller-supplied segment laws. -/
theorem case (s : Src) : Case s := by
  intro u e hu hp
  obtain ⟨X, i, hi, hk⟩ := segment_of_index s.state s.bit s.index.val s.index.isLt
  have hp' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile s.turn (cell s.state s.bit
          (segStart s.state s.bit X + i)).2)
      u e := by
    simpa only [tileRaw, hk] using hp
  change e = turnJ s.turn (inDir s.state s.bit s.index.val) ∨
    (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ ExternalChild u e
  rw [hk]
  exact segment_case s.turn s.state s.bit X i hi u e hu hp'

end Tile.Construction.Orientation.Prefixe



end

-- source: Tile.Construction.Orientation.Trv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedVariables false

namespace Tile.Construction.Orientation.Trv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

open Tile.Construction.Travel.TrvKey (Key)

open Tile.Construction.Family.SelectKeyedRoute (Port Role)

open Tile.Construction.Passes.Lift.Lift1J (Ent)

open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Orientation.Projection (positive_faces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tileRaw_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    tileRaw (.station f p s b en hen hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile p s
          b en) := rfl

theorem tileRaw_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    tileRaw (.role f p k r hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.roleTile p
          k r) := rfl

theorem tileRaw_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    tileRaw (.tail f p k hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.tail0Tile
          p k) := rfl

theorem input_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    input (.station f p s b en hen hmem) = Tile.Construction.Travel.TrvStationOrient.rot f en.ind :=
        rfl

theorem input_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    input (.role f p k r hmem) = Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Travel.TrvComponentOrient.inR r) :=
  rfl

theorem input_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    input (.tail f p k hmem) = Tile.Construction.Travel.TrvStationOrient.rot f ym := rfl

/-- A frame sends the source face `d` to the framed face `rot f d`, with the framed label. -/
theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f d) =
      (T d).map (Tile.Construction.Frames.Frozen.label f) := by
  change Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val) d) = _
  rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]

/-- Framing preserves nonblankness of a face. -/
theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f
        d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f p s b en hen _ => by
      rw [tileRaw_station, input_station, frozen_isSome]
      exact Tile.Construction.Travel.TrvStationOrient.in_some p s b en hen.out
  | .role f p k r _ => by
      rw [tileRaw_role, input_role, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.role_in p k r]
      rfl
  | .tail f p k _ => by
      rw [tileRaw_tail, input_tail, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.tail0_ym]
      rfl

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward)

open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing)

open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell)

open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free)

end Tile.Construction.Orientation.Trv



end

-- source: Tile.Construction.Orientation.Closure
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Closure

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .base s => Tile.Construction.Orientation.OrientationCertificate.hin s
  | .oddsel s => Tile.Construction.Orientation.Oddsel.hin s
  | .trv s => Tile.Construction.Orientation.Trv.hin s
  | .deposit s => Tile.Construction.Orientation.DepositBlock.hin s
  | .originGate j => Tile.Construction.Orientation.OriginGate.hin j
  | .q6e s => Tile.Construction.Orientation.Prefixe.hin s

/-- Every Q6E external child is already an even-splice source in the base sum. -/
theorem externalChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : Tile.Construction.Orientation.Prefixe.ExternalChild u e) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨s, ht, hi⟩ := h
  exact ⟨.base (.even s), ht, hi⟩

theorem trv_case (s : Tile.Construction.Orientation.Trv.Src) : SumCase (.trv s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Trv.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hD | ⟨s', ht, hi⟩ | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.trv s', ht, hi⟩
  · obtain ⟨s', ht, hi⟩ := Tile.Construction.Orientation.Delay.delayChild_src u e hD
    exact Or.inr ⟨.base (.delayFull s'), ht, hi⟩
  · exact Or.inr ⟨.base (.tdm s'), ht, hi⟩
  · exact Or.inr ⟨.base (.tdn s'), ht, hi⟩

theorem deposit_case (s : Tile.Construction.Orientation.DepositBlock.Src) :
    SumCase (.deposit s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.DepositBlock.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.deposit s', ht, hi⟩
  · exact Or.inr ⟨.base (.delayFull s'), ht, hi⟩

/-- The full Q6E contact law closes inside the extended source sum. -/
theorem sumCase_q6e (s : Tile.Construction.Orientation.Prefixe.Src) : SumCase (.q6e s) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.Prefixe.case s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hE
  · exact Or.inl h
  · exact Or.inr ⟨.q6e s', ht, hi⟩
  · exact Or.inr (externalChild_src u e hE)

theorem sumCase_of_open (hL : LaunchOpen) (hG : GateChildOpen) :
    ∀ s : Src, SumCase s
  | .base s => base_case hL s
  | .oddsel s => oddsel_case s
  | .trv s => trv_case s
  | .deposit s => deposit_case s
  | .originGate j => originGate_case hG j
  | .q6e s => sumCase_q6e s

theorem existsCertificate_of_open_proof (hL : LaunchOpen) (hG : GateChildOpen) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate :=
  existsCertificate_of_sumCase (sumCase_of_open hL hG)

end Tile.Construction.Orientation.Closure



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Closure in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead) in
theorem solution :
    ∀ (hL : LaunchOpen) (hG : GateChildOpen),
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate :=
  @Tile.Construction.Orientation.Closure.existsCertificate_of_open_proof
end
