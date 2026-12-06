-- Prove2me | solution 1 for Tile.Construction.Prefix.EvenLoMarkerReceivers.marker_positive_contact
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:00:14.280146+00:00
-- url     : https://prove2.me/submissions/f201075a-815b-4540-8a56-906c07c06976

import Definitions.hex_f9.hex_83.Def_Tile_Construction_Prefix_PrefixeTypedEven
import Theorems.hex_f2.hex_51.Thm_Tile_Construction_Prefix_EvenStationOwnership_star_owned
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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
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
import Init.Data.Sum.Basic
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
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Family.OwnedSplit (macro-body dependencies)
section

namespace Tile.Construction.Family.OwnedSplit

theorem toString_zero : toString (0 : Nat) = "0" := rfl

theorem toString_one : toString (1 : Nat) = "1" := rfl

end Tile.Construction.Family.OwnedSplit

end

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

/-- Exact marker source identity, retaining all ninety roles. Only the new
one-cell LO-to-role-zero segment is reduced; the other segments stay opaque. -/
theorem marker_source_segments :
    Tile.Construction.Prefix.Tail.markerPoints =
      (markerCorners.zip markerCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  rfl

/-- The sixty-three guide roles and their fork are exactly the half-open source
segments after LO. This identity leaves the segment interpolator opaque. -/
theorem guide_source_segments :
    Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
      (guideCorners.zip guideCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  exact polyline_drop_one_eq_pairSegments guideCorners

/-- Nine marker segment boxes are disjoint, including the preserved role-zero
segment. This finite check is over source corners, not ninety source cells. -/
theorem marker_segments_apart :
    (markerCorners.zip markerCorners.tail).Pairwise SegmentApart := by decide

/-- Twelve guide segment boxes are disjoint, including the final fork. -/
theorem guide_segments_apart :
    (guideCorners.zip guideCorners.tail).Pairwise SegmentApart := by decide

/-- The actual ninety-cell marker source path has no repeated position. This
supplies the prefix-freshness invariant for its post-LO route. -/
theorem markerPoints_nodup : Tile.Construction.Prefix.Tail.markerPoints.Nodup := by
  rw [marker_source_segments]
  exact pairSegments_nodup _ marker_segments_apart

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

/-- Finite checks are over the nine source waypoint pairs, never stock rows. -/
theorem marker_goodSegments :
    GoodSegments (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
      Tile.Construction.Prefix.PathGeometry.markerCorners.tail) := by decide

theorem markerPoints_chain : Chain Tile.Construction.Prefix.Tail.markerPoints := by
  have hc := flatMap_axisSegment_chain _ marker_goodSegments
  have he : Tile.Construction.Prefix.Tail.markerPoints =
      (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
        Tile.Construction.Prefix.PathGeometry.markerCorners.tail).flatMap
          (fun ab => axisSegment ab.1 ab.2) := by
    rw [← Tile.Construction.Prefix.PathGeometry.polyline_drop_one_eq_pairSegments]
    rfl
  rw [he]
  exact hc

theorem marker_indexed_geometry (j : Nat) (hj : j + 1 < 90) :
    let q := Tile.Construction.Prefix.Tail.markerPoint ⟨j,by omega⟩
    let r := Tile.Construction.Prefix.Tail.markerPoint ⟨j+1,hj⟩
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hl := chain_indexed Tile.Construction.Prefix.Tail.markerPoints markerPoints_chain j
    (by simpa [Tile.Construction.Prefix.Tail.marker_length] using hj)
  exact ⟨Link.geometry hl,hl.2.2.2⟩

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

theorem raw_pure (s : State) (b : Bool) (role : Role) : PureE (rawTile false s b role) := by
  intro e l h
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl⟩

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

theorem loTail_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail false s b) : PureE t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals exact pure_tile2 (by exact rfl) (by exact rfl)

end Tile.Construction.Prefix.PrefixeTypedEven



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

/-- A simple adjacent source chain cannot immediately reverse direction: its
predecessor and successor occur at distinct source indices. -/
theorem chain_noUturn (xs : List Pt)
    (hc : Tile.Construction.Prefix.PolylineAdjacency.Chain xs) (hn : xs.Nodup)
    (j : Nat) (hj : j + 2 < xs.length) :
    toward (xs[j+1]'(by omega)) (xs[j]'(by omega)) ≠
      toward (xs[j+1]'(by omega)) (xs[j+2]'hj) := by
  have hl := Tile.Construction.Prefix.PolylineAdjacency.chain_indexed xs hc j (by omega)
  have hr := Tile.Construction.Prefix.PolylineAdjacency.chain_indexed xs hc (j+1) (by omega)
  have hprev := Tile.Construction.Prefix.PolylineAdjacency.Link.geometry hl
  have hnext := Tile.Construction.Prefix.PolylineAdjacency.Link.geometry hr
  change nbr (pos (xs[j]'(by omega)).1 (xs[j]'(by omega)).2.1
      (xs[j]'(by omega)).2.2)
    (toward (xs[j]'(by omega)) (xs[j+1]'(by omega))) =
    pos (xs[j+1]'(by omega)).1 (xs[j+1]'(by omega)).2.1
      (xs[j+1]'(by omega)).2.2 at hprev
  change nbr (pos (xs[j+1]'(by omega)).1 (xs[j+1]'(by omega)).2.1
      (xs[j+1]'(by omega)).2.2)
    (toward (xs[j+1]'(by omega)) (xs[j+2]'hj)) =
    pos (xs[j+2]'hj).1 (xs[j+2]'hj).2.1 (xs[j+2]'hj).2.2 at hnext
  have hrev := hl.2.2.2
  intro he
  have hback :
      nbr (pos (xs[j+1]'(by omega)).1 (xs[j+1]'(by omega)).2.1
        (xs[j+1]'(by omega)).2.2)
        (toward (xs[j+1]'(by omega)) (xs[j]'(by omega))) =
      pos (xs[j]'(by omega)).1 (xs[j]'(by omega)).2.1
        (xs[j]'(by omega)).2.2 := by
    rw [hrev,← hprev]
    exact nbr_nbr_opposite _ _
  rw [he] at hback
  have hp : xs[j]'(by omega) = xs[j+2]'hj := pt_of_pos_eq (hback.symm.trans hnext)
  have hi := hn.getElem_inj_iff.mp hp
  omega

theorem marker_noUturn (j : Fin 90) (hj : j.val + 1 < 90) :
    toward (markerPoint j) (markerPrev j) ≠
      toward (markerPoint j) (markerNext j) := by
  by_cases hz : j.val = 0
  · have he : j = 0 := Fin.ext hz
    subst j
    decide
  · have h := chain_noUturn markerPoints
      Tile.Construction.Prefix.PolylineAdjacency.markerPoints_chain
      Tile.Construction.Prefix.PathGeometry.markerPoints_nodup (j.val-1)
      (by simpa [marker_length] using (show j.val - 1 + 2 < 90 by omega))
    have he1 : j.val - 1 + 1 = j.val := by omega
    have he2 : j.val - 1 + 2 = j.val + 1 := by omega
    simp only [he1,he2] at h
    have hp : markerPrev j = markerPoint ⟨j.val-1,by omega⟩ := by
      simp [markerPrev,hz]
    have hn : markerNext j = markerPoint ⟨j.val+1,hj⟩ := by
      simp [markerNext,hj]
    rw [hp,hn]
    exact h

/-- Exact source glue on every marker interior output face. -/
theorem marker_edge_output (s : State) (b : Bool) (j : Fin 90)
    (hj : j.val + 1 < 90) :
    (markerCell s b j).2
      (toward (markerPoint j) (markerNext j)) =
      some (.markEdge true (step s b).2 j.val) := by
  change markerTile true (step s b).2 j
    (toward (markerPoint j) (markerNext j)) = _
  have hd : toward (markerPoint j) (markerNext j) ≠
      toward (markerPoint j) (markerPrev j) := (marker_noUturn j hj).symm
  simp [markerTile,hd,markerOutgoing,hj]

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

-- source: Tile.Construction.Family.OwnedFamOddHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

/-- **Every Q6SER state name begins with `Q6SER.`.** -/
theorem sourceName_stem (s : State) : ∃ r, sourceName s = "Q6SER." ++ r := by
  have key : HeadIn ["Q6SER."] (sourceName s) := by
    cases s <;> simp only [sourceName, ← String.append_assoc, String.reduceAppend] <;> ((
                                                                                           repeat (first
                                                                                               | (exact headIn_of_any (by decide))
                                                                                               | apply HeadIn.append)))
  obtain ⟨p, hp, t, ht⟩ := key
  rcases List.mem_singleton.mp hp with rfl
  refine ⟨String.ofList t, ?_⟩
  calc sourceName s = String.ofList (sourceName s).toList := (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

end Tile.Construction.Family.OwnedFamOddHeads



end

-- source: Tile.Construction.Prefix.EvenStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationHeads

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads (sourceName_stem)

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

/-- **An even north port is the launch port or is spelled under the station heads.** -/
theorem north_split (g : NorthPort) (h : NorthEven g) :
    (∃ n, g = .lo false .head n) ∨ EvenNs (northPortSpell g) := by
  cases g with
  | lo p s n =>
    dsimp only [NorthEven] at h
    subst h
    cases s with
    | head => exact Or.inl ⟨n, rfl⟩
    | _ =>
      right
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
              sourceName]
           simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
             ← String.append_assoc, String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | ln p s i =>
    dsimp only [NorthEven] at h
    subst h
    cases s with
    | head =>
      obtain ⟨iv, hi⟩ := i
      have hv : iv = 0 ∨ iv = 1 := by omega
      right
      rcases hv with rfl | rfl
      · ((
            (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
                sourceName]
             simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
               ← String.append_assoc, String.reduceAppend]
             (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
                 repeat (first
                     | (exact evenNs_of_chars (by decide +kernel))
                     | apply HeadIn.append))))))
      · ((
            (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
                sourceName]
             simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
               ← String.append_assoc, String.reduceAppend]
             (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
                 repeat (first
                     | (exact evenNs_of_chars (by decide +kernel))
                     | apply HeadIn.append))))))
    | _ =>
      right
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
              sourceName]
           simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
             ← String.append_assoc, String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    right
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    right
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))

/-- The wrapped even north ports are spelled under the wrapped station heads. -/
theorem wrapped_ns (g : NorthPort) (h : NorthEven g) :
    EvenNs (labelSpell (.downDown (.north g))) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))

theorem backwriteIn_found :
    (headsChars.any fun c => c.isPrefixOf Tile.Construction.Prefix.EvenStation.backwriteIn.toList) =
        true := by
  decide +kernel

theorem backwriteResume_found :
    (headsChars.any fun c =>
      c.isPrefixOf Tile.Construction.Prefix.EvenStation.backwriteResume.toList) = true := by
  decide +kernel

theorem complete_found :
    (headsChars.any fun c =>
      c.isPrefixOf (labelSpell (.resetStart false .complete)).toList) = true := by
  decide +kernel

theorem backwriteIn_ns : EvenNs Tile.Construction.Prefix.EvenStation.backwriteIn :=
  evenNs_of_chars backwriteIn_found

theorem backwriteResume_ns : EvenNs Tile.Construction.Prefix.EvenStation.backwriteResume :=
  evenNs_of_chars backwriteResume_found

/-- **The even spelling of an even typed label is the launch port or lies under the station
heads.** -/
theorem evenSpell_split (l : Label) (h : EvenL l) :
    (∃ n, l = .north (.lo false .head n)) ∨ EvenNs (Tile.Construction.Prefix.EvenStation.evenSpell
        l) := by
  cases l with
  | north g =>
    rcases north_split g h with ⟨n, rfl⟩ | h'
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr h'
  | downDown g =>
    right
    cases g with
    | north g' => exact wrapped_ns g' h
    | _ => exact False.elim h
  | entryRoute => exact False.elim h
  | guide p s port =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    cases port
    · change EvenNs (labelSpell (.guide false s .entrance))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
    · rename_i i
      change EvenNs (labelSpell (.guide false s (.edge i)))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
    · change EvenNs (labelSpell (.guide false s .fork))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | resetStart p key =>
    replace h : p = false := h
    subst h
    right
    cases key with
    | complete =>
      change EvenNs (labelSpell (.resetStart false .complete))
      exact evenNs_of_chars complete_found
    | dormant s =>
      obtain ⟨r, hr⟩ := sourceName_stem s
      change EvenNs (labelSpell (.resetStart false (.dormant s)))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | doubleIn p s b =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleIn false s b))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | doubleOut p s b =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleOut false s b))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | doubleEdge p s b i =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleEdge false s b i))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | markIn p s =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.markIn false s))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | markEdge p s i =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.markEdge false s i))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | backwriteIn => exact Or.inr backwriteIn_ns
  | backwriteEdge i => exact False.elim h
  | backwriteResume => exact Or.inr backwriteResume_ns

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

/-- Every face label of a detour tile is the entry port, the resume port, or an edge. -/
theorem detour_face (i : Fin detour.length) (d : Direction 3) (L : String)
    (h : detourTile i d = some L) :
    L = backwriteIn ∨ L = backwriteResume ∨ ∃ j, L = backwriteEdge j := by
  unfold detourTile at h
  split_ifs at h <;> cases h <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨_, rfl⟩)

end Tile.Construction.Prefix.EvenRoute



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

theorem pos_eq_iff (x y z x' y' z' : Int) :
    pos x y z = pos x' y' z' ↔ x=x' ∧ y=y' ∧ z=z' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0,
      by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem wrap_pair (s : State) (d e : Direction 3) (l m : Label) :
    wrapNative s (tile2 d l e m) = tile2 d (wrapped s l) e (wrapped s m) := by
  funext f
  cases h : hasTail s <;> by_cases hd : f=d <;> by_cases he : f=e <;>
    simp [wrapNative,wrapped,h,tile2,hd,he] <;> split_ifs <;> rfl

theorem finRange_map_prefix {α : Type} (n : Nat) (hn : 0<n) (f : Fin n → α) :
    ∃ rest, (List.finRange n).map f=f ⟨0,hn⟩::rest := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ,List.map_cons]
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

theorem base_lit : ∃ r, "c43-r1-north[north17[base," = "c43-r1-north[" ++ r :=
  ⟨"north17[base,", by decide⟩

theorem bridge_lit : ∃ r, "c43-r1-north[north17[bridge," = "c43-r1-north[" ++ r :=
  ⟨"north17[bridge,", by decide⟩

theorem north_prefix (g : NorthPort) :
    ∃ suffix, northPortSpell g="c43-r1-north["++suffix := by
  cases g with
  | bridge tr number outgoing =>
    exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ bridge_lit)))))
  | _ => exact pre_app _ (pre_app _ base_lit)

end Tile.Construction.Prefix.EvenStoreReceivers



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

open Tile.Construction.Prefix.EvenStoreReceivers (pre_app self_pre north_prefix)

theorem Good.even {l : Label} (h : Good l) : Tile.Construction.Prefix.PrefixeTypedEven.EvenL l := by
  cases h <;> first | exact rfl | exact True.intro

theorem Good.not_launch {l : Label} (h : Good l) (n : Nat) :
    l ≠ .north (.lo false .head n) := by
  intro he
  cases h with
  | lo q m hq => cases he; exact hq rfl
  | wrappedLo q m => cases he
  | markIn q => cases he
  | markEdge q m => cases he
  | guide q => cases he
  | backwriteIn => cases he

theorem Good.evenNs {l : Label} (h : Good l) : EvenNs (evenSpell l) := by
  rcases Tile.Construction.Prefix.EvenStationHeads.evenSpell_split l h.even with ⟨n, he⟩ | hn
  · exact (h.not_launch n he).elim
  · exact hn

theorem not_done_of_prefix {p l : String}
    (hp : ∃ suffix, l = p ++ suffix) (hsep : Sep p [doneE]) :
    ¬ HeadIn [doneE] l := by
  obtain ⟨suffix, rfl⟩ := hp
  exact not_headIn_of_sep hsep

theorem Good.not_done {l : Label} (h : Good l) :
    ¬ HeadIn [doneE] (evenSpell l) := by
  cases h with
  | lo q n hq =>
    exact not_done_of_prefix (north_prefix (.lo false q n))
      (by dsimp only [doneE]; decide)
  | wrappedLo q n =>
    apply not_done_of_prefix (p := "z9-down[z9-down[")
    · exact ⟨northPortSpell (.lo false q n) ++ "]]", String.append_assoc⟩
    · dsimp only [doneE]
      decide
  | markIn q =>
    exact not_done_of_prefix
      (pre_app _ (pre_app _ (self_pre "c43-r1-Q6SEAL-mark[")))
      (by dsimp only [doneE]; decide)
  | markEdge q n =>
    exact not_done_of_prefix
      (pre_app _ (pre_app _ (pre_app _ (pre_app _
        (self_pre "c43-r1-edge[Q6SEAL,mark,")))))
      (by dsimp only [doneE]; decide)
  | guide q =>
    exact not_done_of_prefix
      (pre_app _ (pre_app _ (pre_app _ (pre_app _
        (self_pre "c43-r1-guide-in[")))))
      (by dsimp only [doneE]; decide)
  | backwriteIn =>
    exact not_done_of_prefix
      (self_pre Tile.Construction.Prefix.EvenStation.backwriteIn)
      (by dsimp only [Tile.Construction.Prefix.EvenStation.backwriteIn, doneE]; decide)

theorem Good.not_head {l : Label} (h : Good l) :
    evenSpell l ≠ Tile.Construction.Orientation.Heads.outputLabel false := by
  intro he
  have typed : l = .north (.ln false .head 0) := evenSpell_injective he
  cases h <;> cases typed

end Tile.Construction.Prefix.EvenLoMarkerReceivers.OutputLabels

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

theorem lo_shift (w : Bool) (x : Int) :
    northShift (sourceStoreY w) (pos x 1 0) = pos x 1 0 := by
  cases w <;> rfl

theorem lo_native_first (s : State) (b : Bool) :
    nativeLoTile false s b (pos 5 1 0)
      (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1))) = lo_tile s b .first := by
  have hp : pos 5 1 0 ≠ pos 7 1 0 := by
    intro he
    have hx := ((Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.pos_eq_iff
      5 1 0 7 1 0).mp he).1
    omega
  simp only [nativeLoTile, hp, decide_false, Bool.false_and,
    Bool.false_eq_true, if_false]
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair s _ _ _ _

theorem lo_native_middle (s : State) (b : Bool) :
    nativeLoTile false s b (pos 6 1 0)
      (tile2 xm (.north (.lo false (step s b).2 1))
        xp (.north (.lo false (step s b).2 2))) = lo_tile s b .middle := by
  have hp : pos 6 1 0 ≠ pos 7 1 0 := by
    intro he
    have hx := ((Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.pos_eq_iff
      6 1 0 7 1 0).mp he).1
    omega
  simp only [nativeLoTile, hp, decide_false, Bool.false_and,
    Bool.false_eq_true, if_false]
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair s _ _ _ _

theorem lo_native_last (s : State) (b : Bool) :
    nativeLoTile false s b (pos 7 1 0)
      (tile2 xm (.north (.lo false (step s b).2 2))
        zp (.north (.lo false (step s b).2 3))) = lo_tile s b .last := by
  funext d
  rcases d with ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    simp [nativeLoTile, wrapNative, lo_tile, lo_inputPort, lo_output, lo_query,
      lo_ordinal, lo_wrapped,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped,
      tile2, ht, hb, xm, xp, zp, zm]

theorem lo_source (s : State) (b : Bool) :
    (shiftedLoTail false s b).map
      (fun (q,t) => (q,nativeLoTile false s b q t)) =
      [lo_move s b .first,lo_move s b .middle,lo_move s b .last] := by
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,
    List.map_cons,List.map_nil,lo_shift]
  rw [lo_native_first,lo_native_middle,lo_native_last]
  rfl

theorem lo_segment (s : State) (b : Bool) :
    seg s b .lo =
      [lo_spelledMove s b .first,lo_spelledMove s b .middle,lo_spelledMove s b .last] := by
  simp only [seg,spellMoves,lo_source,List.map_cons,List.map_nil]
  rfl

theorem lo_length (s : State) (b : Bool) : (seg s b .lo).length=3 := by
  rw [lo_segment]
  rfl

theorem lo_ordinal_bound (r : LoRole) : lo_ordinal r<3 := by cases r <;> decide

theorem lo_cell_role (s : State) (b : Bool) (r : LoRole) :
    cell s b (segStart s b .lo+lo_ordinal r)=lo_spelledMove s b r := by
  rw [cell_seg s b .lo (lo_ordinal r) (by rw [lo_length]; exact lo_ordinal_bound r)]
  cases r <;> simp only [lo_segment,lo_ordinal,List.getElem_cons_zero,List.getElem_cons_succ]

theorem lo_detourFirst_position : lo_detourFirst.1=pos 7 1 (-1) := by
  have h : Tile.Construction.Prefix.EvenStation.detour[0]'lo_detour_pos = (7,1,-1) := by
    have hh := lo_detour_head
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem lo_detour_pos] at hh
    exact Option.some.inj hh
  exact congrArg (fun q : ℤ × ℤ × ℤ => pos q.1 q.2.1 q.2.2) h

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

theorem lo_cell_exit (s : State) (b : Bool) :
    cell s b (segStart s b .lo+3)=lo_exitMove s b := by
  obtain ⟨rest,he⟩ := lo_after_prefix s b
  unfold cell segStart
  rw [route_split s b .lo,he,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [lo_length])]
  rw [lo_length,Nat.sub_self,List.getElem?_cons_zero]
  rfl

theorem lo_cell_next (s : State) (b : Bool) (r : LoRole) :
    cell s b (segStart s b .lo+lo_ordinal r+1)=lo_nextMove s b r := by
  cases r with
  | first => simpa only [lo_ordinal,lo_nextMove,Nat.add_zero] using lo_cell_role s b .middle
  | middle => simpa only [lo_ordinal,lo_nextMove,Nat.add_assoc] using lo_cell_role s b .last
  | last => simpa only [lo_ordinal,lo_nextMove,Nat.add_assoc] using lo_cell_exit s b

theorem lo_role_geometry (s : State) (b : Bool) (r : LoRole) :
    nbr (lo_position r) (lo_output s b r)=(lo_nextMove s b r).1 := by
  cases r <;> cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    simp only [lo_position,lo_output,lo_nextMove,lo_exitMove,lo_spelledMove,
      lo_markerFirst,lo_guideFirst,lo_detourFirst_position,ht,hb,
      Bool.false_or,Bool.true_or,Bool.false_eq_true,if_false,if_true]
  all_goals
    ext a
    fin_cases a <;>
      simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,xp,zm]

theorem lo_role_outDir (s : State) (b : Bool) (r : LoRole) :
    outDir s b (segStart s b .lo+lo_ordinal r)=lo_output s b r := by
  apply outDir_eq
  rw [lo_cell_role,lo_cell_next]
  exact lo_role_geometry s b r

theorem lo_marker_start (s : State) (b : Bool) :
    segStart s b .marker=segStart s b .lo+3 := by
  simp only [segStart,before,List.length_append,lo_length]

theorem lo_last_outDir_tail (s : State) (b : Bool) (ht : hasTail s=true) :
    outDir s b (segStart s b .marker-1)=zm := by
  rw [lo_marker_start,show segStart s b .lo+3-1=segStart s b .lo+lo_ordinal .last by
    simp only [lo_ordinal]; omega,lo_role_outDir]
  simp only [lo_output,ht,Bool.true_or,if_true]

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

theorem marker_cell (s : State) (b : Bool) (ht : hasTail s = true) (i : Fin 90) :
    cell s b (segStart s b .marker + i.val) = marker_spelledMove s b i := by
  have hi : i.val < (seg s b .marker).length := by
    rw [marker_length s b ht]
    exact i.isLt
  have hc := cell_seg s b .marker i.val hi
  have hfin : i.val < (List.finRange 90).length := by
    simpa only [List.length_finRange] using i.isLt
  have hh : (seg s b .marker)[i.val]? = some (marker_spelledMove s b i) := by
    rw [marker_segment s b ht, List.getElem?_map,
      List.getElem?_eq_getElem hfin]
    simp only [List.getElem_finRange, Option.map_some]
    exact congrArg (fun j => some (marker_spelledMove s b j)) (Fin.ext rfl)
  rw [List.getElem?_eq_getElem hi] at hh
  exact hc.trans (Option.some.inj hh)

theorem marker_input_face (s : State) (b : Bool) (i : Fin 90) :
    (marker_move s b i).2 (marker_input i) =
      some (markerIncoming false (step s b).2 i) := by
  change (if marker_input i = marker_input i then
      some (markerIncoming false (step s b).2 i)
    else if marker_input i = marker_output i then
      some (markerOutgoing false (step s b).2 i) else none) =
    some (markerIncoming false (step s b).2 i)
  exact if_pos rfl

theorem marker_input_ne_output (i : Fin 90) :
    marker_input i ≠ marker_output i := by
  by_cases hi : i.val + 1 < 90
  · have ho := Tile.Construction.Prefix.OddContinuation.marker_edge_output .bad false i hi
    change markerTile true (step .bad false).2 i (marker_output i) =
      some (.markEdge true (step .bad false).2 i.val) at ho
    intro he
    rw [← he] at ho
    change (if marker_input i = marker_input i then
        some (markerIncoming true (step .bad false).2 i)
      else if marker_input i = marker_output i then
        some (markerOutgoing true (step .bad false).2 i) else none) =
      some (.markEdge true (step .bad false).2 i.val) at ho
    rw [if_pos rfl] at ho
    unfold markerIncoming at ho
    by_cases hz : i.val = 0
    · rw [if_pos hz] at ho
      cases ho
    · rw [if_neg hz] at ho
      have h := Option.some.inj ho
      have hn : i.val - 1 = i.val := congrArg
        (fun l : Label => match l with | .markEdge _ _ n => n | _ => 0) h
      omega
  · have he : i = 89 := Fin.ext (by have := i.isLt; omega)
    subst i
    decide

theorem marker_output_face (s : State) (b : Bool) (i : Fin 90) :
    (marker_move s b i).2 (marker_output i) = some (marker_query s b i) := by
  change (if marker_output i = marker_input i then
      some (markerIncoming false (step s b).2 i)
    else if marker_output i = marker_output i then
      some (markerOutgoing false (step s b).2 i) else none) =
    some (markerOutgoing false (step s b).2 i)
  rw [if_neg (marker_input_ne_output i).symm, if_pos rfl]

theorem marker_tile_support (s : State) (b : Bool) (i : Fin 90)
    (d : Direction 3) (hd : (marker_move s b i).2 d ≠ none) :
    d = marker_input i ∨ d = marker_output i := by
  change markerTile false (step s b).2 i d ≠ none at hd
  unfold markerTile at hd
  split_ifs at hd with hin hout
  · exact Or.inl hin
  · exact Or.inr hout
  · exact (hd rfl).elim

theorem marker_guideFirst_faces (s : State) (b : Bool) (ht : hasTail s = true) :
    (marker_guideFirst s b).2 =
      tile2 zm (.guide false (step s b).2 .entrance)
        xp (.guide false (step s b).2 (.edge 0)) := by
  have raw : Tile.Construction.Prefix.Guide.guideTile false (step s b).2 0 =
      tile2 xm (.guide false (step s b).2 .entrance)
        xp (.guide false (step s b).2 (.edge 0)) := rfl
  change firstGuideTile false s b (pos 8 1 0)
    (Tile.Construction.Prefix.Guide.guideTile false (step s b).2 0) = _
  rw [raw]
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [firstGuideTile, ht, tile2, xp, xm, zm]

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

theorem marker_next_cell (s : State) (b : Bool) (ht : hasTail s = true) (i : Fin 90) :
    cell s b (segStart s b .marker + i.val + 1) =
      marker_spellMove (marker_nextMove s b i) := by
  by_cases hi : i.val + 1 < 90
  · rw [marker_nextMove, dif_pos hi]
    simpa only [Fin.val_mk, Nat.add_assoc, marker_spelledMove, marker_spellMove]
      using marker_cell s b ht ⟨i.val + 1, hi⟩
  · have hi89 : i.val = 89 := by have := i.isLt; omega
    rw [marker_nextMove, dif_neg hi]
    obtain ⟨rest, hr⟩ := marker_guide_prefix s b
    have hg : 0 < (seg s b .guide).length := by
      rw [hr]
      simp only [List.length_cons]
      omega
    have hc : cell s b (segStart s b .guide) =
        marker_spellMove (marker_guideFirst s b) := by
      simpa only [hr, Nat.add_zero, List.getElem_cons_zero]
        using cell_seg s b .guide 0 hg
    have he : segStart s b .marker + i.val + 1 = segStart s b .guide := by
      rw [marker_guide_start s b ht]
      omega
    rw [he]
    exact hc

theorem marker_geometry (s : State) (b : Bool) (i : Fin 90) :
    nbr (marker_move s b i).1 (marker_output i) = (marker_nextMove s b i).1 := by
  by_cases hi : i.val + 1 < 90
  · have hg := (Tile.Construction.Prefix.PolylineAdjacency.marker_indexed_geometry i.val hi).1
    change nbr
      (pos (markerPoint i).1 (markerPoint i).2.1 (markerPoint i).2.2)
      (toward (markerPoint i) (markerPoint ⟨i.val + 1, hi⟩)) =
      pos (markerPoint ⟨i.val + 1, hi⟩).1
        (markerPoint ⟨i.val + 1, hi⟩).2.1
        (markerPoint ⟨i.val + 1, hi⟩).2.2 at hg
    simpa only [marker_move, marker_output, markerNext, dif_pos hi,
      marker_nextMove] using hg
  · have he : i = 89 := Fin.ext (by have := i.isLt; omega)
    subst i
    change nbr (pos 8 1 (-1)) zp = pos 8 1 0
    funext d
    fin_cases d <;> decide

theorem marker_outDir (s : State) (b : Bool) (ht : hasTail s = true) (i : Fin 90) :
    outDir s b (segStart s b .marker+i.val) = marker_output i := by
  apply outDir_eq
  rw [marker_cell s b ht,marker_next_cell s b ht]
  exact marker_geometry s b i

theorem marker_next_input (s : State) (b : Bool) (ht : hasTail s = true) (i : Fin 90) :
    (marker_nextMove s b i).2 (marker_output i).opposite =
      some (marker_query s b i) := by
  by_cases hi : i.val+1<90
  · have hp : markerPrev ⟨i.val+1,hi⟩ = markerPoint i := by
      simp only [markerPrev,show i.val+1≠0 by omega,if_false]
      congr 1
    have hg := (Tile.Construction.Prefix.PolylineAdjacency.marker_indexed_geometry i.val hi).2
    have hd : (marker_output i).opposite = marker_input ⟨i.val+1,hi⟩ := by
      simp only [marker_output,markerNext,hi,dif_pos,marker_input,hp]
      exact hg.symm
    rw [marker_nextMove,dif_pos hi,hd,marker_input_face]
    simp only [marker_query,markerOutgoing,hi,if_true,markerIncoming,
      show i.val+1≠0 by omega,if_false,Nat.add_sub_cancel]
  · have he : i=89 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [marker_nextMove,dif_neg hi,marker_guideFirst_faces s b ht]
    change tile2 zm (.guide false (step s b).2 .entrance)
      xp (.guide false (step s b).2 (.edge 0)) zm = _
    simp only [tile2,if_pos rfl]
    rfl

theorem marker_inDir (s : State) (b : Bool) (ht : hasTail s = true) (i : Fin 90) :
    inDir s b (segStart s b .marker+i.val) = marker_input i := by
  by_cases hz : i.val=0
  · have he : i=0 := Fin.ext hz
    subst i
    have hs : 0<segStart s b .marker := by
      rw [lo_marker_start]
      omega
    change inDir s b (segStart s b .marker) = marker_input 0
    rw [show segStart s b .marker =
      (segStart s b .marker - 1) + 1 by omega,
      inDir, lo_last_outDir_tail s b ht] <;> rfl
  · let j : Fin 90 := ⟨i.val-1,by have := i.isLt; omega⟩
    have hji : j.val+1=i.val := by dsimp [j]; omega
    have hi : j.val+1<90 := by rw [hji]; exact i.isLt
    have he : segStart s b .marker+i.val = (segStart s b .marker+j.val)+1 := by omega
    rw [he,inDir,marker_outDir s b ht j]
    have hp : markerPrev i=markerPoint j := by simp [markerPrev,hz,j]
    have hn : markerNext j=markerPoint i := by
      rw [markerNext,dif_pos hi]
      congr 1
      exact Fin.ext hji
    have hg := (Tile.Construction.Prefix.PolylineAdjacency.marker_indexed_geometry j.val hi).2
    have ie : (⟨j.val+1,hi⟩ : Fin 90)=i := Fin.ext hji
    rw [ie] at hg
    simpa only [marker_input,marker_output,hp,hn] using hg.symm

end Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenLoMarkerReceivers.NativeFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.PrefixeTypedEven (PureE)

theorem pure_noPost {t : PhysicalTile 3 Label} (ht : PureE t) : NoPost t := by
  intro d
  cases hf : t d with
  | none => rfl
  | some l =>
    obtain ⟨g, rfl, hg⟩ := ht d l hf
    rfl

theorem map_noPost (o : Option Label) : (o.map Label.downDown).bind PostKey = none := by
  cases o <;> rfl

theorem wrap_noPost (s : State) (t : PhysicalTile 3 Label) (ht : NoPost t) :
    NoPost (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · exact map_noPost (t d)
  · exact ht d

theorem reader_noPost (s : State) (b : Bool) (r : Role) :
    NoPost (Tile.Construction.Prefix.EvenStation.reader s b r) := by
  have hraw := pure_noPost (Tile.Construction.Prefix.PrefixeTypedEven.raw_pure s b r)
  intro d
  unfold Tile.Construction.Prefix.EvenStation.reader
  split_ifs
  · exact hraw d
  · unfold readerTile
    split_ifs <;> first
      | rfl
      | exact map_noPost (rawTile false s b r d)
      | exact hraw d

theorem nativeStore_noPost (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : PureE t) :
    NoPost (nativeStoreTile false s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first
    | rfl
    | exact wrap_noPost s t (pure_noPost ht) d

theorem double_noPost (s : State) (b : Bool) (i : Fin 28) :
    NoPost (Tile.Construction.Prefix.EvenStation.doubleTile s b i) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStation.doubleTile
  split_ifs <;> rfl

theorem nativeReturn_noPost (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : PureE t) :
    NoPost (nativeReturnTile false s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first
    | rfl
    | exact wrap_noPost s t (pure_noPost ht) d

theorem fork_noPost (s : State) (b : Bool) : NoPost (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

theorem native_post_source (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b) :
    (∃ q0 t0, PureE t0 ∧ t = nativeLoTile false s b q0 t0) ∨ NoPost t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append, or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · obtain ⟨r, hr, he⟩ := List.mem_map.mp hr
    cases he
    exact Or.inr (reader_noPost s b r)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp hs
    cases he
    exact Or.inr (nativeStore_noPost s b q0 t0
      (Tile.Construction.Prefix.PrefixeTypedEven.shiftedStore_pure s b (q0, t0) hm))
  · split_ifs at hd
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hd
      cases he
      exact Or.inr (double_noPost s b i)
    · simp only [List.not_mem_nil] at hd
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp ht
    cases he
    exact Or.inr (nativeReturn_noPost s b q0 t0
      (Tile.Construction.Prefix.PrefixeTypedEven.shiftedReturn_pure s b (q0, t0) hm))
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp hl
    cases he
    exact Or.inl ⟨q0, t0, Tile.Construction.Prefix.PrefixeTypedEven.loTail_pure s b q0 t0 hm, rfl⟩

theorem nativeLo_post (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : PureE t)
    (d : Direction 3) (l : Label) (hk : PostKey l ≠ none)
    (hf : nativeLoTile false s b q t d = some l) :
    (l = .guide false (step s b).2 .entrance ∧ d = xp) ∨
      (l = .markIn false (step s b).2 ∧ d = zm) := by
  have hw := wrap_noPost s t (pure_noPost ht)
  dsimp only [nativeLoTile] at hf
  split_ifs at hf
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  all_goals first
    | (solve | cases hf)
    | (solve |
        have hn := hw d
        rw [hf] at hn
        exact (hk hn).elim)
    | (solve |
        have he := Option.some.inj hf
        cases he
        exact (hk rfl).elim)
    | (solve | exact Or.inl ⟨(Option.some.inj hf).symm, by tauto⟩)
    | (solve | exact Or.inr ⟨(Option.some.inj hf).symm, by tauto⟩)

theorem native_post (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b)
    (d : Direction 3) (l : Label) (hk : PostKey l ≠ none)
    (hf : t d = some l) :
    (l = .guide false (step s b).2 .entrance ∧ d = xp) ∨
      (l = .markIn false (step s b).2 ∧ d = zm) := by
  rcases native_post_source s b q t hm with ⟨q0, t0, hp, rfl⟩ | hn
  · exact nativeLo_post s b q0 t0 hp d l hk hf
  · have he := hn d
    rw [hf] at he
    exact (hk he).elim

theorem native_no_markEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b)
    (d : Direction 3) (next : State) (i : Nat) :
    t d ≠ some (.markEdge false next i) := by
  intro hf
  rcases native_post s b q t hm d _ (by intro h; cases h) hf with
    ⟨he, hd⟩ | ⟨he, hd⟩ <;> cases he

theorem native_no_guideEntrance (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b)
    (d : Direction 3) (hd : d ≠ xp) (next : State) :
    t d ≠ some (.guide false next .entrance) := by
  intro hf
  rcases native_post s b q t hm d _ (by intro h; cases h) hf with
    ⟨he, hd'⟩ | ⟨he, hd'⟩
  · exact hd hd'
  · cases he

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

theorem post_spells (l : Label) (hl : PostLabel l) :
    evenSpell l = Tile.Construction.Prefix.Spelling.labelSpell l := by
  rcases hl with ⟨q,rfl⟩ | ⟨q,j,rfl⟩ | ⟨q,rfl⟩ <;> rfl

theorem post_idx (l : Label) (hl : PostLabel l) :
    Tile.Construction.Family.OwnedSpellInj.labelIdx l=8 ∨
        Tile.Construction.Family.OwnedSpellInj.labelIdx l=9 ∨
      Tile.Construction.Family.OwnedSpellInj.labelIdx l=3 := by
  rcases hl with ⟨q,rfl⟩ | ⟨q,j,rfl⟩ | ⟨q,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem detour_no_post (l : Label) (hl : PostLabel l)
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (d : Direction 3) :
    Tile.Construction.Prefix.EvenStation.detourTile i d ≠ some (evenSpell l) := by
  intro hf
  rcases detour_face i d _ hf with he | he | ⟨n,he⟩
  · rw [post_spells l hl] at he
    exact labelSpell_ne_backwriteIn l he
  · rw [post_spells l hl] at he
    exact labelSpell_ne_backwriteResume l he
  · rw [post_spells l hl,Tile.Construction.Prefix.EvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,
      String.toList_ofList] at hc
    have hk := congrArg Tile.Construction.Family.OwnedSpellInj.labelKey hc
    rw [Tile.Construction.Family.OwnedSpellInj.labelKey_eq,
        Tile.Construction.Prefix.EvenStoreStart.evenEdge_key] at hk
    rcases post_idx l hl with hh | hh | hh <;> omega

theorem station_post_source (s : State) (b : Bool) (m : PhysicalMove 3 String)
    (hm : m ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (d : Direction 3) (l : Label) (hl : PostLabel l)
    (hf : m.2 d=some (evenSpell l)) :
    ∃ t : PhysicalTile 3 Label, m.2=spellTile t ∧ PostSource t ∧ t d=some l := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    refine ⟨t,rfl,?_,(spell_face_iff t d l).mp hf⟩
    rcases List.mem_append.mp hm with hnative | hmarker
    · exact .native s b q hnative
    · split_ifs at hmarker
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmarker
        cases he
        exact .marker (step s b).2 i rfl
      · simp at hmarker
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_no_post l hl i d hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    refine ⟨t,rfl,?_,(spell_face_iff t d l).mp hf⟩
    rcases List.mem_append.mp hm with hguide | hfork
    · obtain ⟨⟨q0,t0⟩,hm0,he⟩ := List.mem_map.mp hguide
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm0
      cases he0
      cases he
      exact .guide s b i rfl
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      exact .fork s b he

theorem family_post_source (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (l : Label) (hl : PostLabel l)
    (hf : t d=some (evenSpell l)) :
    ∃ u : PhysicalTile 3 Label, t=spellTile u ∧ PostSource u ∧ u d=some l := by
  obtain ⟨s,b,j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_post_source s b _ (List.getElem_mem hj) d l hl hf

theorem marker_edge_index (next' : State) (i : Fin 90) (d : Direction 3)
    (next : State) (j : Nat)
    (hf : markerTile false next' i d=some (.markEdge false next j)) :
    next'=next ∧ (i.val=j ∨ i.val=j+1) := by
  unfold markerTile at hf
  split_ifs at hf
  · unfold markerIncoming at hf
    split_ifs at hf with hi
    · cases hf
    · have he := Option.some.inj hf
      cases he
      exact ⟨rfl,Or.inr (by omega)⟩
  · unfold markerOutgoing at hf
    split_ifs at hf with hi
    · have he := Option.some.inj hf
      cases he
      exact ⟨rfl,Or.inl rfl⟩
    · cases hf

theorem marker_producer_not_receiver (next : State) (i : Fin 90)
    (d : Direction 3) (hd : d ≠ marker_output i) :
    markerTile false next i d ≠ some (.markEdge false next i.val) := by
  intro hf
  change d ≠ toward (markerPoint i) (markerNext i) at hd
  unfold markerTile at hf
  split_ifs at hf with hin hout
  · unfold markerIncoming at hf
    split_ifs at hf with hz
    · cases hf
    · have he := Option.some.inj hf
      have hn : i.val - 1 = i.val := congrArg
        (fun l : Label => match l with | .markEdge _ _ n => n | _ => 0) he
      omega

theorem marker_internal_unique (next next' : State) (i j : Fin 90)
    (hi : i.val+1<90)
    (hf : markerTile false next' j (marker_output i).opposite =
      some (.markEdge false next i.val)) :
    markerTile false next' j=markerTile false next ⟨i.val+1,hi⟩ := by
  obtain ⟨hn,hj⟩ := marker_edge_index next' j _ next i.val hf
  rcases hj with hj | hj
  · have hji : j=i := Fin.ext hj
    subst j
    rw [hn] at hf
    exact (marker_producer_not_receiver next i (marker_output i).opposite
      (Direction.opposite_ne_self _) hf).elim
  · have hji : j=⟨i.val+1,hi⟩ := Fin.ext hj
    rw [hn,hji]

theorem marker_no_guideEntrance (next next' : State) (i : Fin 90)
    (d : Direction 3) (hd : d=xm ∨ d=zm) :
    markerTile false next' i d ≠ some (.guide false next .entrance) := by
  intro hf
  unfold markerTile at hf
  split_ifs at hf with hin hout
  · unfold markerIncoming at hf
    split_ifs at hf <;> cases hf
  · unfold markerOutgoing at hf
    split_ifs at hf with hi
    · cases hf
    · have he : i=89 := Fin.ext (by have := i.isLt; omega)
      subst i
      have ho : toward (markerPoint 89) (markerNext 89)=zp := rfl
      rw [ho] at hout
      rcases hd with rfl | rfl <;> simp [xm,zm,zp] at hout

theorem guide_no_markEdge (s : State) (b : Bool) (i : Fin 63)
    (d : Direction 3) (next : State) (j : Nat) :
    postGuideTile s b i d ≠ some (.markEdge false next j) := by
  intro hf
  unfold postGuideTile firstGuideTile Tile.Construction.Prefix.Guide.guideTile
    Tile.Construction.Prefix.Guide.incoming Tile.Construction.Prefix.Guide.outgoing at hf
  split_ifs at hf <;> cases hf

theorem guide_position_zero (i : Fin 63)
    (hq : pos (Tile.Construction.Prefix.Guide.thisPoint i).1
      (Tile.Construction.Prefix.Guide.thisPoint i).2.1
      (Tile.Construction.Prefix.Guide.thisPoint i).2.2 = pos 8 1 0) : i=0 := by
  apply Tile.Construction.Prefix.OddContinuation.guide_position_injective .bad false
  exact hq

theorem guide_nonzero_no_guideEntrance (s : State) (b : Bool) (i : Fin 63)
    (hi : i≠0) (d : Direction 3) (next : State) :
    postGuideTile s b i d ≠ some (.guide false next .entrance) := by
  intro hf
  have hq : pos (Tile.Construction.Prefix.Guide.thisPoint i).1
      (Tile.Construction.Prefix.Guide.thisPoint i).2.1
      (Tile.Construction.Prefix.Guide.thisPoint i).2.2 ≠ pos 8 1 0 := by
    intro h
    exact hi (guide_position_zero i h)
  have hn : i.val≠0 := by intro h; exact hi (Fin.ext h)
  simp only [postGuideTile,firstGuideTile,hq,decide_false,Bool.false_and,
    false_and,Bool.false_eq_true,if_false,↓reduceIte] at hf
  unfold Tile.Construction.Prefix.Guide.guideTile Tile.Construction.Prefix.Guide.incoming
    Tile.Construction.Prefix.Guide.outgoing at hf
  split_ifs at hf <;> first | cases hf | contradiction

theorem guide_zero_shape (s : State) (b : Bool) :
    postGuideTile s b 0 =
      if hasTail s then
        tile2 zm (.guide false (step s b).2 .entrance)
          xp (.guide false (step s b).2 (.edge 0))
      else if isTrigger s b then
        tile2 zm .backwriteResume xp (.guide false (step s b).2 (.edge 0))
      else tile2 xm (.guide false (step s b).2 .entrance)
        xp (.guide false (step s b).2 (.edge 0)) := by
  have raw : Tile.Construction.Prefix.Guide.guideTile false (step s b).2 0 =
      tile2 xm (.guide false (step s b).2 .entrance)
        xp (.guide false (step s b).2 (.edge 0)) := rfl
  change firstGuideTile false s b (pos 8 1 0)
    (Tile.Construction.Prefix.Guide.guideTile false (step s b).2 0) = _
  rw [raw]
  funext d
  cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    by_cases hx : d=xm <;> by_cases hz : d=zm <;> by_cases hp : d=xp <;>
    simp_all [firstGuideTile,tile2,xm,xp,zm]

theorem guide_entry_unique (s : State) (b : Bool) (i : Fin 63)
    (next : State) (d : Direction 3) (hd : d=xm ∨ d=zm)
    (hf : postGuideTile s b i d=some (.guide false next .entrance)) :
    postGuideTile s b i =
      tile2 d (.guide false next .entrance) xp (.guide false next (.edge 0)) := by
  have hi : i=0 := by
    by_contra hi
    exact guide_nonzero_no_guideEntrance s b i hi d next hf
  subst i
  rw [guide_zero_shape] at hf ⊢
  cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    simp only [ht,hb,Bool.false_eq_true,if_false,if_true] at hf ⊢
  all_goals rcases hd with rfl | rfl
  all_goals simp only [tile2,if_pos rfl,show xm≠zm by decide,
    show xm≠xp by decide,show zm≠xm by decide,show zm≠xp by decide,if_false] at hf
  all_goals first
    | (have he := Option.some.inj hf
       have hn : (step s b).2=next := congrArg
         (fun l : Label => match l with | .guide _ q _ => q | _ => .bad) he
       rw [hn])
    | cases hf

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

theorem post_has_key (l : Label) (hl : PostLabel l) : PostKey l=some () := by
  rcases hl with ⟨q,rfl⟩ | ⟨q,j,rfl⟩ | ⟨q,rfl⟩ <;> rfl

theorem post_noPost_contra (t : PhysicalTile 3 Label) (hn : NoPost t)
    (d : Direction 3) (l : Label) (hl : PostLabel l) (hf : t d=some l) : False := by
  have he := hn d
  rw [hf,Option.bind_some,post_has_key l hl] at he
  cases he

theorem family_marker_edge_unique (next : State) (i : Fin 90)
    (hi : i.val+1<90) (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t (marker_output i).opposite =
      some (evenSpell (.markEdge false next i.val))) :
    t=spellTile (markerTile false next ⟨i.val+1,hi⟩) := by
  have hl : PostLabel (.markEdge false next i.val) :=
    Or.inr (Or.inl ⟨next,i.val,rfl⟩)
  obtain ⟨u,he,hs,hf⟩ := family_post_source t ht _ _ hl hf
  rw [he]
  apply congrArg spellTile
  cases hs with
  | native s b q hm =>
      exact (native_no_markEdge s b q u hm _ next i.val hf).elim
  | marker q j he =>
      rw [he] at hf ⊢
      exact marker_internal_unique next q i j hi hf
  | guide s b j he =>
      rw [he] at hf ⊢
      exact (guide_no_markEdge s b j _ next i.val hf).elim
  | fork s b he =>
      rw [he] at hf ⊢
      exact (post_noPost_contra _ (fork_noPost s b) _ _ hl hf).elim

theorem family_guide_entry_unique (next : State) (d : Direction 3)
    (hd : d=xm ∨ d=zm) (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t d=some (evenSpell (.guide false next .entrance))) :
    t=spellTile (tile2 d (.guide false next .entrance)
      xp (.guide false next (.edge 0))) := by
  have hl : PostLabel (.guide false next .entrance) := Or.inr (Or.inr ⟨next,rfl⟩)
  obtain ⟨u,he,hs,hf⟩ := family_post_source t ht d _ hl hf
  rw [he]
  apply congrArg spellTile
  cases hs with
  | native s b q hm =>
      have hx : d≠xp := by rcases hd with rfl | rfl <;> decide
      exact (native_no_guideEntrance s b q u hm d hx next hf).elim
  | marker q i he =>
      rw [he] at hf ⊢
      exact (marker_no_guideEntrance next q i d hd hf).elim
  | guide s b i he =>
      rw [he] at hf ⊢
      exact guide_entry_unique s b i next d hd hf
  | fork s b he =>
      rw [he] at hf ⊢
      exact (post_noPost_contra _ (fork_noPost s b) d _ hl hf).elim

theorem family_marker_query_unique (s : State) (b : Bool) (i : Fin 90)
    (hs : hasTail s=true) (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t (marker_output i).opposite=some (evenSpell (marker_query s b i))) :
    t=spellTile (marker_nextMove s b i).2 := by
  by_cases hi : i.val+1<90
  · rw [marker_query,markerOutgoing,if_pos hi] at hf
    rw [marker_nextMove,dif_pos hi]
    exact family_marker_edge_unique (step s b).2 i hi t ht hf
  · have he : i=89 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [marker_nextMove,dif_neg hi,marker_guideFirst_faces s b hs]
    change t zm=some (evenSpell (.guide false (step s b).2 .entrance)) at hf
    exact family_guide_entry_unique (step s b).2 zm (Or.inr rfl) t ht hf

theorem marker_StepOK (s : State) (b : Bool) (k : Nat)
    (hk : k < (seg s b .marker).length) :
    StepOK s b (segStart s b .marker+k) := by
  have ht := marker_tail_of_bound s b k hk
  have hi : k<90 := by simpa only [marker_length s b ht] using hk
  let i : Fin 90 := ⟨k,hi⟩
  change StepOK s b (segStart s b .marker+i.val)
  refine ⟨?_,?_,?_⟩
  · unfold Tile.Construction.Prefix.EvenRoute.Adjacent
    rw [marker_outDir s b ht i,marker_cell s b ht i,marker_next_cell s b ht i]
    exact marker_geometry s b i
  · unfold OutFibre
    rw [marker_outDir s b ht i,marker_cell s b ht i,marker_next_cell s b ht i]
    change spellTile (marker_move s b i).2 (marker_output i)≠none ∧
      ∀ t ∈ family.stock,
        (t (marker_output i).opposite =
          spellTile (marker_move s b i).2 (marker_output i) ↔
          t=spellTile (marker_nextMove s b i).2)
    rw [spellTile_face,marker_output_face,Option.map_some]
    constructor
    · intro h
      cases h
    · intro t hm
      constructor
      · exact family_marker_query_unique s b i ht t hm
      · rintro rfl
        exact (spell_face_iff _ _ _).mpr (marker_next_input s b ht i)
  · intro d hd
    rw [marker_cell s b ht i] at hd
    change spellTile (marker_move s b i).2 d ≠ none at hd
    have hn : (marker_move s b i).2 d ≠ none := by
      intro he
      rw [spellTile_face,he] at hd
      exact hd rfl
    rcases marker_tile_support s b i d hn with hin | hout
    · exact Or.inl (hin.trans (marker_inDir s b ht i).symm)
    · exact Or.inr (Or.inl (hout.trans (marker_outDir s b ht i).symm))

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

theorem route_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (k : Nat)
    (hk : k < (route s b).length) (hs : StepOK s b k)
    (hg : OutputGood s b k)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b k)).opposite =
      ((cell s b k).2 (outDir s b k)).map (Tile.Construction.Frames.Frozen.label turn)) :
    u = Tile.Construction.Frames.Frozen.tile turn (cell s b (k + 1)).2 := by
  obtain ⟨l, hl, hgood⟩ := hg
  have hf' : u (turnJ turn (outDir s b k).opposite) =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell l)) := by
    simpa only [turnJ_opp, hl, Option.map_some] using hf
  rcases Tile.Construction.Prefix.EvenStationOwnership.star_owned turn _ (cell_mem s b k hk)
      (outDir s b k) _ hl hgood.evenNs (outDir s b k).opposite u hu hf' with
      ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, _, hhead⟩
  · obtain ⟨hym, hyf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
    have hnext : y = (cell s b (k + 1)).2 :=
      (hs.2.1.2 y hym).mp (hyf.trans hl.symm)
    exact he.trans (congrArg (Tile.Construction.Frames.Frozen.tile turn) hnext)
  · exact (hgood.not_done hdone).elim
  · exact (hgood.not_head hhead).elim

theorem route_positive_contact
    (turn : Fin 4) (s : State) (b : Bool) (k : Nat)
    (hk : k < (route s b).length) (hk4 : k ≠ 4)
    (hs : StepOK s b k) (hg : OutputGood s b k)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b k).2) u e) :
    e = turnJ turn (inDir s b k) ∨
      (u = Tile.Construction.Frames.Frozen.tile turn (cell s b (k + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (k + 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d :=
    ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hsource, hrecv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have hnonblank : (cell s b k).2 d ≠ none := by
    intro hn
    rw [tile_face, hn] at hsource
    cases hsource
  rcases hs.2.2 d hnonblank with hin | hout | ⟨hen, _⟩
  · exact Or.inl (congrArg (turnJ turn) hin)
  · subst d
    right
    constructor
    · apply route_output_receiver turn s b k hk hs hg u hu
      exact hrecv.trans (hsource.symm.trans (tile_face turn (cell s b k).2
        (outDir s b k)))
    · change (turnJ turn (outDir s b k)).opposite =
        turnJ turn (outDir s b k).opposite
      exact (turnJ_opp turn (outDir s b k)).symm
  · exact (hk4 hen).elim

theorem reader_length (s : State) (b : Bool) :
    (seg s b .reader).length = 8 := by
  simp only [seg, spellMoves, readerRoles, List.length_map,
    List.length_cons, List.length_nil]

theorem marker_index_gt_four (s : State) (b : Bool) (i : Nat) :
    4 < segStart s b .marker + i := by
  simp only [segStart, before, List.length_append, reader_length]
  omega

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

theorem marker_query_good (s : State) (b : Bool) (i : Fin 90) :
    OutputLabels.Good (marker_query s b i) := by
  unfold marker_query Tile.Construction.Prefix.Tail.markerOutgoing
  split_ifs
  · exact OutputLabels.Good.markEdge _ _
  · exact OutputLabels.Good.guide _

theorem marker_role_output_label (s : State) (b : Bool)
    (ht : hasTail s = true) (i : Fin 90) :
    (cell s b (segStart s b .marker + i.val)).2
        (outDir s b (segStart s b .marker + i.val)) =
      some (evenSpell (marker_query s b i)) := by
  rw [marker_outDir s b ht i, marker_cell s b ht i]
  change spellTile (marker_move s b i).2 (marker_output i) =
    some (evenSpell (marker_query s b i))
  exact (spell_face_iff _ _ _).mpr (marker_output_face s b i)

theorem marker_output_good (s : State) (b : Bool) (k : Nat)
    (hk : k < (seg s b .marker).length) :
    OutputGood s b (segStart s b .marker + k) := by
  have ht := marker_tail_of_bound s b k hk
  have hi : k < 90 := by simpa only [marker_length s b ht] using hk
  let i : Fin 90 := ⟨k, hi⟩
  change OutputGood s b (segStart s b .marker + i.val)
  exact ⟨marker_query s b i, marker_role_output_label s b ht i,
    marker_query_good s b i⟩

/-- The original full-domain positive-contact split for every MARKER ordinal. -/
theorem marker_positive_contact_proof
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .marker).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .marker + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .marker + i)) ∨
      (u = Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .marker + i + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (segStart s b .marker + i + 1))) := by
  exact route_positive_contact turn s b (segStart s b .marker + i)
    (segStart_le s b .marker i hi)
    (ne_of_gt (marker_index_gt_four s b i))
    (NativeFibre.marker_StepOK s b i hi)
    (marker_output_good s b i hi) u e hu hp

end Tile.Construction.Prefix.EvenLoMarkerReceivers



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.EvenLoMarkerReceivers in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Prefix.EvenStation (evenSpell spellTile) in
open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep) in
open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.EvenStation (evenSpell spellTile) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn (Pt toward) in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.Tail in
open Tile.Construction.Prefix.EvenStation (evenSpell spellTile) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.PrefixeTypedEven (PureE) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn (Pt toward) in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.Tail in
open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.EvenStation (reader native evenSpell spellTile family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.Tail in
open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.EvenStation (evenSpell spellTile family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Family.OwnedFrame (turnJ) in
theorem solution :
    ∀ (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .marker).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .marker + i)).2) u e),
    e = turnJ turn (inDir s b (segStart s b .marker + i)) ∨
      (u = Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .marker + i + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (segStart s b .marker + i + 1))) :=
  @Tile.Construction.Prefix.EvenLoMarkerReceivers.marker_positive_contact_proof
end
