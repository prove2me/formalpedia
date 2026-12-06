-- Prove2me | solution 1 for Tile.Construction.Prefix.EvenSealContact.star_recv
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T19:54:38.74757+00:00
-- url     : https://prove2.me/submissions/43b435ed-acc3-4fde-beec-6dfa85da32ec

import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_20.hex_7f.Def_Tile_Construction_Prefix_EvenPlatform
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Theorems.hex_03.hex_1c.Thm_Tile_Construction_Family_FRoot_f_free_of
import Theorems.hex_a4.hex_01.Thm_Tile_Construction_Family_ProbeTailOwnForeign_q6d_grammar
import Theorems.hex_f5.hex_1f.Thm_Tile_Construction_Family_OwnedFamRet_ret_grammar
import Theorems.hex_47.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupA_fan_grammar
import Theorems.hex_2a.hex_51.Thm_Tile_Construction_Family_OwnedFamGroupB_race55_grammar
import Theorems.hex_23.hex_ed.Thm_Tile_Construction_Family_OwnedFamCbp_cbp_grammar
import Theorems.hex_11.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupB_seed_grammar
import Theorems.hex_8f.hex_d2.Thm_Tile_Construction_Family_ProbeTailOwnForeign_drp_grammar
import Theorems.hex_8c.hex_4d.Thm_Tile_Construction_Family_OwnedFamGroupA_leg_grammar
import Theorems.hex_f5.hex_9e.Thm_Tile_Construction_Family_OwnedFamGroupA_originGate_grammar
import Theorems.hex_59.hex_2d.Thm_Tile_Construction_Family_OwnedFamRet_retSide_grammar
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Mathlib.Tactic
import Init.Core
import Init.Data.Option.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean.Elab.Tactic.Omega
import Mathlib.Data.String.Basic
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
import Init.Data.Char.Basic
import Init.Data.List.Basic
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
import Init.Data.String.Lemmas.StringOrder
import Lean
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Ord.Basic
import Init.Data.Zero
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Computability.Primrec.List
import Std.Data.String.ToNat
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.Nat.Lemmas
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.GetElem
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.List.Infix
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Internal.Linear
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.Vector.Basic
import Init.System.IO
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Ext
import Init.Tactics
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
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
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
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
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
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
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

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

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

end Tile.Construction.Labels.SourceLabelGrammar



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

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.LabelOwnershipCore
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- A label rejected by a family's grammar on the queried face has empty fibre.
Stock membership supplies a generator witness to which the contract applies. -/
theorem fibre_eq_empty_of_faceLabelsIn
    {Label : Type} [DecidableEq Label]
    {F : Family Label} {P : Direction 3 → Label → Prop}
    (hF : F.FaceLabelsIn P) (e : Direction 3) (l : Label)
    (hl : ¬ P e l) :
    F.fibre e (some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

end Tile.Construction.Family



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

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

end Tile.Construction.Labels.CDprime



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Prefix.Return
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Return

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ recipe.stock ↔ ∃ r : Role, faces r = t := recipe.mem_stock_iff

end Tile.Construction.Prefix.Return



end

-- source: Tile.Construction.Labels.CDprimeSourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry

open Tile.Construction.Labels.CDprime

/-- A source face satisfies the independent direction/port grammar after
rendering. The proof eliminates a single optional face, not a stock. -/
theorem stringFamily_faceLabelsIn : stringFamily.FaceLabelsIn baseAllows := by
  intro r d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, sourceFaces_portFace r d p hp, hs⟩

end Tile.Construction.Labels.CDprimeSourceSpell



end

-- source: Tile.Construction.Family.OriginE
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

theorem retCd_eq (j : Fin 4) : retCd j =
    (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
        (rotate j) := by
  unfold retCd
  rfl

end Tile.Construction.Family.OriginE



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

-- source: Tile.Construction.Odd.StationQueryHeads
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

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
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'])
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Probe.NorthBase
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

/-- Both frames append only after the arbitrary source/query suffixes. -/
theorem framed_prefix_ne (a b x y : String) (j k : Fin 4) (n : Nat)
    (ha : n < a.toList.length) (hb : n < b.toList.length)
    (hne : a.toList[n]? ≠ b.toList[n]?) :
    Tile.Construction.Frames.Frozen.label j (a ++ x) ≠
        Tile.Construction.Frames.Frozen.label k (b ++ y) := by
  intro h
  have he := congrArg (fun s : String => s.toList[n]?) h
  change ((a ++ x) ++ Tile.Construction.Frames.Frozen.suffix j).toList[n]? =
    ((b ++ y) ++ Tile.Construction.Frames.Frozen.suffix k).toList[n]? at he
  rw [String.append_assoc, String.append_assoc,
    prefix_char _ _ _ ha, prefix_char _ _ _ hb] at he
  exact hne he

theorem spellingHead_separates (h : SpellingHead) :
    7 < h.text.toList.length ∧
      7 < ("c43-r1-Q" : String).toList.length ∧
      h.text.toList[7]? ≠ ("c43-r1-Q" : String).toList[7]? := by
  cases h <;> decide

/-- Factor the shared northBase literal once, before any semantic case split. -/
theorem northBase_prefix (raw : String) :
    ∃ rest : String, northBase raw = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[base," ++ raw ++ "]]", ?_⟩
  change "c43-r1-north[north17[base," ++ raw ++ "]]" = _
  rw [show ("c43-r1-north[north17[base," : String) =
    "c43-r1-n" ++ "orth[north17[base," from rfl]
  simp only [String.append_assoc]

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Race.Race55PrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem prefix_char (a b : String) (n : Nat) (hn : n < a.toList.length) :
    (a ++ b).toList[n]? = a.toList[n]? := by
  rw [String.toList_append, List.getElem?_append_left hn]

theorem framed_prefix_ne (a b x y : String) (j k : Fin 4) (n : Nat)
    (ha : n < a.toList.length) (hb : n < b.toList.length)
    (hne : a.toList[n]? ≠ b.toList[n]?) :
    Tile.Construction.Frames.Frozen.label j (a ++ x) ≠
        Tile.Construction.Frames.Frozen.label k (b ++ y) := by
  intro h
  have he := congrArg (fun s : String => s.toList[n]?) h
  change ((a ++ x) ++ Tile.Construction.Frames.Frozen.suffix j).toList[n]? =
    ((b ++ y) ++ Tile.Construction.Frames.Frozen.suffix k).toList[n]? at he
  rw [String.append_assoc, String.append_assoc,
    prefix_char _ _ _ ha, prefix_char _ _ _ hb] at he
  exact hne he

theorem rlab_append_ne_q (family : String) (args : List String)
    (extra : String) (j k : Fin 4) (tail : String)
    (hlen : 7 < ("c43-r1-" ++ family ++ "[").toList.length)
    (hchar : ("c43-r1-" ++ family ++ "[").toList[7]? ≠
      ("c43-r1-Q" : String).toList[7]?) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Labels.SourceSpell.rlab family
        args ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  simpa only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc] using
    (framed_prefix_ne ("c43-r1-" ++ family ++ "[") "c43-r1-Q"
      (String.intercalate "," args ++ "]" ++ extra) tail j k 7
      hlen (by decide) hchar)

/-- Every constructor uses one of g/r/n/e/R/w at character 7. The entire
constructor argument list and every appended suffix remain unconstrained. -/
theorem baseSpell_append_ne_q (b : Race55Source.BaseLabel) (extra : String)
    (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (Race55Source.baseSpell b ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  cases b <;> simp only [Race55Source.baseSpell, Tile.Construction.Labels.SourceSpell.chain]
  all_goals apply rlab_append_ne_q <;> decide

/-- Side and outer-frame tags cannot change the separating source character.
The source side, source frame, and query frame are independent. -/
theorem framed_spell_ne_q (g : Race55Source.Label) (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (Race55Source.spell g) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  exact baseSpell_append_ne_q g.2 ("#side" ++ toString g.1.val) j k tail

end Tile.Construction.Race.Race55PrivateExclusion



end

-- source: Tile.Construction.Probe.NorthTransitionGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem north_store_prefix (tr : Transition) (edge : StoreEdge) :
    ∃ rest : String, northPortSpell (.store tr edge) = "c43-r1-n" ++ rest := by
  cases edge with
  | saSa2 => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sa-sa2" ++ "]")
  | saSb => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sa-sb" ++ "]")
  | sbSc => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sb-sc" ++ "]")

theorem north_northPath_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.northPath tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("np[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_evenJog_prefix (tr : Transition) (edge : Fin 2) :
    ∃ rest : String, northPortSpell (.evenJog tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("even-jog[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")

theorem north_evenDrop_prefix (tr : Transition) (edge : Fin 2) :
    ∃ rest : String, northPortSpell (.evenDrop tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("even-drop[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")

theorem north_oddRepair_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.oddRepair tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("odd-repair[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_returnPath_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.returnPath tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("return[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_bridge_prefix (tr : Transition) (number : Fin 2) (outgoing : Bool) :
    ∃ rest : String, northPortSpell (.bridge tr number outgoing) = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[bridge," ++ transitionSpell tr ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]", ?_⟩
  change "c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]" = _
  rw [show ("c43-r1-north[north17[bridge," : String) =
    "c43-r1-n" ++ "orth[north17[bridge," from rfl]
  simp only [String.append_assoc]

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Probe.NorthInputGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem north_lo_prefix (p : Parity) (s : State) (n : Nat) :
    ∃ rest : String, northPortSpell (.lo p s n) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]")

theorem north_ln_prefix (p : Parity) (s : State) (n : Fin 2) :
    ∃ rest : String, northPortSpell (.ln p s n) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n.val ++ "]")

theorem north_bi_prefix (p : Parity) (s : State) :
    ∃ rest : String, northPortSpell (.bi p s) = "c43-r1-n" ++ rest := by
  exact northBase_prefix ("bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")

theorem north_cp_prefix (p : Parity) (s : State) :
    ∃ rest : String, northPortSpell (.cp p s) = "c43-r1-n" ++ rest := by
  exact northBase_prefix ("cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")

theorem north_branch_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.branch p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("branch[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_q_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.q p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("q[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_d_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.d p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("d[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_sa_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.sa p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Family.DecimalNames
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem decodeDecimal_encode (n : Nat) :
    decodeDecimal (Nat.toDigits 10 n) = n := by
  simp only [decodeDecimal, Nat.ofDigitChars_ten_toDigits]

/-- The decimal text representation is injective at every natural number. -/
theorem decimal_repr_injective (a b : Nat)
    (h : toString a = toString b) : a = b := by
  have hd : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    simpa only [Nat.toList_repr, Nat.toString_eq_repr] using
      congrArg String.toList h
  calc
    a = decodeDecimal (Nat.toDigits 10 a) :=
      (decodeDecimal_encode a).symm
    _ = decodeDecimal (Nat.toDigits 10 b) := congrArg decodeDecimal hd
    _ = b := decodeDecimal_encode b

end Tile.Construction.Family.DecimalNames



end

-- source: Tile.Construction.Probe.PrivateGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem northPortSpell_prefix (p : NorthPort) :
    ∃ rest : String, northPortSpell p = "c43-r1-n" ++ rest := by
  cases p with
  | lo p s n => exact north_lo_prefix p s n
  | ln p s n => exact north_ln_prefix p s n
  | bi p s => exact north_bi_prefix p s
  | cp p s => exact north_cp_prefix p s
  | branch p s b => exact north_branch_prefix p s b
  | q p s b => exact north_q_prefix p s b
  | d p s b => exact north_d_prefix p s b
  | sa p s b => exact north_sa_prefix p s b
  | store tr edge => exact north_store_prefix tr edge
  | northPath tr edge => exact north_northPath_prefix tr edge
  | evenJog tr edge => exact north_evenJog_prefix tr edge
  | evenDrop tr edge => exact north_evenDrop_prefix tr edge
  | oddRepair tr edge => exact north_oddRepair_prefix tr edge
  | returnPath tr edge => exact north_returnPath_prefix tr edge
  | bridge tr number outgoing => exact north_bridge_prefix tr number outgoing

/-- The three actual GuidePort constructors split into guide and edge heads. -/
theorem guidePortSpell_prefix (p : Parity) (s : State) (g : GuidePort) :
    ∃ (h : SpellingHead) (rest : String), guidePortSpell p s g = h.text ++ rest := by
  cases g with
  | entrance =>
    refine ⟨.guide, "uide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]", ?_⟩
    change "c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]" = _
    rw [show ("c43-r1-guide-in[" : String) = "c43-r1-g" ++ "uide-in[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | edge i =>
    refine ⟨.edge,
      "dge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[guide," : String) = "c43-r1-e" ++ "dge[guide," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | fork =>
    refine ⟨.guide, "uide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]", ?_⟩
    change "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]" = _
    rw [show ("c43-r1-guide-fork[" : String) = "c43-r1-g" ++ "uide-fork[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]

/-- The complete actual PROBE Label serializer has only north, guide, and
resetStart constructors. Semantic states and all indices remain arbitrary. -/
theorem labelSpell_prefix (g : Label) :
    ∃ (h : SpellingHead) (rest : String), labelSpell g = h.text ++ rest := by
  cases g with
  | north p =>
    obtain ⟨rest, he⟩ := northPortSpell_prefix p
    exact ⟨.north, rest, he⟩
  | guide p s port => exact guidePortSpell_prefix p s port
  | resetStart p key =>
    refine ⟨.reset, "eset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]", ?_⟩
    change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" = _
    rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]

/-- An arbitrary extra source suffix includes, in particular, the actual
side-zero repair suffix. Source and query frames are independent. -/
theorem labelSpell_append_ne_q (g : Label) (extra : String)
    (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (labelSpell g ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  obtain ⟨h, rest, he⟩ := labelSpell_prefix g
  obtain ⟨hlen, qlen, hne⟩ := spellingHead_separates h
  rw [he, String.append_assoc]
  exact framed_prefix_ne h.text "c43-r1-Q" (rest ++ extra) tail j k 7
    hlen qlen hne

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Prefix.Stitch
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Stitch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

/-- Family-local receiver boundary, retaining the semantic source witness
through physical deduplication. Full-U4 still requires cross-family containment. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : StitchRole, faces r = t ∧ t d = some l := by
  rw [Tile.Construction.Family.Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

end Tile.Construction.Prefix.Stitch



end

-- source: Tile.Construction.Probe.RepairGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp)

open Tile.Construction.Prefix.ProbeReader

/-- Side-zero repair can only append to an existing label. This contract
does not require any correctness assumption about the terminalFork detector. -/
theorem sideZeroFork_faces (t : PhysicalTile 3 String)
    (ht : ∀ (d : Direction 3) (s : String), t d = some s →
      ∃ (g : Label) (extra : String), labelSpell g ++ extra = s)
    (d : Direction 3) (s : String) (h : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d =
        some s) :
    ∃ (g : Label) (extra : String), labelSpell g ++ extra = s := by
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at h
  split_ifs at h
  · obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, extra, hg⟩ := ht yp s0 hs0
    refine ⟨g, extra ++ "#side0", ?_⟩
    rw [← String.append_assoc, hg]
    exact he
  · exact ht d s h

end Tile.Construction.Probe.PrivateExclusion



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

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Probe.PrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeFamily

/-- Every nonblank face is an actual ProbeReader labelSpell. The witness is
extracted from the production physicalSpell map, without opening any role census. -/
theorem source_faces : stringFamily.FaceLabelsIn
    (fun _ s => ∃ g : Label, labelSpell g = s) := by
  intro i d s h
  change (stationFamily.gen i d).map labelSpell = some s at h
  obtain ⟨g, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, he⟩

end Tile.Construction.Probe.PrivateExclusion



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

-- source: Tile.Construction.Odd.StationGuideGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- The three actual GuidePort constructors split into guide and edge heads. -/
theorem guidePortSpell_prefix (p : Parity) (s : State) (g : GuidePort) :
    ∃ (h : SpellingHead) (rest : String), guidePortSpell p s g = h.text ++ rest := by
  cases g with
  | entrance =>
    refine ⟨.guide, "uide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]", ?_⟩
    change "c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]" = _
    rw [show ("c43-r1-guide-in[" : String) = "c43-r1-g" ++ "uide-in[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | edge i =>
    refine ⟨.edge,
      "dge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[guide," : String) = "c43-r1-e" ++ "dge[guide," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | fork =>
    refine ⟨.guide, "uide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]", ?_⟩
    change "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]" = _
    rw [show ("c43-r1-guide-fork[" : String) = "c43-r1-g" ++ "uide-fork[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Odd.StationNorthBase
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- Factor the shared northBase literal once, before any semantic case split. -/
theorem northBase_prefix (raw : String) :
    ∃ rest : String, northBase raw = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[base," ++ raw ++ "]]", ?_⟩
  change "c43-r1-north[north17[base," ++ raw ++ "]]" = _
  rw [show ("c43-r1-north[north17[base," : String) =
    "c43-r1-n" ++ "orth[north17[base," from rfl]
  simp only [String.append_assoc]

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Prefix.WorkingReset
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.WorkingReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

open Tile.Construction.Prefix.Stitch (ResetPhase points producer finalDirection)

/-- Source-local fibre characterization keeps the geometric reset witness
rather than a generated stock row. Full-stock exclusion remains separate. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : ResetRole, faces r = t ∧ t d = some l := by
  rw [Tile.Construction.Family.Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

end Tile.Construction.Prefix.WorkingReset



end

-- source: Tile.Construction.Odd.StationNorthTransitionGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem north_store_prefix (tr : Transition) (edge : StoreEdge) :
    ∃ rest : String, northPortSpell (.store tr edge) = "c43-r1-n" ++ rest := by
  cases edge with
  | saSa2 => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sa-sa2" ++ "]")
  | saSb => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sa-sb" ++ "]")
  | sbSc => exact northBase_prefix ("store[" ++ transitionSpell tr ++ "," ++ "sb-sc" ++ "]")

theorem north_northPath_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.northPath tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("np[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_evenJog_prefix (tr : Transition) (edge : Fin 2) :
    ∃ rest : String, northPortSpell (.evenJog tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("even-jog[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")

theorem north_evenDrop_prefix (tr : Transition) (edge : Fin 2) :
    ∃ rest : String, northPortSpell (.evenDrop tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("even-drop[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]")

theorem north_oddRepair_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.oddRepair tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("odd-repair[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_returnPath_prefix (tr : Transition) (edge : Nat) :
    ∃ rest : String, northPortSpell (.returnPath tr edge) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("return[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]")

theorem north_bridge_prefix (tr : Transition) (number : Fin 2) (outgoing : Bool) :
    ∃ rest : String, northPortSpell (.bridge tr number outgoing) = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[bridge," ++ transitionSpell tr ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]", ?_⟩
  change "c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]" = _
  rw [show ("c43-r1-north[north17[bridge," : String) =
    "c43-r1-n" ++ "orth[north17[bridge," from rfl]
  simp only [String.append_assoc]

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Odd.StationNorthInputGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem north_lo_prefix (p : Parity) (s : State) (n : Nat) :
    ∃ rest : String, northPortSpell (.lo p s n) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]")

theorem north_ln_prefix (p : Parity) (s : State) (n : Fin 2) :
    ∃ rest : String, northPortSpell (.ln p s n) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n.val ++ "]")

theorem north_bi_prefix (p : Parity) (s : State) :
    ∃ rest : String, northPortSpell (.bi p s) = "c43-r1-n" ++ rest := by
  exact northBase_prefix ("bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")

theorem north_cp_prefix (p : Parity) (s : State) :
    ∃ rest : String, northPortSpell (.cp p s) = "c43-r1-n" ++ rest := by
  exact northBase_prefix ("cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]")

theorem north_branch_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.branch p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("branch[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_q_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.q p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("q[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_d_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.d p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("d[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

theorem north_sa_prefix (p : Parity) (s : State) (b : Bool) :
    ∃ rest : String, northPortSpell (.sa p s b) = "c43-r1-n" ++ rest := by
  exact northBase_prefix
    ("sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]")

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Odd.StationNorthGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem northPortSpell_prefix (p : NorthPort) :
    ∃ rest : String, northPortSpell p = "c43-r1-n" ++ rest := by
  cases p with
  | lo p s n => exact north_lo_prefix p s n
  | ln p s n => exact north_ln_prefix p s n
  | bi p s => exact north_bi_prefix p s
  | cp p s => exact north_cp_prefix p s
  | branch p s b => exact north_branch_prefix p s b
  | q p s b => exact north_q_prefix p s b
  | d p s b => exact north_d_prefix p s b
  | sa p s b => exact north_sa_prefix p s b
  | store tr edge => exact north_store_prefix tr edge
  | northPath tr edge => exact north_northPath_prefix tr edge
  | evenJog tr edge => exact north_evenJog_prefix tr edge
  | evenDrop tr edge => exact north_evenDrop_prefix tr edge
  | oddRepair tr edge => exact north_oddRepair_prefix tr edge
  | returnPath tr edge => exact north_returnPath_prefix tr edge
  | bridge tr number outgoing => exact north_bridge_prefix tr number outgoing

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Odd.StationLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- Constructor-derived grammar of the actual recursive Label serializer.
The downDown case keeps its arbitrary nested label without inspecting it. -/
theorem labelSpell_prefix (g : Label) :
    ∃ (h : SpellingHead) (rest : String), labelSpell g = h.text ++ rest := by
  cases g with
  | north p =>
    obtain ⟨rest, he⟩ := northPortSpell_prefix p
    exact ⟨.north, rest, he⟩
  | downDown g =>
    refine ⟨.down, "9-down[z9-down[" ++ labelSpell g ++ "]]", ?_⟩
    change "z9-down[z9-down[" ++ labelSpell g ++ "]]" = _
    rw [show ("z9-down[z9-down[" : String) = "z" ++ "9-down[z9-down[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | entryRoute => exact ⟨.ser, "entry-route]", rfl⟩
  | guide p s port => exact guidePortSpell_prefix p s port
  | resetStart p key =>
    refine ⟨.reset, "eset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]", ?_⟩
    change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" = _
    rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | doubleIn p s b =>
    refine ⟨.double, "in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "]", ?_⟩
    change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "]" = _
    rw [show ("c43-r1-Q6SER-double-in[" : String) =
      "c43-r1-Q6SER-double-" ++ "in[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | doubleOut p s b =>
    refine ⟨.double, "out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "]", ?_⟩
    change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "]" = _
    rw [show ("c43-r1-Q6SER-double-out[" : String) =
      "c43-r1-Q6SER-double-" ++ "out[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | doubleEdge p s b i =>
    refine ⟨.edge, "dge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "," ++ toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[Q6SER,double-store," : String) =
      "c43-r1-e" ++ "dge[Q6SER,double-store," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | markIn p s =>
    refine ⟨.seal, guidePortSpell p s .entrance ++ "]", ?_⟩
    change ("c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance) ++ "]" =
      "c43-r1-Q6SEAL-mark[" ++ (guidePortSpell p s .entrance ++ "]")
    exact String.append_assoc
  | markEdge p s i =>
    refine ⟨.edge, "dge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++
      "," ++ toString i ++ "]", ?_⟩
    change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++
      "," ++ toString i ++ "]" = _
    rw [show ("c43-r1-edge[Q6SEAL,mark," : String) =
      "c43-r1-e" ++ "dge[Q6SEAL,mark," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | backwriteIn => exact ⟨.ser, "backwrite,o,in]", rfl⟩
  | backwriteEdge i =>
    refine ⟨.edge, "dge[Q6SER,backwrite,o," ++ toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[Q6SER,backwrite,o," : String) =
      "c43-r1-e" ++ "dge[Q6SER,backwrite,o," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | backwriteResume => exact ⟨.ser, "backwrite,o,resume]", rfl⟩

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Odd.StationPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.OddFamily

/-- Each nonblank face of the actual source family is a production labelSpell.
No station-role or generated-stock census is needed. -/
theorem source_faces : stringFamily.FaceLabelsIn
    (fun _ s => ∃ g : Label, labelSpell g = s) := by
  intro i d s h
  change (stationFamily.gen i d).map labelSpell = some s at h
  obtain ⟨g, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, he⟩

end Tile.Construction.Odd.StationPrivateExclusion



end

-- source: Tile.Construction.Prefix.SealLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.SealLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- Exact physical stock image of the retained cap, west, head and fork roles. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

end Tile.Construction.Prefix.SealLN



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

/-- The half-open expansion is exactly the original source path with its two neighbours. -/
theorem source_segments (p : Phase) :
    producer p :: (points p ++ [exitPoint p]) =
      ((corners p).zip (corners p).tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  cases p <;>
    simp only [corners, points, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc] <;> rfl

/-- Only the fourteen, eleven, or seven waypoint boxes are compared here. -/
theorem segments_apart (p : Phase) :
    ((corners p).zip (corners p).tail).Pairwise SegmentApart := by
  cases p <;> decide

/-- The existing segment endpoint API checks joins at source corners. -/
theorem segments_good (p : Phase) :
    GoodSegments ((corners p).zip (corners p).tail) := by
  cases p <;> decide

/-- The augmented source path has no repeated cell, by affine segment injectivity. -/
theorem extended_nodup (p : Phase) : (producer p :: (points p ++ [exitPoint p])).Nodup := by
  rw [source_segments]
  exact pairSegments_nodup _ (segments_apart p)

/-- The augmented source path is a unit grid chain, by symbolic segment adjacency. -/
theorem extended_chain (p : Phase) : Chain (producer p :: (points p ++ [exitPoint p])) := by
  rw [source_segments]
  exact flatMap_axisSegment_chain _ (segments_good p)

end Tile.Construction.Prefix.ProbeTailSealGeometry



end

-- source: Tile.Construction.Prefix.ProbeTailSealGeometryDirections
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSealGeometryDirections

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.SealLN (Phase points producer)

open Tile.Construction.Prefix.ProbeTailSealGeometry

theorem middle_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val+1]'(by simp <;> omega) = xs[i.val] := by
  simp only [List.getElem_cons_succ, List.getElem_append_left i.isLt]

theorem previous_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val]'(by simp <;> omega) =
      if h : i.val = 0 then a else xs[i.val-1]'(by omega) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Fin.val_mk, dif_neg (Nat.succ_ne_zero j), Nat.add_one_sub_one,
      List.getElem_cons_succ, List.getElem_append_left (show j < xs.length by omega)]

theorem next_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = xs[i.val+1]'hi := by
  simp only [List.getElem_cons_succ, List.getElem_append_left hi]

theorem final_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : ¬ i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = z := by
  simp only [List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have he : i.val + 1 - xs.length = 0 := by omega
  simp only [he, List.getElem_cons_zero]

theorem points_length_pos (p : Phase) : 0 < (points p).length := by
  cases p <;> exact Nat.succ_pos _

/-- Three final source corners each lead one step upward to the appended neighbour. -/
theorem final_toward (p : Phase) :
    toward ((points p)[(points p).length-1]'(by have := points_length_pos p; omega))
      (exitPoint p) = zp := by
  cases p <;> rfl

/-- Every original seal serial tile has distinct input and output directions.
The statement includes all cap indices, hence in particular the retained suffix;
its endpoint convention is exactly the source serialTile's final `zp` face. -/
theorem input_ne_output (p : Phase) (i : Fin (points p).length) :
    toward ((points p)[i.val])
        (if h : i.val = 0 then producer p else (points p)[i.val-1]'(by omega)) ≠
      (if h : i.val+1 < (points p).length then
        toward ((points p)[i.val]) ((points p)[i.val+1]'h) else zp) := by
  have hc := chain_no_backtrack (producer p :: (points p ++ [exitPoint p]))
    (extended_nodup p) (extended_chain p) i.val (by simp <;> omega)
  rw [middle_get, previous_get] at hc
  by_cases hi : i.val+1 < (points p).length
  · rw [dif_pos hi]
    rwa [next_get _ _ _ i hi] at hc
  · rw [dif_neg hi]
    rw [final_get _ _ _ i hi] at hc
    have hj : i.val = (points p).length-1 := by omega
    have hout : toward ((points p)[i.val]) (exitPoint p) = zp := by
      simpa only [hj] using final_toward p
    rwa [hout] at hc

end Tile.Construction.Prefix.ProbeTailSealGeometryDirections



end

-- source: Tile.Construction.Probe.ResetPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact constructor grammar for all reset ports, including the discarded bridge.
The installed retained family is handled below by its actual subtype generator. -/
theorem reset_spell_prefix (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    ∃ (h : SpellingHead) (rest : String),
      Tile.Construction.Prefix.ProbeResetLN.spell p = h.text ++ rest := by
  cases p with
  | edge p ph i =>
      refine ⟨.edge, "dge[" ++ Tile.Construction.Prefix.ProbeResetLN.phaseStem p ph ++ "," ++
        toString i ++ "]", ?_⟩
      change "c43-r1-edge[" ++ Tile.Construction.Prefix.ProbeResetLN.phaseStem p ph ++ "," ++
        toString i ++ "]" = _
      rw [show ("c43-r1-edge[" : String) = "c43-r1-e" ++ "dge[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | continueIn p =>
      refine ⟨.reset, "eset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",continue]", ?_⟩
      change "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",continue]" = _
      rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | terminalIn p =>
      refine ⟨.reset, "eset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",terminal]", ?_⟩
      change "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          ",terminal]" = _
      rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | tailFork p =>
      refine ⟨.reset, "eset-tail-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          "]", ?_⟩
      change "c43-r1-reset-tail-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          "]" = _
      rw [show ("c43-r1-reset-tail-fork[" : String) = "c43-r1-r" ++ "eset-tail-fork[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | lower p first =>
      refine ⟨.reset, "eset-lower[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        (if first then ",first]" else ",middle]"), ?_⟩
      change "c43-r1-reset-lower[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        (if first then ",first]" else ",middle]") = _
      rw [show ("c43-r1-reset-lower[" : String) = "c43-r1-r" ++ "eset-lower[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | westIn p =>
      refine ⟨.reset, "eset-west-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]",
          ?_⟩
      change "c43-r1-reset-west-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" =
          _
      rw [show ("c43-r1-reset-west-in[" : String) = "c43-r1-r" ++ "eset-west-in[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | arrive p =>
      refine ⟨.reset, "eset-arrive[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]",
          ?_⟩
      change "c43-r1-reset-arrive[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
      rw [show ("c43-r1-reset-arrive[" : String) = "c43-r1-r" ++ "eset-arrive[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | upper p =>
      refine ⟨.reset, "eset-upper[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]",
          ?_⟩
      change "c43-r1-reset-upper[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
      rw [show ("c43-r1-reset-upper[" : String) = "c43-r1-r" ++ "eset-upper[" from rfl]
      simp only [SpellingHead.text, String.append_assoc]
  | launch p => exact labelSpell_prefix (.north (.lo (!p) .head 3))
  | r2 => exact ⟨.reset, "2-port[]", rfl⟩

theorem reset_spell_ne_q (p : Tile.Construction.Prefix.ProbeResetLN.Port)
    (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Prefix.ProbeResetLN.spell p) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  obtain ⟨h, rest, he⟩ := reset_spell_prefix p
  obtain ⟨hlen, qlen, hne⟩ := spellingHead_separates h
  rw [he]
  exact framed_prefix_ne h.text "c43-r1-Q" rest tail j k 7 hlen qlen hne

/-- Actual keepReset subtype, not an assumed inventory membership predicate. -/
theorem reset_source_faces : Tile.Construction.FrameZero.Probe.resetFamily.FaceLabelsIn
    (fun _ s => ∃ p : Tile.Construction.Prefix.ProbeResetLN.Port,
      Tile.Construction.Prefix.ProbeResetLN.spell p = s) := by
  intro i d s h
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val d).map
    Tile.Construction.Prefix.ProbeResetLN.spell = some s at h
  obtain ⟨p, _, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, he⟩

theorem reset_framed_faces (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Probe.resetFamily).FaceLabelsIn
      (fun _ s => ∃ p : Tile.Construction.Prefix.ProbeResetLN.Port,
        Tile.Construction.Frames.Frozen.label j (Tile.Construction.Prefix.ProbeResetLN.spell p) =
            s) := by
  intro i d s h
  change (Tile.Construction.FrameZero.Probe.resetFamily.gen i _).map
      (Tile.Construction.Frames.Frozen.label j) = some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, rfl⟩ := reset_source_faces i _ s0 hs0
  exact ⟨p, he⟩

theorem probeReset_fibre_empty (j k : Fin 4) (d : Direction 3) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Probe.resetFamily).fibre d
      (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn (reset_framed_faces j)
  rintro ⟨p, he⟩
  exact reset_spell_ne_q p j k tail he

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.Probe.StationPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.PrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeReader

/-- Both branches of the actual repair preserve the appended-label grammar. -/
theorem repair_faces (t : PhysicalTile 3 String)
    (ht : ∀ (d : Direction 3) (s : String), t d = some s →
      ∃ (g : Label) (extra : String), labelSpell g ++ extra = s)
    (d : Direction 3) (s : String) (h : Tile.Construction.FrameZero.Probe.repair t d = some s) :
    ∃ (g : Label) (extra : String), labelSpell g ++ extra = s := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · exact sideZeroFork_faces t ht d s h
  · exact ht d s h

/-- The actual production stationFamily is the actual ProbeFamily map repair. -/
theorem station_source_faces : Tile.Construction.FrameZero.Probe.stationFamily.FaceLabelsIn
    (fun _ s => ∃ (g : Label) (extra : String), labelSpell g ++ extra = s) := by
  intro i d s h
  change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) d =
    some s at h
  refine repair_faces _ ?_ d s h
  intro d0 s0 hs0
  obtain ⟨g, he⟩ := source_faces i d0 s0 hs0
  exact ⟨g, "", by simpa only [String.append_empty] using he⟩

theorem station_framed_faces (j : Fin 4) :
    (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Probe.stationFamily).FaceLabelsIn
      (fun _ s => ∃ (g : Label) (extra : String),
        Tile.Construction.Frames.Frozen.label j (labelSpell g ++ extra) = s) := by
  intro i d s h
  change (Tile.Construction.FrameZero.Probe.stationFamily.gen i _).map
      (Tile.Construction.Frames.Frozen.label j) =
    some s at h
  obtain ⟨s0, hs0, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, extra, rfl⟩ := station_source_faces i _ s0 hs0
  exact ⟨g, extra, he⟩

/-- No terminalFork classification, deleted-key census, or stock oracle is used. -/
theorem probeStation_fibre_empty (j k : Fin 4) (d : Direction 3) (tail : String) :
    (Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Probe.stationFamily).fibre
        d
      (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) = ∅ := by
  apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn (station_framed_faces j)
  rintro ⟨g, extra, he⟩
  exact labelSpell_append_ne_q g extra j k tail he

end Tile.Construction.Probe.PrivateExclusion



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts
section

set_option autoImplicit false

namespace Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) := by
  simp only [resetTile, incomingDir, if_pos rfl]

end Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts



end

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryCompat
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) :=
  Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts.resetTile_incoming p i

end Tile.Construction.Reset.WorkingResetGeometry



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

theorem family_stock : family.stock = oldFamily.stock ∪ privateFamily.stock :=
  Tile.Construction.Family.Family.stock_union _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Z10BStructural



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Probe.SeamRepairTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

end Tile.Construction.Probe.SeamRepairTransport



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Passes.Lift.SpellChars (nameChars sourceName_eq)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem nameChars_cons (s : State) : ∃ r : List Char, nameChars s = 'P' :: r := by
  cases s <;> exact ⟨_, rfl⟩

theorem ofList_P (r : List Char) : String.ofList ('P' :: r) = "P" ++ String.ofList r := by
  have h1 : ("P" : String) = String.ofList ['P'] := by rfl
  rewrite [h1, ← String.ofList_append]
  rfl

/-- **Every PROBE state name begins with `P`.** -/
theorem probe_name_stem (s : State) : ∃ r : String, sourceName s = "P" ++ r := by
  obtain ⟨r, hr⟩ := nameChars_cons s
  exact ⟨String.ofList r, by rw [sourceName_eq, hr, ofList_P]⟩

end Tile.Construction.Prefix.PrefixeTypedProbe



end

-- source: Tile.Construction.Probe.SeamRepairPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair Tile.Construction.Race.Race55PrivateExclusion

/-- A source fork label remains outside Q after an arbitrary extra suffix. -/
theorem sourceFork_framed_suffix_ne_q (p : Bool) (d : Direction 3)
    (extra : String) (j k : Fin 4) (tail : String) :
    (sourceFork p d).map (fun l => Tile.Construction.Frames.Frozen.label j (l ++ extra)) ≠
      some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  intro h
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Race.Race55Source.nativeTile (.fork p) d).map
      Tile.Construction.Race.Race55Source.baseSpell = some a at ha
  obtain ⟨b, _, hb⟩ := Option.map_eq_some_iff.mp ha
  subst a
  exact baseSpell_append_ne_q b extra j k tail he

/-- Exact side-zero patch and outer frame of every old deletion key. -/
theorem oldFork_ne_q (j : Fin 4) (p : Bool) (k : Fin 4)
    (d : Direction 3) (tail : String) :
    oldFork j p d ≠ some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  intro h
  rw [oldFork, Tile.Construction.Frames.Frozen.tile_apply] at h
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at h
  split_ifs at h
  · apply sourceFork_framed_suffix_ne_q p _ "#side0" j k tail
    simpa only [Option.map_map, Function.comp_def] using h
  · apply sourceFork_framed_suffix_ne_q p _ "" j k tail
    simpa only [String.append_empty] using h

/-- The actual replacement seam label is a side-tagged resetTerminal label. -/
theorem seamLabel_ne_q (s : Fin 4) (p : Bool) (k : Fin 4) (tail : String) :
    seamLabel s p ≠ Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  exact framed_spell_ne_q (s, .resetTerminal p) 2 k tail

/-- Each newFork retains old non-output faces and writes one non-Q seam face. -/
theorem newFork_ne_q (j s : Fin 4) (p : Bool) (k : Fin 4)
    (d : Direction 3) (tail : String) :
    newFork j s p d ≠ some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  intro h
  unfold newFork at h
  split_ifs at h
  · exact seamLabel_ne_q s p k tail (Option.some.inj h)
  · exact oldFork_ne_q j p k d tail h

/-- Exact query-face equivalence for one actual replacement step. -/
theorem seamRepair_q_iff (j : Fin 4) (t : PhysicalTile 3 String)
    (k : Fin 4) (d : Direction 3) (tail : String) :
    seamRepair j t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) ↔
      t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  by_cases h1 : t = oldFork j true
  · rw [seamRepair, if_pos h1, h1]
    exact iff_of_false (newFork_ne_q j (j + 2) true k d tail)
      (oldFork_ne_q j true k d tail)
  · by_cases h2 : t = oldFork j false
    · rw [seamRepair, if_neg h1, if_pos h2, h2]
      exact iff_of_false (newFork_ne_q j (j + 2) false k d tail)
        (oldFork_ne_q j false k d tail)
    · rw [seamRepair, if_neg h1, if_neg h2]

/-- The actual aggregate has precisely the steps 3, 1, then 0. -/
theorem seamRepairAll_q_iff (t : PhysicalTile 3 String)
    (k : Fin 4) (d : Direction 3) (tail : String) :
    seamRepairAll t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) ↔
      t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail)) := by
  simp only [seamRepairAll, seamRepair_q_iff]

/-- A tile actually carrying the queried face cannot be a replacement key. -/
theorem seamRepairAll_fixed_of_q (t : PhysicalTile 3 String)
    (k : Fin 4) (d : Direction 3) (tail : String)
    (h : t d = some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :
    seamRepairAll t = t := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro j p he
  exact oldFork_ne_q j p k d tail (he ▸ h)

/-- Exact physical Q-fibre equality holds for every input family, even when
other family members change under seam repair. -/
theorem repaired_q_fibre_eq (F : Tile.Construction.Family.Family String) (k : Fin 4)
    (d : Direction 3) (tail : String) :
    (F.map seamRepairAll).fibre d
      (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) =
    F.fibre d (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre, Tile.Construction.Family.Family.stock_map,
      Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, he⟩
    have huq := (seamRepairAll_q_iff u k d tail).mp he
    have hfix := seamRepairAll_fixed_of_q u k d tail huq
    rw [hfix]
    exact ⟨hu, huq⟩
  · rintro ⟨ht, he⟩
    exact ⟨⟨t, ht, seamRepairAll_fixed_of_q t k d tail he⟩, he⟩

end Tile.Construction.Probe.SeamRepairPrivateExclusion



end

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock ↔
      t ∈ Tile.Construction.Prefix.EvenStation.family.stock ∨
      t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union]

/-- A tile of frame `j` is the frame image of a source tile. -/
theorem q6eTyped_stock (j : Fin 4) (x : PhysicalTile 3 String) :
    x ∈ (q6eTyped j).stock ↔
      ∃ y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock,
          Tile.Construction.Frames.Frozen.tile j y = x := by
  change x ∈ (Tile.Construction.Frames.Frozen.family j
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase).stock ↔ _
  rw [Tile.Construction.Frames.Frozen.stock_family, Finset.mem_image]

end Tile.Construction.Prefix.PrefixeTypedFamily



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem closed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : ClosedC pc) :
    Closed p := by
  subst hp
  unfold Closed
  rw [String.toList_ofList]
  exact h

/-- A closed right factor closes the concatenation. -/
theorem Closed.of_append (a : String) {b : String} (h : Closed b) : Closed (a ++ b) := by
  unfold Closed at h ⊢
  have hb : b.toList ≠ [] := by
    intro h0
    rw [h0] at h
    cases h
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]
  exact h

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Gates
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- Source-key faces contain only the RET input and the frame-selected BF wire. -/
theorem source_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey j e = some l) :
    l = "c43-r1-RET:ret[D,gate]" ∨ l = Tile.Construction.Frames.FrozenBgate.bfLaunch j := by
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey Tile.Construction.Family.FamiliesSmall.mk
      at h
  split_ifs at h <;> simp_all

/-- Physical rotation preserves the source grammar while adding its frame suffix. -/
theorem frameKey_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) : allows j e l := by
  change (Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  cases hs : Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    rcases source_sound j _ s hs with rfl | rfl
    · exact Or.inl hl.symm
    · exact Or.inr hl.symm

/-- Soundness for every frame of the source-shaped BGATE constructor. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgate.sourceKey j := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change Tile.Construction.Frames.Frozen.tile j i.val e = some l at h
  rw [hi] at h
  exact frameKey_sound j e l h

/-- The frame-zero catalog branch obeys the same two-production grammar. -/
theorem zero_sound : Tile.Construction.Family.FamiliesSmall.bgateFamily.FaceLabelsIn
    (allows 0) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.FamiliesSmall.bgateKey := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  have hs := source_sound 0 e l h
  simpa [allows] using hs

/-- All sixteen side/outer-frame gate instances share one source proof. -/
theorem side_sound (side outer : Fin 4) :
    (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
        (sideAllows side outer) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgateSides.key side outer := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer
  · exact Or.inl ⟨he, (Option.some.inj (by simpa [he] using h)).symm⟩
  · exact Or.inr ⟨he, frameKey_sound _ e l (by simpa [he] using h)⟩

/-- The installed BGATE entry uses the literal source at zero and the framed
source elsewhere; both obey the same parameterized grammar. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)).FaceLabelsIn (allows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using zero_sound
  · rw [if_neg hj]
    exact sound j

/-- The installed side-gate entries are exactly the source-shaped constructors. -/
theorem installed_side_sound (side outer : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side outer)).FaceLabelsIn
      (sideAllows side outer) := by
  change (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
      (sideAllows side outer)
  exact side_sound side outer

end Tile.Construction.Labels.LabelOwnershipR1Gates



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

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- `Tile.Construction.Labels.SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    Tile.Construction.Labels.SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++
        ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold Tile.Construction.Labels.SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `Tile.Construction.Labels.SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : Tile.Construction.Labels.CDprime.Port) :
    ∃ rest, Tile.Construction.Labels.CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab fam
          args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.c.tupleText,
      toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i =>
      exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.dcont.tupleText,
      toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, Tile.Construction.Passes.Fup.String.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[e,e:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanEven Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[o,o:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG k, ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

/-- PROBE's north LO source names begin with P, including both parities. -/
theorem probe_north_head (port : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    Head (Tile.Construction.Prefix.ProbeReader.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.PrefixeTypedProbe.probe_name_stem s
    dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
      Tile.Construction.Prefix.ProbeReader.northBase,
          Tile.Construction.Prefix.ProbeReader.stateSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> ((
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The complete PROBE typed spelling grammar. -/
theorem probe_label_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.guidePortSpell] <;> ((
                                                                   (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                      ← String.append_assoc, String.reduceAppend]
                                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.paritySpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> ((
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The retained even seal has only Q6SEAL, Q6SER and PROBE ports. -/
theorem even_seal_port_head (a : Tile.Construction.Prefix.SealLN.Port) :
    Head (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo true .head 3))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
      Tile.Construction.Prefix.Stitch.resetEntry, Tile.Construction.Prefix.Stitch.returnExit]
    ((
        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))))

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- The exact physical renderer preserves the selected query prefix. -/
theorem foreign_query_rendered (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render (g,j)) := by
  have h : QueryStem g := by
    rcases hg with ⟨k,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨k,_,rfl⟩ |
      ⟨ph,bit,first,final,n,rfl⟩ | rfl
    · exact live_reset_query μ p k
    · exact dormant_reset_query μ p s
    · exact tail_query μ p k
    · exact excursion_query μ p ph bit first final n
    · exact gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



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

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Family.ExemptWorld
section

set_option autoImplicit false

namespace Tile.Construction.Family.ExemptWorld

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.Construction.Probe.SpellFaithful3

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Local

section Native

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **Installed family stock**: the image of the v7g family stock under `seamRepairAll`. -/
theorem mem_installed_family_iff (k : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (x : PhysicalTile 3 String) :
    x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock ↔
      ∃ y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock,
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll y = x := by
  change x ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family k).map
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock ↔ _
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- **An installed family tile is a surviving v7g tile of the same family, or the seam key that
replaced an old fork of that family.** -/
theorem mem_installed_family_cases {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock) :
    (x ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock ∧
        ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p ∧
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_family_iff k x).1 hx
  by_cases hd : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

open Tile.Construction.Passes.Tdn.StructJ (globSys t0Tile entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (routeSys mem_stockR)

end Native

end Tile.Construction.Family.ExemptWorld



end

-- source: Tile.Construction.Family.OwnedTdnCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)

open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

end Tile.Construction.Family.OwnedTdnCore



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- Freeness of the installed family from freeness of the v7g family and of the seam output
labels of the P5 fork replacement
(`Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old`). -/
theorem free_installed_of_old (Ns : String → Prop) (k : Inv.Fam)
    (hold : Free Ns (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 → ¬ Ns (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    Free Ns (InstInv.family k) :=
  Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old k (fun ℓ => ¬ Ns ℓ) hold hseam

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

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

theorem stemGrammar_of_gen {P : List String} {F : Family String}
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    StemGrammar P F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

theorem stemGrammar_of_faceLabelsIn {P : List String} {F : Family String}
    (h : F.FaceLabelsIn (fun _ ℓ => StemIn P ℓ)) : StemGrammar P F :=
  stemGrammar_of_gen h

/-- **The disjointness table entry**: a family whose stems all separate from the heads `H` is
free of the namespace `HeadIn H`.  The separation is a decidable literal fact. -/
theorem free_of_stemGrammar {H P : List String} {F : Family String} (hG : StemGrammar P F)
    (hsep : ∀ p ∈ P, Sep p H) : Free (HeadIn H) F :=
  fun x hx d ℓ hℓ => not_headIn_of_stemIn hsep (hG x hx d ℓ hℓ)

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

/-- **Installed freeness from a v7g stem grammar.** -/
theorem free_installed_of_grammar {H P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p H)
    (hseam : ∀ p ∈ seamStems, Sep p H) : Free (HeadIn H) (InstInv.family k) :=
  free_installed_of_old (HeadIn H) k (free_of_stemGrammar hG hsep)
    (fun j p _ => not_headIn_of_stemIn hseam (seam_grammar (j + 2) p))

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFamGroupA
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

theorem grammar_of_gen {P : List String} {k : Fam} (h : Gen P k) :
    StemGrammar P (Inv.family k) :=
  stemGrammar_of_faceLabelsIn h

theorem gates_allows_stem (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1Gates.allows j e l) : StemIn gateStems l := by
  rcases h with hl | hl
  · exact stemIn_head (Tile.Construction.Frames.Frozen.suffix j) (by rw [hl]; rfl)
  · have hl' : l = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix
              j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact stemIn_tail (stemIn_head _ hl')

theorem bgate_gen (j : Fin 4) : Gen gateStems (.bgate j) := by
  intro i e l h
  exact gates_allows_stem j e l (Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i
      e l h)

theorem bgateSide_gen (side outer : Fin 4) : Gen gateSideStems (.bgateSide side outer) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e l h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hl' : l = "c43-r1-ret[D,gate]#side" ++
        (toString side.val ++ Tile.Construction.Frames.Frozen.suffix outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      exact String.append_assoc ..
    exact stemIn_head _ hl'
  · exact stemIn_tail (gates_allows_stem _ e l hl)

theorem cdprime_gen (j : Fin 4) : Gen cdprimeStems (.cdprime j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some x =>
    have hl : Tile.Construction.Frames.Frozen.label j x = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem fup_gen (side : Fin 4) : Gen fupStems (.fup side) := by
  unfold Gen
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn _
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  exact stemIn_head _ hl'

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_gen (j : Fin 4) : Gen originTagStems (.originProbeRace j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_gen (j : Fin 4) : Gen originTagStems (.originRetCd j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

theorem bgate_grammar (j : Fin 4) : StemGrammar gateStems (Inv.family (.bgate j)) :=
  grammar_of_gen (bgate_gen j)

theorem bgateSide_grammar (s j : Fin 4) :
    StemGrammar gateSideStems (Inv.family (.bgateSide s j)) :=
  grammar_of_gen (bgateSide_gen s j)

theorem cdprime_grammar (j : Fin 4) : StemGrammar cdprimeStems (Inv.family (.cdprime j)) :=
  grammar_of_gen (cdprime_gen j)

theorem fup_grammar (s : Fin 4) : StemGrammar fupStems (Inv.family (.fup s)) :=
  grammar_of_gen (fup_gen s)

theorem originProbeRace_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originProbeRace j)) :=
  grammar_of_gen (originProbeRace_gen j)

theorem originRetCd_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originRetCd j)) :=
  grammar_of_gen (originRetCd_gen j)

end Tile.Construction.Family.OwnedFamGroupA



end

-- source: Tile.Construction.Family.OwnedBaseAtWalk
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {Q : List String} {ℓ : String}
    (h : (Q.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn Q ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

section Probe

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

end Probe

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Tile.Construction.Family.OwnedBaseAtWalk



end

-- source: Tile.Construction.Prefix.ProbeTailChainPrivateWire
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailChainPrivateWire

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls chainHeads)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- Each real wire spelling ends with a closing bracket, irrespective of index. -/
theorem wire_closed (w : W) : Closed (spellW w) := by
  cases w with
  | rEdge ph n =>
    exact Closed.of_append _ (by (open Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))))
  | rLower first => cases first <;> exact Closed.of_append _ (by (open Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                                                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                         (by decide +kernel))))
  | sEdge ph n => exact Closed.of_append _ (by (open Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                       (by decide +kernel))))
  | retE n | retM n | retT n => exact Closed.of_append _ (by (open Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                                                 exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                     (by decide +kernel))))
  | _ => unfold Closed; decide

end Tile.Construction.Prefix.ProbeTailChainPrivateWire



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainTyped
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

theorem ioT_in (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) :
    ioT a wa outs a = some wa := by simp [ioT]

/-- The typed return tiles agree with their symbolic input/output normal forms. -/
theorem ret_tile2_eq (a b : Direction 3) (wa wb : Tile.Construction.Prefix.Return.Port)
    (hab : a ≠ b) (e : Direction 3) :
    (Tile.Construction.Prefix.Return.tile2 a wa b wb e).map retW =
      ioT a (retW wa) [(b, retW wb)] e := by
  simp only [Tile.Construction.Prefix.Return.tile2, ioT, ioOut]
  split_ifs <;> simp_all

theorem ret_terminal_low (i : Fin 36) (e : Direction 3) (hi : i.val < 22) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ 5 ≤ i.val := by omega
  rcases hcases with h | h | h | h | h | h
  · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi2 : i = ⟨2, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi3 : i = ⟨3, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi4 : i = ⟨4, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h35 : i.val ≠ 35 := by omega
    have h23 : ¬ 23 ≤ i.val := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : i.val ≤ 21 := by omega
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h35,
      h23, hle4, hle3, hle21, hi, h] using
      (ret_tile2_eq yp ym (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)

theorem ret_terminal_high (i : Fin 36) (e : Direction 3) (hi : 22 ≤ i.val) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 22 ∨ (23 ≤ i.val ∧ i.val < 34) ∨
      i.val = 34 ∨ i.val = 35 := by
    have := i.isLt
    omega
  rcases hcases with h | h | h | h
  · have hi22 : i = ⟨22, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h34 : i.val ≠ 34 := by omega
    have h35 : i.val ≠ 35 := by omega
    have hlt22 : ¬ i.val < 22 := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : ¬ i.val ≤ 21 := by omega
    have hle33 : i.val ≤ 33 := by omega
    have h23 : 23 ≤ i.val := h.1
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h34, h35,
      hlt22, hle4, hle3, hle21, hle33, h23] using
      (ret_tile2_eq zp zm (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)
  · have hi34 : i = ⟨34, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi35 : i = ⟨35, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel

theorem ret_typed_eq : ∀ (r : Tile.Construction.Prefix.Return.Role) (e : Direction 3),
    (Tile.Construction.Prefix.Return.typedFaces r e).map retW =
        ioT (retInF r) (retInW r) (retOuts r) e := by
  intro r e
  cases r with
  | entrance i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.entranceTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | middle i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.middleTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | terminal i =>
      by_cases hi : i.val < 22
      · exact ret_terminal_low i e hi
      · exact ret_terminal_high i e (by omega)
  | fork =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.forkTile,
        retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [retW]

theorem seal_io_swap (a b : Direction 3) (wa wb : W)
    (hab : a ≠ b) (e : Direction 3) :
    (if e = b then some wb else if e = a then some wa else none) =
      ioT a wa [(b, wb)] e := by
  by_cases ha : e = a
  · subst e
    simp [ioT, ioOut, hab]
  · by_cases hb : e = b
    · subst e
      simp [ioT, ioOut, Ne.symm hab]
    · simp [ioT, ioOut, ha, hb]

theorem seal_serial_typed_eq (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length) (e : Direction 3) :
    (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
      ioT (sInF p i) (sInW p i) [(sOutF p i, sOutW p i)] e := by
  have hne : sInF p i ≠ sOutF p i := by
    simpa only [sInF, sOutF, sPrev] using
      Tile.Construction.Prefix.ProbeTailSealGeometryDirections.input_ne_output p i
  have hnormal :
      (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
        (if e = sOutF p i then some (sOutW p i)
         else if e = sInF p i then some (sInW p i) else none) := by
    by_cases hnext : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_pos,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_neg,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
  rw [hnormal]
  exact seal_io_swap _ _ _ _ hne e

/-- The retained seal tiles agree with their symbolic input/output normal forms. -/
theorem seal_typed_eq : ∀ (r : Tile.Construction.Prefix.SealLN.Role) (e : Direction 3),
    (Tile.Construction.Prefix.SealLN.typedFaces r e).map sealW =
        ioT (sealInF r) (sealInW r) (sealOuts r) e := by
  intro r e
  cases r with
  | cap i =>
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
        subst i
        revert e
        decide +kernel
      · simpa only [Tile.Construction.Prefix.SealLN.typedFaces,
          Tile.Construction.Prefix.SealLN.capTile,
          sealInF, sealInW, sealOuts, hi, false_and, ↓reduceIte] using
          seal_serial_typed_eq .cap (Tile.Construction.Prefix.SealLN.capIndex i) e
  | west i =>
      exact seal_serial_typed_eq .west i e
  | head i =>
      exact seal_serial_typed_eq .head i e
  | fork =>
      revert e
      decide +kernel

end Tile.Construction.Prefix.ProbeTailRouteChainTyped



end

-- source: Tile.Construction.Prefix.EvenWire
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenWire

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW Tag tag num ofTag Incomparable preT)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (ioT ioOut TW inF inW outs firstW finalW rInF rInW rOutF rOutW rPrev retW retInF retInW retOuts)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node recv nodeInF)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

theorem spellE_eq (w : W) : spellE w = preE (tag w) ++ restE w := by
  cases w with
  | rEdge p k =>
      show Tile.Construction.Prefix.Stitch.edge p k = ("c43-r1-Q6SER-working-reset-even[" ++
          "c43-r1-edge[" ++
        Tile.Construction.Prefix.Stitch.edgeStem p ++ ",") ++ (toString k ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Stitch.edge Tile.Construction.Prefix.Stitch.namespaceReset
      simp only [String.append_assoc]
  | retE i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "entrance" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retM i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "middle" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retT i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "terminal" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | sEdge p i =>
      show Tile.Construction.Prefix.SealLN.oddNamespace _ =
          ("c43-r1-Q6SEAL-odd[" ++ "c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName p ++ ",") ++ (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.SealLN.oddNamespace
      simp only [String.append_assoc]
  | rLower b => cases b <;> exact (String.append_empty).symm
  | _ => exact (String.append_empty).symm

theorem spellE_firstW (p : ResetPhase) :
    spellE (firstW p) = Tile.Construction.Prefix.Stitch.firstLabel p := by cases p <;> rfl

theorem spellE_finalW (p : ResetPhase) :
    spellE (finalW p) = Tile.Construction.Prefix.Stitch.finalLabel p := by cases p <;> rfl

theorem spellE_rEdge (p : ResetPhase) (k : ℕ) :
    spellE (.rEdge p k) = Tile.Construction.Prefix.Stitch.edge p k := rfl

theorem spellE_retW (p : Tile.Construction.Prefix.Return.Port) :
    spellE (retW p) = Tile.Construction.Prefix.Return.spellEven p := by cases p <;> rfl

theorem producer_eq (p : ResetPhase) :
    Tile.Construction.Prefix.Stitch.producer p = Tile.Construction.Prefix.WorkingReset.producer
        p := by cases p <;> rfl

theorem finalDirection_eq (p : ResetPhase) :
    Tile.Construction.Prefix.Stitch.finalDirection p =
        Tile.Construction.Prefix.WorkingReset.finalDirection p := by
  cases p <;> rfl

theorem reset_eq (p : ResetPhase) (i : Fin (points p).length) :
    Tile.Construction.Prefix.Stitch.resetTile p i = spellTileE (TW (.inl (.inl ⟨p, i⟩))) := by
  funext d
  simp only [Tile.Construction.Prefix.Stitch.resetTile, spellTileE, TW, inF, inW, outs, ioT, ioOut,
    rInF, rInW, rOutF, rOutW, rPrev, producer_eq, finalDirection_eq]
  by_cases h : i.val + 1 < (points p).length
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spellE_firstW, spellE_rEdge]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spellE_firstW, spellE_finalW, spellE_rEdge]

theorem fork_eq (b : Bool) :
    Tile.Construction.Prefix.Stitch.resetFork b = spellTileE (TW (.inl (.inr b))) := by
  funext d
  cases b <;>
    simp only [Tile.Construction.Prefix.Stitch.resetFork, spellTileE, TW, inF, inW, outs, ioT,
        ioOut,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> rfl

theorem ret_eq (r : Tile.Construction.Prefix.Return.Role) :
    Tile.Construction.Prefix.Return.evenFaces r = spellTileE (TW (.inr (.inl r))) := by
  funext e
  show (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spellEven = _
  simp only
      [spellTileE, TW, inF, inW,
      outs, ← Tile.Construction.Prefix.ProbeTailRouteChainTyped.ret_typed_eq,
    Option.map_map]
  congr 1
  funext p
  exact (spellE_retW p).symm

theorem faces_eq (r : Tile.Construction.Prefix.Stitch.StitchRole)
    (c : Tile.Construction.Passes.Lift.ChainStock.Role)
    (h : toChain r = some c) : Tile.Construction.Prefix.Stitch.faces r = spellTileE (TW c) := by
  cases r with
  | workingReset p i => cases h; exact reset_eq p i
  | resetFork b => cases h; exact fork_eq b
  | periodicReturn r => cases h; exact ret_eq r
  | capReentry => cases h

/-- The cap re-entry's faces. -/
theorem capReentry_some {d : Direction 3} {l : String}
    (h : Tile.Construction.Prefix.Stitch.capReentry d = some l) :
    (d = Tile.Construction.Prefix.Return.xp ∧ l = spellE .toQ0) ∨
        (d = Tile.Construction.Prefix.Return.zm ∧ l = cap14) := by
  unfold Tile.Construction.Prefix.Stitch.capReentry at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

end Tile.Construction.Prefix.EvenWire



end

-- source: Tile.Construction.Chain.Platform
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedBaseAtWalk (stemIn_of_any)

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads ChainCls Residual)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem leg_stem (l : Tile.Construction.Labels.LegSource.Label) :
    StemIn SD (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> ((
                                                                                    ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                                       String.reduceAppend])
                                                                                     repeat (first
                                                                                       | with_reducible apply StemIn.append
                                                                                       | exact stemIn_of_any (by decide))
                                                                                     done)))

theorem root_stem : StemIn SD Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact stemIn_of_any (by decide))
       done)))

/-- **Seed block**: every face label has a separated stem. -/
theorem seed_stem : ∀ τ ∈ Tile.Construction.FrameZero.Seed.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SD l := by
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      StemIn SD l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_stem m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_stem (g : String) : StemIn SD (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact stemIn_of_any (by decide))
         done)))
  · ((
        ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         repeat (first
           | with_reducible apply StemIn.append
           | exact stemIn_of_any (by decide))
         done)))

theorem bridge_stem (g : String) (k : Nat) : StemIn SD (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact stemIn_of_any (by decide))
       done)))

theorem oldLaunch_stem : StemIn SD (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact stemIn_of_any (by decide))
       done)))

theorem portLabel_stem : StemIn SD Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact stemIn_of_any (by decide))
       done)))

theorem private_prefix_stem (g : String) : StemIn SD ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ((
      ((try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend])
       repeat (first
         | with_reducible apply StemIn.append
         | exact stemIn_of_any (by decide))
       done)))

theorem old_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_stem g))
    (fun g k hg => hn (hg ▸ bridge_stem g k))
    (fun hg => hn (hg ▸ oldLaunch_stem))] at hm
  exact Finset.notMem_empty _ hm

theorem private_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.stock, ∀ (e :
    Direction 3)
    (l : String), τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_stem))
    (fun g hg => hn (hg ▸ private_prefix_stem g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block**: every face label has a separated stem. -/
theorem drop_stem : ∀ τ ∈ Tile.Construction.FrameZero.Drop.family.stock, ∀ (e : Direction 3)
    (l : String),
    τ e = some l → StemIn SD l := by
  intro τ hτ e l hl
  rw [Tile.Construction.FrameZero.Drop.family_stock, Finset.mem_union] at hτ
  rcases hτ with h | h
  · exact old_stem τ h e l hl
  · exact private_stem τ h e l hl

end Drop

end Tile.Construction.Chain.Platform



end

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem head_ne_query {L : String} (hH : Head L) (turn : Fin 4)
    (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn L ≠ Tile.Construction.Family.F0DelayTagged.render
        (g,j) :=
  (hH.frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem head_ne_final {L : String} (hH : Head L) (turn : Fin 4)
    (a : Params) (j : Fin 4) (d : Direction 3) (lab : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,lab)) :
    Tile.Construction.Frames.Frozen.label turn L ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered lab j := by
  obtain ⟨ph,bit,first,final,hkey⟩ := key_deposit a
  rw [hkey] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply head_ne_query hH turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false,by rfl,rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply head_ne_query hH turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- No face of a new deposit tile carries a framed headed label that some U5 tile carries. -/
theorem N_no_head {L : String} (hH : Head L) (turn : Fin 4) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn L))
    (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn L) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,lab,hf,_,hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact head_ne_query hH turn a.1 a.2.1 _
      (Or.inl ⟨key a,Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a,rfl⟩) j hspell
  · have hold : y ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ hy
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      y hold dy _ hyl hfresh.symm
  · exact head_ne_final hH turn a j d lab hf hspell

theorem closed_lit {s : String} (h : Tile.Construction.Labels.SourceLabelGrammar.lastChar s =
    some ']') : Closed s := h

/-- **The faces of a serial role**: its input (first label or previous edge), its internal
output edge, or (last tile) its final label on the final direction. -/
theorem resetTile_some (p : ResetPhase) (i : Fin (points p).length) (d : Direction 3)
    (l : String) (h : resetTile p i d = some l) :
    (d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i ∧
        l = if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
      (∃ hi : i.val + 1 < (points p).length,
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = edge p i.val) ∨
      (¬ i.val + 1 < (points p).length ∧
        d = Tile.Construction.Reset.WorkingResetGeometry.outgoingDir p i ∧ l = finalLabel p) := by
  by_cases hc : d = Tile.Construction.Reset.WorkingResetGeometry.incomingDir p i
  · left
    refine ⟨hc, ?_⟩
    subst hc
    rw [Tile.Construction.Reset.WorkingResetGeometry.resetTile_incoming] at h
    exact (Option.some.inj h).symm
  · right
    unfold Tile.Construction.Reset.WorkingResetGeometry.incomingDir
      Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.incomingDir at hc
    unfold resetTile at h
    rw [if_neg hc] at h
    by_cases hi : i.val + 1 < (points p).length
    · rw [dif_pos hi] at h
      by_cases hn : d = Tile.Construction.Prefix.NativeReturn.toward ((points p)[i.val])
          ((points p)[i.val + 1]'hi)
      · rw [if_pos hn] at h
        refine Or.inl ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_pos hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)
    · rw [dif_neg hi] at h
      by_cases hn : d = finalDirection p
      · rw [if_pos hn] at h
        refine Or.inr ⟨hi, ?_, (Option.some.inj h).symm⟩
        show d = (if h : i.val + 1 < (points p).length then _ else _)
        rw [dif_neg hi]
        exact hn
      · rw [if_neg hn] at h
        exact absurd h (by simp)

/-- **The faces of a fork**: input `xp`, outputs `zm` (lower phase entry) and `zp` (upper). -/
theorem resetFork_some (b : Bool) (d : Direction 3) (l : String) (h : resetFork b d = some l) :
    (d = xp ∧ l = namespaceReset (if b then "c43-r1-reset-tail-fork[o]"
        else "c43-r1-reset-arrive[o]")) ∨
      (d = zm ∧ l = firstLabel (if b then .lowerFirst else .lowerMiddle)) ∨
      (d = zp ∧ l = firstLabel .head) := by
  change (if d = xp then _ else if d = zm then _ else if d = zp then _ else none) = some l at h
  by_cases h1 : d = xp
  · rw [if_pos h1] at h
    exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · rw [if_neg h1] at h
    by_cases h2 : d = zm
    · rw [if_pos h2] at h
      exact Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩)
    · rw [if_neg h2] at h
      by_cases h3 : d = zp
      · rw [if_pos h3] at h
        exact Or.inr (Or.inr ⟨h3, (Option.some.inj h).symm⟩)
      · rw [if_neg h3] at h
        cases h

/-- **Frame separation by closed labels.** A tile of a frozen family whose labels are all
closed, presenting a closed label framed by `k`, lies in frame `k` and is the frame image of a
source tile presenting the unframed label on the unturned face. -/
theorem frozen_closed_fibre {F : Tile.Construction.Family.Family String}
    (hF : ∀ u ∈ F.stock, ∀ e l, u e = some l → Closed l)
    {j k : Fin 4} {D : Direction 3} {L : String} (hL : Closed L)
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Frames.Frozen.family j F).fibre D
        (some (Tile.Construction.Frames.Frozen.label k L))) :
    j = k ∧ ∃ u ∈ F.fibre ((turnJ k).symm D) (some L), x =
        Tile.Construction.Frames.Frozen.tile k u := by
  obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
  rw [Tile.Construction.Frames.Frozen.stock_family] at hs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hd
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨rfl, rfl⟩ := Tile.Construction.Labels.SourceLabelGrammar.frame_eq_of_unframed
    (Closed.unframed (hF u hu _ m hm)) (Closed.unframed hL) hml
  exact ⟨rfl, u, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu, hm⟩, rfl⟩

end Tile.Construction.Prefix.WorkingResetContact



end

-- source: Tile.Construction.Prefix.PeriodicReturnContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.PeriodicReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.WorkingResetContact (frozen_closed_fibre N_no_head)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.WorkingReset (returnExit)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Every working-reset face label is a private namespace label, the reset entry or the
direct-return head seam. -/
theorem wr_label_cases (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) :
    (∃ m, l = Tile.Construction.Prefix.WorkingReset.namespaceReset m) ∨
      l = Tile.Construction.Prefix.WorkingReset.resetEntry ∨ l =
          Tile.Construction.Prefix.WorkingReset.returnEntry := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    rcases Tile.Construction.Prefix.WorkingResetContact.resetTile_some a i e l h with
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · split
      · cases a
        · exact Or.inr (Or.inl rfl)
        all_goals exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases a
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inr rfl)
  | inr b =>
    rcases Tile.Construction.Prefix.WorkingResetContact.resetFork_some b e l h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · cases b <;> exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

end Tile.Construction.Prefix.PeriodicReturnContact



end

-- source: Tile.Construction.Prefix.EvenPlatform
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenPlatform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem stem_of_pre {P : List String} {l : String} (p : String) (hp : p ∈ P)
    (h : p.toList <+: l.toList) : StemIn P l := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  apply String.toList_injective
  rw [String.toList_append, String.toList_ofList, ht]

/-- Every production Q6 station label has a core stem. -/
theorem labelSpell_stem (g : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    StemIn coreStems (Tile.Construction.Prefix.Spelling.labelSpell g) := by
  obtain ⟨h, rest, he⟩ := Tile.Construction.Odd.StationPrivateExclusion.labelSpell_prefix g
  refine ⟨h.text, ?_, rest, he⟩
  cases h <;> simp [coreStems, Tile.Construction.Odd.StationPrivateExclusion.SpellingHead.text]

theorem wr_stem (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : StemIn coreStems l := by
  rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e l h with
      ⟨m, rfl⟩ | rfl | rfl
  · exact ⟨"c43-r1-Q6SER-working-reset[", by simp [coreStems], m ++ "]", String.append_assoc ..⟩
  · ((
        first
            | exact stem_of_pre "c43-r1-n" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-r" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-e" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-Q6SER[" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-Q6SER-periodic-return[" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-Q6SER-direct-return[" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-Q6SER-working-reset[" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-Q6SEAL-odd[" (by simp [coreStems]) (by decide +kernel)))
  · ((
        first
            | exact stem_of_pre "c43-r1-n" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-r" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-e" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-Q6SER[" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-Q6SER-periodic-return[" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-Q6SER-direct-return[" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-Q6SER-working-reset[" (by simp [coreStems]) (by decide +kernel)
            | exact stem_of_pre "c43-r1-Q6SEAL-odd[" (by simp [coreStems]) (by decide +kernel)))

theorem return_stem (p : Tile.Construction.Prefix.Return.Port) :
    StemIn coreStems (Tile.Construction.Prefix.Return.spell p) := by
  cases p with
  | entrance n =>
    exact ⟨"c43-r1-Q6SER-periodic-return[", by simp [coreStems], "entrance" ++ "," ++ toString n ++
        "]", by
      change "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ "," ++ toString n ++ "]" = _
      simp only [String.append_assoc]⟩
  | middle n =>
    exact ⟨"c43-r1-Q6SER-periodic-return[", by simp [coreStems], "middle" ++ "," ++ toString n ++
        "]", by
      change "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ "," ++ toString n ++ "]" = _
      simp only [String.append_assoc]⟩
  | terminal n =>
    exact ⟨"c43-r1-Q6SER-periodic-return[", by simp [coreStems], "terminal" ++ "," ++ toString n ++
        "]", by
      change "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ "," ++ toString n ++ "]" = _
      simp only [String.append_assoc]⟩
  | _ => ((
             first
                 | exact stem_of_pre "c43-r1-n" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-r" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-e" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-Q6SER[" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-Q6SER-periodic-return[" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-Q6SER-direct-return[" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-Q6SER-working-reset[" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-Q6SEAL-odd[" (by simp [coreStems]) (by decide +kernel)))

theorem seal_stem (p : Tile.Construction.Prefix.SealLN.Port) :
    StemIn coreStems (Tile.Construction.Prefix.SealLN.spell p) := by
  cases p with
  | edge ph i =>
    exact ⟨"c43-r1-Q6SEAL-odd[", by simp [coreStems],
      ("c43-r1-edge[Q6SEAL," ++ Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++
          "]") ++ "]", by
      change "c43-r1-Q6SEAL-odd[" ++ ("c43-r1-edge[Q6SEAL," ++
          Tile.Construction.Prefix.SealLN.phaseName ph ++
        "," ++ toString i ++ "]") ++ "]" = _
      simp only [String.append_assoc]⟩
  | forkIn =>
    exact ⟨"c43-r1-Q6SEAL-odd[", by simp [coreStems], "c43-r1-Q6SEAL[fork-in]" ++ "]", by
      change "c43-r1-Q6SEAL-odd[" ++ "c43-r1-Q6SEAL[fork-in]" ++ "]" = _
      simp only [String.append_assoc]⟩
  | continuePort =>
    exact ⟨"c43-r1-Q6SEAL-odd[", by simp [coreStems], "c43-r1-Q6SEAL[continue]" ++ "]", by
      change "c43-r1-Q6SEAL-odd[" ++ "c43-r1-Q6SEAL[continue]" ++ "]" = _
      simp only [String.append_assoc]⟩
  | stopPort =>
    exact ⟨"c43-r1-Q6SEAL-odd[", by simp [coreStems], "c43-r1-Q6SEAL[stop]" ++ "]", by
      change "c43-r1-Q6SEAL-odd[" ++ "c43-r1-Q6SEAL[stop]" ++ "]" = _
      simp only [String.append_assoc]⟩
  | launch =>
    refine ⟨"c43-r1-n", by simp [coreStems], "orth[north17[base," ++
      ("lo[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell false ++ "," ++
        Tile.Construction.Prefix.ProbeReader.stateSpell false .head ++ "," ++ toString 3 ++ "]") ++
            "]]", ?_⟩
    show Tile.Construction.Prefix.ProbeReader.northBase _ = _
    unfold Tile.Construction.Prefix.ProbeReader.northBase
    rw [show ("c43-r1-north[north17[base," : String) = "c43-r1-n" ++ "orth[north17[base," from rfl]
    simp only [String.append_assoc]
  | _ => ((
             first
                 | exact stem_of_pre "c43-r1-n" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-r" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-e" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-Q6SER[" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-Q6SER-periodic-return[" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-Q6SER-direct-return[" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-Q6SER-working-reset[" (by simp [coreStems]) (by decide +kernel)
                 | exact stem_of_pre "c43-r1-Q6SEAL-odd[" (by simp [coreStems]) (by decide +kernel)))

theorem evenSpell_stem (g : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    StemIn coreStems (Tile.Construction.Prefix.EvenStation.evenSpell g) := by
  cases g with
  | backwriteIn => ((
                       first
                           | exact stem_of_pre "c43-r1-n" (by simp [coreStems]) (by decide +kernel)
                           | exact stem_of_pre "c43-r1-r" (by simp [coreStems]) (by decide +kernel)
                           | exact stem_of_pre "c43-r1-e" (by simp [coreStems]) (by decide +kernel)
                           | exact stem_of_pre "c43-r1-Q6SER[" (by simp [coreStems]) (by decide +kernel)
                           | exact stem_of_pre "c43-r1-Q6SER-periodic-return[" (by simp [coreStems]) (by decide +kernel)
                           | exact stem_of_pre "c43-r1-Q6SER-direct-return[" (by simp [coreStems]) (by decide +kernel)
                           | exact stem_of_pre "c43-r1-Q6SER-working-reset[" (by simp [coreStems]) (by decide +kernel)
                           | exact stem_of_pre "c43-r1-Q6SEAL-odd[" (by simp [coreStems]) (by decide +kernel)))
  | backwriteResume => ((
                           first
                               | exact stem_of_pre "c43-r1-n" (by simp [coreStems]) (by decide +kernel)
                               | exact stem_of_pre "c43-r1-r" (by simp [coreStems]) (by decide +kernel)
                               | exact stem_of_pre "c43-r1-e" (by simp [coreStems]) (by decide +kernel)
                               | exact stem_of_pre "c43-r1-Q6SER[" (by simp [coreStems]) (by decide +kernel)
                               | exact stem_of_pre "c43-r1-Q6SER-periodic-return[" (by simp [coreStems]) (by decide +kernel)
                               | exact stem_of_pre "c43-r1-Q6SER-direct-return[" (by simp [coreStems]) (by decide +kernel)
                               | exact stem_of_pre "c43-r1-Q6SER-working-reset[" (by simp [coreStems]) (by decide +kernel)
                               | exact stem_of_pre "c43-r1-Q6SEAL-odd[" (by simp [coreStems]) (by decide +kernel)))
  | _ => exact labelSpell_stem _

theorem backwriteEdge_stem (n : Nat) : StemIn coreStems
    (Tile.Construction.Prefix.EvenStation.backwriteEdge n) :=
  ⟨"c43-r1-e", by simp [coreStems], "dge[Q6SER,backwrite,e," ++ toString n ++ "]", by
    unfold Tile.Construction.Prefix.EvenStation.backwriteEdge
    rw [show ("c43-r1-edge[Q6SER,backwrite,e," : String) =
      "c43-r1-e" ++ "dge[Q6SER,backwrite,e," from rfl]
    simp only [String.append_assoc]⟩

theorem detour_stem (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (d : Direction 3)
    (l : String)
    (h : Tile.Construction.Prefix.EvenStation.detourTile i d = some l) : StemIn coreStems l := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h <;> (try cases h) <;>
    first
      | ((
            first
                | exact stem_of_pre "c43-r1-n" (by simp [coreStems]) (by decide +kernel)
                | exact stem_of_pre "c43-r1-r" (by simp [coreStems]) (by decide +kernel)
                | exact stem_of_pre "c43-r1-e" (by simp [coreStems]) (by decide +kernel)
                | exact stem_of_pre "c43-r1-Q6SER[" (by simp [coreStems]) (by decide +kernel)
                | exact stem_of_pre "c43-r1-Q6SER-periodic-return[" (by simp [coreStems]) (by decide +kernel)
                | exact stem_of_pre "c43-r1-Q6SER-direct-return[" (by simp [coreStems]) (by decide +kernel)
                | exact stem_of_pre "c43-r1-Q6SER-working-reset[" (by simp [coreStems]) (by decide +kernel)
                | exact stem_of_pre "c43-r1-Q6SEAL-odd[" (by simp [coreStems]) (by decide +kernel)))
      | exact backwriteEdge_stem _

/-- Every even-station face label has a core stem. -/
theorem evenStation_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (d : Direction 3) (l : String)
    (h : t d = some l) : StemIn coreStems l := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at ht
  obtain ⟨i, rfl⟩ := (Tile.Construction.Prefix.Index.Recipe.mem_stock_iff _).mp ht
  have hm := List.getElem_mem i.2.isLt
  change ((Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]'i.2.isLt).2 d =
      some l at h
  generalize (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]'i.2.isLt =
      a at hm h
  change a.2 d = some l at h
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
    change (x.2 d).map Tile.Construction.Prefix.EvenStation.evenSpell = some l at h
    obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evenSpell_stem g
  · split_ifs at hm
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact detour_stem i d l h
    · cases hm
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
    change (x.2 d).map Tile.Construction.Prefix.EvenStation.evenSpell = some l at h
    obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evenSpell_stem g

/-- The odd station, working reset, return and seal components have only core stems. -/
theorem core4_stem (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      y ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨ y ∈
          Tile.Construction.Prefix.Return.family.stock ∨
      y ∈ Tile.Construction.Prefix.SealLN.family.stock) (d : Direction 3) (l : String)
    (h : y d = some l) : StemIn coreStems l := by
  rcases hy with hy | hy | hy | hy
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
    obtain ⟨g, rfl⟩ := Tile.Construction.Odd.StationPrivateExclusion.source_faces i d l h
    exact labelSpell_stem g
  · obtain ⟨r, rfl, _⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff d l y).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, h⟩)
    exact wr_stem r d l h
  · change y ∈ Tile.Construction.Prefix.Return.recipe.family.stock at hy
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at hy
    obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff y).mp hy
    change (Tile.Construction.Prefix.Return.typedFaces r d).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_stem p
  · obtain ⟨r, rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff y).mp hy
    change (Tile.Construction.Prefix.SealLN.typedFaces r d).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_stem p

/-- The Q6ESTITCH catalogue stock in frame `j`. -/
theorem q6eStitch_stock (j : Fin 4) :
    (Inv.family (.q6eStitch j)).stock =
      Tile.Construction.Prefix.Stitch.family.stock.image
          (Tile.Construction.Frames.Frozen.tile j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).stock = _
  by_cases h : j.val = 0
  · have h0 : j = 0 := Fin.ext h
    subst h0
    rw [if_pos (show ((0 : Fin 4)).val = 0 from rfl)]
    ext t
    simp only [Finset.mem_image, Tile.Construction.Frames.Frozen.tile_zero]
    constructor
    · intro ht
      exact ⟨t, ht, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  · rw [if_neg h]
    exact Tile.Construction.Frames.Frozen.stock_family _ _

end Tile.Construction.Prefix.EvenPlatform



end

-- source: Tile.Construction.Prefix.EvenStitchRoles
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenStitchRoles

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W Tag tag)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (TW inF inW outs)

open Tile.Construction.Prefix.EvenWire (spellE spellTileE toChain faces_eq cap14 capReentry_some preE spellE_eq restE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem closed_end (a : String) : Closed (a ++ "]") :=
  Tile.Construction.Labels.SourceLabelGrammar.lastChar_append a (b := "]") (by decide)

theorem closed_end2 (a : String) : Closed (a ++ "]]") :=
  Tile.Construction.Labels.SourceLabelGrammar.lastChar_append a (b := "]]") (by decide)

theorem spellE_closed (w : W) : Closed (spellE w) := by
  cases w with
  | rEdge p k => exact closed_end _
  | rLower b => cases b <;> exact closed_end _
  | rWestIn | rUpper | rTailFork | rArrive => exact closed_end _
  | resetEntry | fromHead | toQ0 => exact Tile.Construction.Prefix.WorkingResetContact.closed_lit
                                      (by decide)
  | retE i | retM i | retT i => exact closed_end _
  | retFork | retCont | retStop => exact closed_end _
  | sEdge p i => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed (.sEdge p i)
  | sFork => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .sFork
  | sCont => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .sCont
  | sStop => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .sStop
  | launch => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .launch

/-- Every face of a stitch role is the respelled typed tile or a cap re-entry face. -/
theorem role_face (r : Role) (d : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.Stitch.faces r d = some l) :
    (∃ c w, toChain r = some c ∧ TW c d = some w ∧ l = spellE w) ∨
      (r = .capReentry ∧ ((d = Tile.Construction.Prefix.Return.xp ∧ l = spellE .toQ0) ∨
        (d = Tile.Construction.Prefix.Return.zm ∧ l = cap14))) := by
  cases hc : toChain r with
  | some c =>
    rw [faces_eq r c hc] at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inl ⟨c, w, rfl, hw, rfl⟩
  | none =>
    cases r with
    | capReentry => exact Or.inr ⟨rfl, capReentry_some h⟩
    | _ => cases hc

theorem stitch_closed (u : PhysicalTile 3 String) (hu : u ∈
    Tile.Construction.Prefix.Stitch.family.stock)
    (e : Direction 3) (l : String) (h : u e = some l) : Closed l := by
  obtain ⟨r, rfl, _⟩ := (Tile.Construction.Prefix.Stitch.mem_fibre_iff e l u).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu, h⟩)
  rcases role_face r e l h with ⟨_, w, _, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact spellE_closed w
  · exact spellE_closed _
  · exact Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)

theorem sealSpell_closed (p : Tile.Construction.Prefix.SealLN.Port) :
    Closed (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p with
  | edge ph i => exact closed_end2 _
  | forkIn | continuePort | stopPort | originalReset | directReturn =>
    exact Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)
  | launch => exact (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped _).2

theorem sealE_closed (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (e : Direction 3) (l : String) (h : u e = some l) : Closed l := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r e).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some l at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact sealSpell_closed p

open Tile.Construction.Prefix.SealLN (Phase serialTile firstPort finalPort)

theorem sealSpell_cap14 (p : Tile.Construction.Prefix.SealLN.Port)
    (h : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p = cap14) : p = .edge .cap 14 := by
  have hc : cap14 = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++ ("cap" ++ ("," ++ ("14" ++ "]]")))
    := rfl
  cases p with
  | edge ph i =>
    change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++
      toString i ++ "]]" = cap14 at h
    rw [hc] at h
    simp only [String.append_assoc, String.append_right_inj] at h
    cases ph with
    | cap =>
      change "cap" ++ ("," ++ (toString i ++ "]]")) = "cap" ++ ("," ++ ("14" ++ "]]")) at h
      simp only [String.append_right_inj, String.append_left_inj] at h
      have h14 : toString (14 : Nat) = "14" := rfl
      rw [← h14] at h
      rw [Tile.Construction.Family.DecimalNames.decimal_repr_injective _ _ h]
    | west =>
      exfalso
      have hc0 := congrArg (fun s : String => s.toList[0]?) h
      change ("west" ++ _).toList[0]? = ("cap" ++ _).toList[0]? at hc0
      rw [Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide),
        Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide)] at hc0
      exact absurd hc0 (by decide)
    | head =>
      exfalso
      have hc0 := congrArg (fun s : String => s.toList[0]?) h
      change ("head" ++ _).toList[0]? = ("cap" ++ _).toList[0]? at hc0
      rw [Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide),
        Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide)] at hc0
      exact absurd hc0 (by decide)
  | launch =>
    exfalso
    have hc7 := congrArg (fun s : String => s.toList[7]?) h
    revert hc7
    decide +kernel
  | _ => exfalso; revert h; decide +kernel

end Tile.Construction.Prefix.EvenStitchRoles



end

-- source: Tile.Construction.Prefix.PrefixeTypedOwned
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOwned

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Construction.Prefix.State (State)

/-- **The repoint holds**: `Tile.Construction.Labels.PartialCatalog` installs
`Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j` at `.q6e j`, which is `q6eTyped j` by
definition (`q6eTyped_eq_source`).  The structural family spells the same 101,568 frame-zero tiles
as the former literal family `Q6EvenString.family` (external Python census, an earlier draft
2026-10-14, script SHA-256 f4309a30…); the Lean development does not use that equality. -/
theorem repoint_holds (j : Fin 4) : Repoint j := rfl

variable {La : Type} [DecidableEq La]

end Tile.Construction.Prefix.PrefixeTypedOwned



end

-- source: Tile.Construction.Prefix.EvenSealContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenSealContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem sealCls_append {s : String} (h : SealCls s) (x : String) : SealCls (s ++ x) := by
  obtain ⟨hd, hh, hp⟩ := h
  exact ⟨hd, hh, hp.trans (by rw [String.toList_append]; exact List.prefix_append _ _)⟩

theorem sealCls_iff (s : String) : SealCls s ↔ sealHead.toList <+: s.toList := by
  constructor
  · rintro ⟨hd, hh, hp⟩
    simp only [sealHeads, List.mem_singleton] at hh
    subst hh; exact hp
  · intro h; exact ⟨sealHead, List.mem_singleton_self _, h⟩

theorem q_of_seal {L : String} (h : SealCls L) : ∃ tail, L = "c43-r1-Q" ++ tail := by
  have hq : "c43-r1-Q".toList <+: L.toList :=
    (show "c43-r1-Q".toList <+: sealHead.toList by decide).trans ((sealCls_iff L).mp h)
  obtain ⟨t, ht⟩ := hq
  exact ⟨String.ofList t, by
    apply String.toList_injective
    rw [← ht]
    simp only [String.toList_append, String.toList_ofList]⟩

/-- A stemmed label is never a framed even-seal label. -/
theorem framed_stem_ne {P : List String} (hsep : ∀ p ∈ P, Sep p sealHeads) {m : String}
    (hm : StemIn P m) (j k : Fin 4) {L : String} (hL : SealCls L) :
    Tile.Construction.Frames.Frozen.label j m ≠ Tile.Construction.Frames.Frozen.label k L := by
  intro h
  have h1 : SealCls (Tile.Construction.Frames.Frozen.label k L) := sealCls_append hL _
  rw [← h] at h1
  exact not_headIn_of_stemIn hsep (hm.append _) h1

theorem fRoots_seal_sep : ∀ p ∈ Tile.Construction.Family.FRoot.fRoots, Sep p sealHeads := by decide

theorem seam_seal_sep : ∀ p ∈ seamStems, Sep p sealHeads := by decide

/-- The installed F family carries no even-seal label. -/
theorem f_seal_free (j : Fin 4) : Free SealCls (InstInv.family (.f j)) :=
  free_installed_of_old SealCls _ (Tile.Construction.Family.FRoot.f_free_of fRoots_seal_sep j)
    (fun j' p _ => not_headIn_of_stemIn seam_seal_sep (seam_grammar (j' + 2) p))

theorem gateStems_sep : ∀ p ∈ gateStems, Sep p sealHeads := by decide

theorem gateSideStems_sep : ∀ p ∈ gateSideStems, Sep p sealHeads := by decide

theorem cbpStems_sep : ∀ p ∈ cbpStems, Sep p sealHeads := by decide

theorem cdprimeStems_sep : ∀ p ∈ cdprimeStems, Sep p sealHeads := by decide

theorem fanStems_sep : ∀ p ∈ fanStems, Sep p sealHeads := by decide

theorem fupStems_sep : ∀ p ∈ fupStems, Sep p sealHeads := by decide

theorem legStems_sep : ∀ p ∈ legStems, Sep p sealHeads := by decide

theorem originGateStems_sep : ∀ p ∈ originGateStems, Sep p sealHeads := by decide

theorem originTagStems_sep : ∀ p ∈ originTagStems, Sep p sealHeads := by decide

theorem retStems_sep : ∀ p ∈ retStems, Sep p sealHeads := by decide

theorem strippedStems_sep : ∀ p ∈ strippedStems, Sep p sealHeads := by decide

theorem seedStems_sep : ∀ p ∈ seedStems, Sep p sealHeads := by decide

theorem drpStems_sep : ∀ p ∈ drpStems, Sep p sealHeads := by decide

theorem q6dStems_sep : ∀ p ∈ q6dStems, Sep p sealHeads := by decide

theorem race55Stems_sep : ∀ p ∈ race55Stems, Sep p sealHeads := by decide

theorem installed_free_of_grammar' {P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p sealHeads) :
    Free SealCls (InstInv.family k) :=
  free_installed_of_grammar hG hsep seam_seal_sep

/-- **The other sixteen installed schemas carry no even-seal label.** -/
theorem foreign_free (k : Inv.Fam) (hk : ¬ Residual k) :
    Free SealCls (InstInv.family k) := by
  cases k with
  | bgate j => exact installed_free_of_grammar' (bgate_grammar j) gateStems_sep
  | bgateSide s j => exact installed_free_of_grammar' (bgateSide_grammar s j) gateSideStems_sep
  | cbp s => exact installed_free_of_grammar' (cbp_grammar s) cbpStems_sep
  | cdprime j => exact installed_free_of_grammar' (cdprime_grammar j) cdprimeStems_sep
  | drp j => exact installed_free_of_grammar' (drp_grammar j) drpStems_sep
  | f j => exact (hk trivial).elim
  | fan s => exact installed_free_of_grammar' (fan_grammar s) fanStems_sep
  | fup s => exact installed_free_of_grammar' (fup_grammar s) fupStems_sep
  | leg j => exact installed_free_of_grammar' (leg_grammar j) legStems_sep
  | originGate j => exact installed_free_of_grammar' (originGate_grammar j) originGateStems_sep
  | originProbeRace j =>
    exact installed_free_of_grammar' (originProbeRace_grammar j) originTagStems_sep
  | originRetCd j => exact installed_free_of_grammar' (originRetCd_grammar j) originTagStems_sep
  | originSeal j => exact (hk trivial).elim
  | q6d j => exact installed_free_of_grammar' (q6d_grammar j) q6dStems_sep
  | q6eStitch j => exact (hk trivial).elim
  | q6e j => exact (hk trivial).elim
  | race55 j => exact installed_free_of_grammar' (race55_grammar j) race55Stems_sep
  | ret j => exact installed_free_of_grammar' (ret_grammar j) retStems_sep
  | retSide s j => exact installed_free_of_grammar' (retSide_grammar s j) strippedStems_sep
  | seed => exact installed_free_of_grammar' seed_grammar seedStems_sep
  | z10b j => exact (hk trivial).elim

theorem coreStems_sep : ∀ p ∈ Tile.Construction.Prefix.EvenPlatform.coreStems, Sep p sealHeads := by
    decide

theorem SD_sep : ∀ p ∈ Tile.Construction.Chain.Platform.SD, Sep p sealHeads := by decide

theorem fam_of_mem (I : Tile.Construction.Family.Inventory String)
    (x : PhysicalTile 3 String)
    (hx : x ∈ I.stock) : ∃ f, x ∈ (I.family f).stock :=
  Tile.Construction.Family.Inventory.mem_stock.mp hx

/-- A PROBE component never presents a private `c43-r1-Q…` label, in any frame. -/
theorem probe_not (j k : Fin 4) (y : PhysicalTile 3 String) (D : Direction 3)
    (tail : String)
    (hy : y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨ y ∈
        Tile.Construction.FrameZero.Probe.resetFamily.stock)
    (hd : Tile.Construction.Frames.Frozen.tile j y D =
        some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) : False := by
  rcases hy with hy | hy
  · have hx : Tile.Construction.Frames.Frozen.tile j y ∈
      (Tile.Construction.Frames.Frozen.family j
      Tile.Construction.FrameZero.Probe.stationFamily).fibre D
        (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) := by
      refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hd⟩
      rw [Tile.Construction.Frames.Frozen.stock_family]
      exact Finset.mem_image_of_mem _ hy
    rw [Tile.Construction.Probe.PrivateExclusion.probeStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · have hx : Tile.Construction.Frames.Frozen.tile j y ∈
      (Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Probe.resetFamily).fibre
      D
        (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) := by
      refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hd⟩
      rw [Tile.Construction.Frames.Frozen.stock_family]
      exact Finset.mem_image_of_mem _ hy
    rw [Tile.Construction.Probe.PrivateExclusion.probeReset_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)

/-- **Installed receivers of an even-seal label.**  Every installed U5 tile presenting
`label k L` (`L` in the even seal namespace) on a face `D` is a frozen-frame image of a
Q6ESTITCH source tile or of a retained even-seal tile (same face), or an ORIGIN seal tile. -/
theorem platform_seal (k : Fin 4) (L : String) (hc : SealCls L) (D : Direction 3)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label k L)) :
    (∃ j : Fin 4, x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.Prefix.Stitch.family).fibre D
      (some (Tile.Construction.Frames.Frozen.label k L))) ∨
    (∃ j : Fin 4, x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.Prefix.Lo3PrefixEven.sealFamily).fibre D
      (some (Tile.Construction.Frames.Frozen.label k L))) ∨
    (∃ j : Fin 4, x = Tile.Construction.Family.OriginE.rotate j
        Tile.Construction.Family.OriginE.seal0) := by
  have hcf : SealCls (Tile.Construction.Frames.Frozen.label k L) := sealCls_append hc _
  obtain ⟨fam, hfam⟩ := fam_of_mem Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam x hx
  change x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family fam).stock at hfam
  by_cases hr : Residual fam
  · obtain ⟨tail, rfl⟩ := q_of_seal hc
    cases fam with
    | z10b j =>
      exfalso
      have hmem : x ∈ ((Tile.Construction.Frames.Frozen.family j
          Tile.Construction.FrameZero.Z10BStructural.base).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hmem
      rw [Tile.Construction.Frames.Frozen.stock_family] at hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      have hface := hd
      rw [Tile.Construction.Frames.Frozen.tile_apply] at hface
      obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hface
      rcases (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock y).mp hy with
          hy' | hy' | hy'
      · exact framed_stem_ne SD_sep (Tile.Construction.Chain.Platform.seed_stem y hy' _ m hm) j k hc
          hml
      · exact framed_stem_ne SD_sep (Tile.Construction.Chain.Platform.drop_stem y hy' _ m hm) j k hc
          hml
      · rw [Tile.Construction.FrameZero.Core.coreFamily] at hy'
        simp only [Tile.Construction.Family.Family.stock_union, Finset.mem_union] at hy'
        rcases hy' with hy' | hy' | hy' | hy' | hy' | hy'
        · exact framed_stem_ne coreStems_sep
            (Tile.Construction.Prefix.EvenPlatform.core4_stem y (Or.inl hy') _ m hm) j k hc hml
        · exact framed_stem_ne coreStems_sep
            (Tile.Construction.Prefix.EvenPlatform.core4_stem y (Or.inr (Or.inl hy')) _ m hm) j k hc
                hml
        · exact framed_stem_ne coreStems_sep
            (Tile.Construction.Prefix.EvenPlatform.core4_stem y (Or.inr (Or.inr (Or.inl hy'))) _ m
                hm) j k hc hml
        · exact framed_stem_ne coreStems_sep
            (Tile.Construction.Prefix.EvenPlatform.core4_stem y (Or.inr (Or.inr (Or.inr hy'))) _ m
                hm) j k hc hml
        · exact probe_not j k y _ tail (Or.inl hy') hd
        · exact probe_not j k y _ tail (Or.inr hy') hd
    | q6e j =>
      have hmem : x ∈ ((Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hmem
      rw [Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily,
          Tile.Construction.Frames.Frozen.stock_family] at hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      have hface := hd
      rw [Tile.Construction.Frames.Frozen.tile_apply] at hface
      obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hface
      rw [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase] at hy
      simp only [Tile.Construction.Family.Family.stock_union, Finset.mem_union] at hy
      rcases hy with hy | hy | hy | hy
      · exact (framed_stem_ne coreStems_sep
          (Tile.Construction.Prefix.EvenPlatform.evenStation_stem y hy _ m hm) j k hc hml).elim
      · right; left
        refine ⟨j, Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hd⟩⟩
        rw [Tile.Construction.Frames.Frozen.stock_family]
        exact Finset.mem_image_of_mem _ hy
      · exact (probe_not j k y _ tail (Or.inl hy) hd).elim
      · exact (probe_not j k y _ tail (Or.inr hy) hd).elim
    | q6eStitch j =>
      have hmem : x ∈ ((Inv.family (.q6eStitch j)).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hmem
      rw [Tile.Construction.Prefix.EvenPlatform.q6eStitch_stock] at hs
      left
      refine ⟨j, Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hd⟩⟩
      rw [Tile.Construction.Frames.Frozen.stock_family]
      exact hs
    | originSeal j =>
      have hmem : x ∈ ((Inv.family (.originSeal j)).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, _⟩ := Tile.Construction.Family.Family.mem_fibre.mp hmem
      change x ∈ (Tile.Construction.Family.OriginE.sealFamily j).stock at hs
      simp only [Tile.Construction.Family.OriginE.sealFamily,
          Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
        List.mem_singleton] at hs
      exact Or.inr (Or.inr ⟨j, hs⟩)
    | f j => exact (f_seal_free j x hfam D _ hxD hcf).elim
    | _ => exact hr.elim
  · exact (foreign_free fam hr x hfam D _ hxD hcf).elim

theorem typed_eq (r : SRole) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r =
        Tile.Construction.Prefix.SealLN.typedFaces (emb r) := by
  cases r with
  | cap i =>
    funext e
    have hidx : (⟨i.val + 15, by have := i.isLt; omega⟩ :
        Fin (Tile.Construction.Prefix.SealLN.points .cap).length) =
        Tile.Construction.Prefix.SealLN.capIndex ⟨i.val + 1, by have := i.isLt; omega⟩ :=
      Fin.ext (by simp only [Tile.Construction.Prefix.SealLN.capIndex] <;> omega)
    change Tile.Construction.Prefix.SealLN.serialTile .cap _ e =
        Tile.Construction.Prefix.SealLN.capTile _ e
    unfold Tile.Construction.Prefix.SealLN.capTile
    rw [if_neg (by simp), if_neg (by simp), hidx]
  | west i => rfl
  | head i => rfl
  | fork => rfl

theorem sealTile_apply (r : SRole) (d : Direction 3) :
    sealTile r d = (Tile.Construction.Prefix.SealLN.typedFaces (emb r) d).map
        Tile.Construction.Prefix.Lo3PrefixEven.sealSpell := by
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d).map _ = _
  rw [typed_eq]

theorem tw_eq (r : SRole) (d : Direction 3) :
    (Tile.Construction.Prefix.SealLN.typedFaces (emb r) d).map
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealW =
      Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r) d :=
  Tile.Construction.Prefix.ProbeTailRouteChainTyped.seal_typed_eq (emb r) d

theorem sealPort_cases {p : Tile.Construction.Prefix.SealLN.Port} (h : SealPort p) :
    (∃ ph i, p = .edge ph i) ∨ p = .forkIn ∨ p = .continuePort ∨ p = .stopPort := by
  cases p with
  | edge ph i => exact Or.inl ⟨ph, i, rfl⟩
  | forkIn => exact Or.inr (Or.inl rfl)
  | continuePort => exact Or.inr (Or.inr (Or.inl rfl))
  | stopPort => exact Or.inr (Or.inr (Or.inr rfl))
  | _ => exact h.elim

theorem edge_spell (ph : Tile.Construction.Prefix.SealLN.Phase) (i : Nat) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell (.edge ph i) =
      sealHead ++ ("c43-r1-edge[Q6SEAL," ++ (Tile.Construction.Prefix.SealLN.phaseName ph ++
        ("," ++ (toString i ++ "]]")))) := by
  change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++ Tile.Construction.Prefix.SealLN.phaseName ph ++
      "," ++
    toString i ++ "]]" = _
  rw [show ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," : String) =
    "c43-r1-Q6SEAL-even[" ++ "c43-r1-edge[Q6SEAL," from rfl]
  simp only [sealHead, String.append_assoc]

theorem fork_spell : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .forkIn =
    sealHead ++ "c43-r1-Q6SEAL[fork-in]]" := rfl

theorem cont_spell : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .continuePort =
    sealHead ++ "c43-r1-Q6SEAL[continue]]" := rfl

theorem stop_spell : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .stopPort =
    sealHead ++ "c43-r1-Q6SEAL[stop]]" := rfl

theorem seal_cls {p : Tile.Construction.Prefix.SealLN.Port} (h : SealPort p) :
    SealCls (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  rw [sealCls_iff]
  rcases sealPort_cases h with ⟨ph, i, rfl⟩ | rfl | rfl | rfl
  · rw [edge_spell, String.toList_append]; exact List.prefix_append _ _
  · rw [fork_spell, String.toList_append]; exact List.prefix_append _ _
  · rw [cont_spell, String.toList_append]; exact List.prefix_append _ _
  · rw [stop_spell, String.toList_append]; exact List.prefix_append _ _

theorem not_seal_reset : ¬ SealCls
    (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .originalReset) := by
  rw [sealCls_iff]; decide

theorem not_seal_direct : ¬ SealCls
    (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .directReturn) := by
  rw [sealCls_iff]; decide

theorem not_seal_launch : ¬ SealCls (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .launch) := by
  rw [sealCls_iff]; decide +kernel

theorem edge_spell' (ph : Tile.Construction.Prefix.SealLN.Phase) (i : Nat) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell (.edge ph i) =
      "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++ (Tile.Construction.Prefix.SealLN.phaseName ph ++
        ("," ++ (toString i ++ "]]"))) := by
  change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++ Tile.Construction.Prefix.SealLN.phaseName ph ++
      "," ++
    toString i ++ "]]" = _
  simp only [String.append_assoc]

theorem edge_char26 (ph : Tile.Construction.Prefix.SealLN.Phase) (i : Nat) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell (.edge ph i)).toList[26]? = some 'e' := by
  rw [edge_spell', Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 26 (by decide)]
  decide

theorem fork_char26 : (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .forkIn).toList[26]? =
    some 'Q' := by
  decide +kernel

theorem cont_char26 : (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .continuePort).toList[26]? =
    some 'Q' := by
  decide +kernel

theorem stop_char26 : (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .stopPort).toList[26]? =
    some 'Q' := by
  decide +kernel

theorem phase_tail_inj (ph ph' : Tile.Construction.Prefix.SealLN.Phase) (i i' : Nat)
    (h : Tile.Construction.Prefix.SealLN.phaseName ph ++ ("," ++ (toString i ++ "]]")) =
      Tile.Construction.Prefix.SealLN.phaseName ph' ++ ("," ++ (toString i' ++ "]]"))) :
    ph = ph' ∧ i = i' := by
  have hc0 := congrArg (fun s : String => s.toList[0]?) h
  cases ph <;> cases ph' <;>
  first
    | (simp only [Tile.Construction.Prefix.SealLN.phaseName, String.append_right_inj,
        String.append_left_inj] at h
       exact ⟨rfl, Tile.Construction.Family.DecimalNames.decimal_repr_injective _ _ h⟩)
    | (exfalso
       change (Tile.Construction.Prefix.SealLN.phaseName _ ++ _).toList[0]? =
         (Tile.Construction.Prefix.SealLN.phaseName _ ++ _).toList[0]? at hc0
       simp only [Tile.Construction.Prefix.SealLN.phaseName] at hc0
       rw [Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide),
         Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide)] at hc0
       exact absurd hc0 (by decide))

/-- **The even seal spelling is injective at the interior ports.** -/
theorem sealSpell_inj {p q : Tile.Construction.Prefix.SealLN.Port} (hp : SealPort p)
    (h : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell q =
        Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) : q = p := by
  have hq : SealPort q := by
    have hs : SealCls (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell q) := h ▸ seal_cls hp
    cases q with
    | originalReset => exact absurd hs not_seal_reset
    | directReturn => exact absurd hs not_seal_direct
    | launch => exact absurd hs not_seal_launch
    | _ => trivial
  rcases sealPort_cases hp with ⟨ph, i, rfl⟩ | rfl | rfl | rfl <;>
  rcases sealPort_cases hq with ⟨ph', i', rfl⟩ | rfl | rfl | rfl
  all_goals first
    | rfl
    | (rw [edge_spell, edge_spell, String.append_right_inj, String.append_right_inj] at h
       obtain ⟨rfl, rfl⟩ := phase_tail_inj _ _ _ _ h
       rfl)
    | (exfalso
       have hc := congrArg (fun s : String => s.toList[26]?) h
       simp only [edge_char26, fork_char26, cont_char26, stop_char26] at hc
       revert hc
       decide)
    | (exfalso; revert h; decide +kernel)

theorem in_sealW (r : SRole) : IsSealW (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW
    (emb r)) := by
  cases r with
  | cap i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW,
      Tile.Construction.Prefix.SealLN.capIndex]
    (try split_ifs) <;> trivial
  | west i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW]
    split_ifs <;> trivial
  | head i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW]
    split_ifs <;> trivial
  | fork => trivial

/-- A typed face of a retained role carrying a seal wire carries a seal port. -/
theorem port_of_wire {r : SRole} {d : Direction 3}
    {w : Tile.Construction.Prefix.ProbeTailRouteChainWire.W}
    (hw : Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r) d = some w) (hs : IsSealW w) :
    ∃ p, Tile.Construction.Prefix.SealLN.typedFaces (emb r) d = some p ∧
      Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealW p = w ∧ SealPort p := by
  rw [← tw_eq] at hw
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨p, hp, rfl, hs⟩

/-- The input face carries an interior seal port. -/
theorem input_port (r : SRole) :
    ∃ p, Tile.Construction.Prefix.SealLN.typedFaces (emb r) (sealIn r) = some p ∧ SealPort p := by
  have hw : Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r) (sealIn r) =
      some (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW (emb r)) :=
    Tile.Construction.Prefix.ProbeTailRouteChainTyped.ioT_in _ _ _
  obtain ⟨p, hp, _, hs⟩ := port_of_wire hw (in_sealW r)
  exact ⟨p, hp, hs⟩

theorem seal_mem_base (r : SRole) : sealTile r ∈
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock :=
  (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock _).mpr
      (Or.inr (Or.inl (Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Prefix.Lo3PrefixEven.sealFamily r)))

theorem frame_fixed (turn : Fin 4) (r : SRole) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll (frameSeal turn r) =
        frameSeal turn r := by
  obtain ⟨p, hp, hs⟩ := input_port r
  obtain ⟨tail, ht⟩ := q_of_seal (seal_cls hs)
  apply Tile.Construction.Probe.SeamRepairPrivateExclusion.seamRepairAll_fixed_of_q _ turn
      (turnJ turn (sealIn r)) tail
  rw [frameSeal, tile_face, sealTile_apply, hp]
  change some (Tile.Construction.Frames.Frozen.label turn
      (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p)) = _
  rw [ht]

theorem mem_of_family (I : Tile.Construction.Family.Inventory String) (f : I.Fam)
    (x : PhysicalTile 3 String) (h : x ∈ (I.family f).stock) : x ∈ I.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f, h⟩

/-- **Every framed retained even-seal role is an installed U5 tile.** -/
theorem frame_mem_U5 (turn : Fin 4) (r : SRole) :
    frameSeal turn r ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have h : frameSeal turn r ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family
      (.q6e turn)).map
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock := by
    rw [Tile.Construction.Family.Family.stock_map]
    refine Finset.mem_image.mpr ⟨frameSeal turn r, ?_, frame_fixed turn r⟩
    rw [show Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e turn) =
        Tile.Construction.Prefix.PrefixeTypedFamily.q6eTyped turn from
      Tile.Construction.Prefix.PrefixeTypedOwned.repoint_holds turn,
          Tile.Construction.Prefix.PrefixeTypedFamily.q6eTyped_stock]
    exact ⟨_, seal_mem_base r, rfl⟩
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  exact mem_of_family (Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
    Tile.Construction.Labels.Inventory.r5Inventory) (Tile.Construction.Labels.Inventory.Fam.q6e
        turn) _ h

theorem seal0_face (q : Direction 3) (a : String) (h : Tile.Construction.Family.OriginE.seal0 q =
    some a) :
    (q = Tile.Checker.TreeStock.ym ∧ a = head5) ∨ a = writer := by
  unfold Tile.Construction.Family.OriginE.seal0 Tile.Construction.Family.OriginE.mk at h
  split_ifs at h with h1 h2 h3 h4 h5 <;>
    first
      | (cases h; exact Or.inl ⟨h3, rfl⟩)
      | (cases h; exact Or.inr rfl)
      | cases h

theorem frameLabel_eq (j : Fin 4) (s : String) :
    Tile.Construction.Family.OriginE.frameLabel j s = Tile.Construction.Frames.Frozen.label j
        s := by
  unfold Tile.Construction.Family.OriginE.frameLabel Tile.Construction.Frames.Frozen.label
      Tile.Construction.Frames.Frozen.suffix
  split_ifs
  · simp
  · simp only [String.append_assoc]

theorem head5_eq : head5 = Tile.Construction.Prefix.Lo3PrefixEven.sealSpell (.edge .head 5) := rfl

/-- **An ORIGIN seal tile presenting a framed interior even-seal label presents the head edge 5,
in the query frame, on its `ym` face.** -/
theorem origin_face (j k : Fin 4) (D : Direction 3) (p : Tile.Construction.Prefix.SealLN.Port)
    (hp : SealPort p)
    (h : Tile.Construction.Family.OriginE.rotate j Tile.Construction.Family.OriginE.seal0 D =
      some
          (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell
          p))) :
    j = k ∧ p = .edge .head 5 ∧ (turnJ k).symm D = Tile.Checker.TreeStock.ym := by
  unfold Tile.Construction.Family.OriginE.rotate at h
  obtain ⟨a, ha, hal⟩ := Option.map_eq_some_iff.mp h
  rw [frameLabel_eq] at hal
  have hcl : Closed (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) :=
      Tile.Construction.Prefix.EvenStitchRoles.sealSpell_closed p
  rcases seal0_face _ a ha with ⟨hq, rfl⟩ | rfl
  · have hc5 : Closed head5 := Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)
    obtain ⟨rfl, he⟩ := Tile.Construction.Labels.SourceLabelGrammar.frame_eq_of_unframed
        hc5.unframed hcl.unframed hal
    refine ⟨rfl, ?_, hq⟩
    rw [head5_eq] at he
    exact (sealSpell_inj hp he).symm
  · exfalso
    have hcw : Closed writer := Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)
    obtain ⟨rfl, he⟩ := Tile.Construction.Labels.SourceLabelGrammar.frame_eq_of_unframed
        hcw.unframed hcl.unframed hal
    have hs := (sealCls_iff _).mp (seal_cls hp)
    rw [← he] at hs
    revert hs
    decide

/-- No Q6ESTITCH wire is spelled in the even seal namespace. -/
theorem preE_seal : ∀ t : Tile.Construction.Prefix.ProbeTailRouteChainWire.Tag,
    Tile.Construction.Prefix.ProbeTailRouteChainWire.Incomparable
        (Tile.Construction.Prefix.EvenWire.preE t).toList sealHead.toList := by
  decide +kernel

theorem spellE_not_seal (w : Tile.Construction.Prefix.ProbeTailRouteChainWire.W) : ¬ SealCls
    (Tile.Construction.Prefix.EvenWire.spellE w) := by
  rw [sealCls_iff, Tile.Construction.Prefix.EvenWire.spellE_eq, String.toList_append]
  intro h
  obtain ⟨h1, h2⟩ := preE_seal (Tile.Construction.Prefix.ProbeTailRouteChainWire.tag w)
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append _ _) with h3 | h3
  · exact h2 h3
  · exact h1 h3

/-- Every U* receiver of a framed interior even-seal label is a framed retained even-seal tile
presenting the label on the unframed receiving face, the ORIGIN seal tile on `ym` (head edge 5),
or a Q6ESTITCH tile (cap edge 14). -/
theorem star_recv_proof (turn : Fin 4) (r : SRole) (d : Direction 3)
    (p : Tile.Construction.Prefix.SealLN.Port)
    (hp : SealPort p) (hl : Tile.Construction.Prefix.SealLN.typedFaces (emb r) d = some p)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : x (turnJ turn d).opposite =
      some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p))) :
    (∃ r', x = frameSeal turn r' ∧
      Tile.Construction.Prefix.SealLN.typedFaces (emb r') d.opposite = some p) ∨
    (x = Tile.Construction.Family.OriginE.rotate turn Tile.Construction.Family.OriginE.seal0 ∧
        p = .edge .head 5 ∧
      (turnJ turn).symm (turnJ turn d).opposite = Tile.Checker.TreeStock.ym) ∨
    p = .edge .cap 14 := by
  have hc : SealCls (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := seal_cls hp
  have hcl : Closed (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) :=
      Tile.Construction.Prefix.EvenStitchRoles.sealSpell_closed p
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff x).mp hx with
      ⟨hold, _⟩ | hnew
  · rcases platform_seal turn _ hc _ x hold hf with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, rfl⟩
    · right; right
      obtain ⟨_, u, hu, rfl⟩ := Tile.Construction.Prefix.WorkingResetContact.frozen_closed_fibre
        Tile.Construction.Prefix.EvenStitchRoles.stitch_closed hcl hj
      obtain ⟨r', rfl, hr'⟩ := (Tile.Construction.Prefix.Stitch.mem_fibre_iff _ _ _).mp hu
      rcases Tile.Construction.Prefix.EvenStitchRoles.role_face r' _ _ hr' with ⟨_, w, _, _, hsp⟩ |
        ⟨_, ⟨_, hsp⟩ | ⟨_, hsp⟩⟩
      · rw [hsp] at hc; exact absurd hc (spellE_not_seal w)
      · rw [hsp] at hc; exact absurd hc (spellE_not_seal _)
      · exact Tile.Construction.Prefix.EvenStitchRoles.sealSpell_cap14 p hsp
    · left
      obtain ⟨_, u, hu, rfl⟩ := Tile.Construction.Prefix.WorkingResetContact.frozen_closed_fibre
        Tile.Construction.Prefix.EvenStitchRoles.sealE_closed hcl hj
      obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
      obtain ⟨r', rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
      rw [← turnJ_opp, Equiv.symm_apply_apply] at hd
      have hd2 := (sealTile_apply r' d.opposite).symm.trans hd
      obtain ⟨q, hq, hqs⟩ := Option.map_eq_some_iff.mp hd2
      exact ⟨r', rfl, by rw [hq, sealSpell_inj hp hqs]⟩
    · obtain ⟨rfl, hp5, hD⟩ := origin_face j turn _ p hp hf
      exact Or.inr (Or.inl ⟨rfl, hp5, hD⟩)
  · exfalso
    have hy : frameSeal turn r (turnJ turn d) =
        some
            (Tile.Construction.Frames.Frozen.label turn
            (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p)) := by
      rw [frameSeal, tile_face, sealTile_apply, hl]; rfl
    exact Tile.Construction.Prefix.WorkingResetContact.N_no_head
      (Tile.Construction.Passes.Delay.DepositPrefixForeign.even_seal_port_head p) turn _
          (frame_mem_U5 turn r) _ hy
      x hnew _ hf

end Tile.Construction.Prefix.EvenSealContact



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.EvenSealContact in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.OwnedFamCbp in
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Labels.SourceLabelGrammar (Closed) in
theorem solution :
    ∀ (turn : Fin 4) (r : SRole) (d : Direction 3)
    (p : Tile.Construction.Prefix.SealLN.Port)
    (hp : SealPort p) (hl : Tile.Construction.Prefix.SealLN.typedFaces (emb r) d = some p)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : x (turnJ turn d).opposite =
      some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p))),
    (∃ r', x = frameSeal turn r' ∧
      Tile.Construction.Prefix.SealLN.typedFaces (emb r') d.opposite = some p) ∨
    (x = Tile.Construction.Family.OriginE.rotate turn Tile.Construction.Family.OriginE.seal0 ∧
        p = .edge .head 5 ∧
      (turnJ turn).symm (turnJ turn d).opposite = Tile.Checker.TreeStock.ym) ∨
    p = .edge .cap 14 :=
  @Tile.Construction.Prefix.EvenSealContact.star_recv_proof
end
