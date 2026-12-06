-- Prove2me | solution 1 for Tile.Construction.Orientation.Closure.evenHead_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T06:06:31.599056+00:00
-- url     : https://prove2.me/submissions/298912ea-5eb5-4126-9664-66647b145929

import Definitions.hex_e3.hex_0b.Def_Tile_Construction_Orientation_Launch_grp
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Theorems.hex_90.hex_5b.Thm_Tile_Construction_Head_ContactEven_U5_receiver_unique
import Init.Core
import Init.Data.Option.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean.Elab.Tactic.Omega
import Mathlib.Data.String.Basic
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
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
import Mathlib.Data.List.Basic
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
import Mathlib.Tactic
import Init.Data.List.Sublist
import Init.GetElem
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sets
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.List.BasicAux
import Init.Data.Nat.Lemmas
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Util
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Filter
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Init.Data.List.Lemmas
import Lean
import Mathlib.Data.List.Infix
import Lean.Elab.Tactic
import Init.Data.Nat.Internal.Linear
import Mathlib.Data.Finset.Empty
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Zip
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Option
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Init.Classical
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Vector.Basic
import Init.WFExtrinsicFix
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
import Init.Ext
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
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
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
import Mathlib.Order.Directed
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.System.IOError
import Init.System.ST
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic
import Mathlib.Tactic.SplitIfs
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.SimpLemmas
import Mathlib.Data.Nat.Nth
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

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

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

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

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

end Tile.Construction.Labels.SourceLabelGrammar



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

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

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

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_stock_image {j : Fin 4} {F : Tile.Construction.Family.Family String}
    {s : PhysicalTile 3 String} (hs : s ∈ F.stock) :
    tile j s ∈ (family j F).stock := by
  rw [stock_family]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

end Tile.Construction.Frames.Frozen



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

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- The direct-even repair and odd reader both retain the raw HEAD interfaces. -/
theorem reader_eq_raw (p b : Bool) : reader p b = rawTile p .head b .lu := by
  funext e
  cases p <;> simp [reader, Tile.Construction.Prefix.EvenStation.reader, readerTile,
    Tile.Construction.Prefix.Transition.hasTail]

/-- The even literal key is the restored direct-even HEAD reader. -/
theorem even_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[0] = family.gen (0 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- The odd literal key is the native odd HEAD reader. -/
theorem odd_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[1] = family.gen (1 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

end Tile.Construction.Prefix.Decrement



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

-- source: Tile.Construction.Head.EvenHeadExtras
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadExtras

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- For an odd PROBE LN label, the parity character already separates the query.
For an even one, constructor elimination exposes the fixed `P` in PROBE6;
no legal-prefix values or finite state catalogue are enumerated. -/
theorem probe_ln_append_ne_q (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (i : Fin 2) (tail : String) :
    Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.ln p s i)) ++ tail ≠ q := by
  cases p with
  | false =>
      cases s <;> intro he
      all_goals
        have hc := congrArg (fun a : String => a.toList[34]?) he
        dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.northPortSpell,
          Tile.Construction.Prefix.ProbeReader.northBase,
          Tile.Construction.Prefix.ProbeReader.stateSpell,
          Tile.Construction.Prefix.ProbeReader.paritySpell,
          Tile.Construction.Prefix.ProbeState.sourceName,
          labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          Tile.Construction.Prefix.State.sourceName] at hc
        simpa [String.toList_append] using hc
  | true =>
      intro he
      have hc := congrArg (fun a : String => a.toList[29]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        Tile.Construction.Prefix.ProbeReader.stateSpell,
        Tile.Construction.Prefix.ProbeReader.paritySpell,
        labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
        Tile.Construction.Prefix.State.sourceName] at hc
      simpa [String.toList_append] using hc

/-- Every PROBE north constructor has a source-prefix witness separating it
from the query, even after an arbitrary suffix has been appended. -/
theorem probe_north_append_ne_q (n : Tile.Construction.Prefix.ProbeReader.NorthPort)
    (tail : String) :
    Tile.Construction.Prefix.ProbeReader.labelSpell (.north n) ++ tail ≠ q := by
  cases n with
  | ln p s i => exact probe_ln_append_ne_q p s i tail
  | lo p s level =>
      intro he
      have hc := congrArg (fun a : String => a.toList[27]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc
  | bridge tr number outgoing =>
      intro he
      have hc := congrArg (fun a : String => a.toList[22]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[26]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- The appended form is needed for the actual side-zero repair. -/
theorem probe_label_append_ne_q (l : Tile.Construction.Prefix.ProbeReader.Label)
    (tail : String) : Tile.Construction.Prefix.ProbeReader.labelSpell l ++ tail ≠ q := by
  cases l with
  | north n => exact probe_north_append_ne_q n tail
  | guide p s port =>
      cases port <;> intro he
      all_goals
        have hc := congrArg (fun a : String => a.toList[7]?) he
        dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.guidePortSpell,
          labelSpell, northPortSpell, northBase] at hc
        simpa [String.toList_append] using hc
  | resetStart p key =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [q, Tile.Construction.Prefix.ProbeReader.labelSpell,
        labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- Every unrepaired semantic PROBE label excludes even HEAD LN0. -/
theorem probe_label_ne_q (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Tile.Construction.Prefix.ProbeReader.labelSpell l ≠ q := by
  simpa using probe_label_append_ne_q l ""

theorem probe_physical_no_q
    (a : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeReader.physicalSpell a e ≠ some q := by
  intro hf
  change (a e).map Tile.Construction.Prefix.ProbeReader.labelSpell = some q at hf
  obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_label_ne_q l hl

theorem probe_physical_append_no_q
    (a : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label)
    (e : Direction 3) (tail : String) :
    (Tile.Construction.Prefix.ProbeReader.physicalSpell a e).map (· ++ tail) ≠ some q := by
  intro hf
  obtain ⟨s, hs, hq⟩ := Option.map_eq_some_iff.mp hf
  change (a e).map Tile.Construction.Prefix.ProbeReader.labelSpell = some s at hs
  obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hs
  exact probe_label_append_ne_q l tail
    ((congrArg (fun text : String => text ++ tail) hl).trans hq)

/-- The actual repair keeps the original labels or appends the side-zero suffix;
its Boolean role selector need not be evaluated. -/
theorem probe_repair_no_q
    (a : PhysicalTile 3 Tile.Construction.Prefix.ProbeReader.Label) (e : Direction 3) :
    Tile.Construction.FrameZero.Probe.repair (Tile.Construction.Prefix.ProbeReader.physicalSpell a)
        e ≠
      some q := by
  intro hf
  unfold Tile.Construction.FrameZero.Probe.repair at hf
  split_ifs at hf
  · unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at hf
    split_ifs at hf
    · exact probe_physical_append_no_q a yp "#side0" hf
    · exact probe_physical_no_q a e hf
  · exact probe_physical_no_q a e hf

/-- All faces of the actual repaired PROBE station source exclude the query. -/
theorem probe_station_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
      (Tile.Construction.Prefix.ProbeFamily.stationTile i)) e ≠ some q
  exact probe_repair_no_q (Tile.Construction.Prefix.ProbeFamily.stationTile i) e

/-- Every source seal port is private seal/reset syntax or a PROBE launch. -/
theorem seal_spell_ne_q (p : Tile.Construction.Prefix.SealLN.Port) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p ≠ q := by
  cases p with
  | launch => exact probe_label_ne_q (.north (.lo true .head 3))
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
        Tile.Construction.Prefix.Stitch.resetEntry, Tile.Construction.Prefix.Stitch.returnExit,
        q, labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- All faces of the retained actual Q6E source seal exclude the query. -/
theorem seal_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro hf
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r e).map
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some q at hf
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hf
  exact seal_spell_ne_q p hp

/-- Reset grammar exclusion is independent of the retained-role selector. -/
theorem reset_spell_ne_q (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Tile.Construction.Prefix.ProbeResetLN.spell p ≠ q := by
  cases p with
  | launch parity => exact probe_label_ne_q (.north (.lo (!parity) .head 3))
  | _ =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
        q, labelSpell, northPortSpell, northBase] at hc
      simpa [String.toList_append] using hc

/-- All faces of the actual retained PROBE reset source exclude the query. -/
theorem probe_reset_no_q (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (e : Direction 3) :
    t e ≠ some q := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro hf
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r.1 e).map
    Tile.Construction.Prefix.ProbeResetLN.spell = some q at hf
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hf
  exact reset_spell_ne_q p hp

end Tile.Construction.Head.EvenHeadExtras



end

-- source: Tile.Construction.Head.EvenHeadStation
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

attribute [local irreducible] Tile.Construction.Family.Family.stock
    Tile.Construction.Family.Inventory.stock

/-- Observe a literal prefix without reducing its arbitrary suffix. -/
theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

/-- Associate the fixed query prefix before observing any character. -/
theorem query_prefix :
    query = "c43-r1-north[north17[base,ln[" ++
      (paritySpell false ++ "," ++ stateSpell false .head ++ "," ++
        toString (0 : Fin 2).val ++ "]" ++ "]]") := by
  change (("c43-r1-north[north17[base," ++
    ("ln[" ++ paritySpell false ++ "," ++ stateSpell false .head ++ "," ++
      toString (0 : Fin 2).val ++ "]")) ++ "]]") = _
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" from rfl]
  simp only [String.append_assoc]

theorem query_char0 : query.toList[0]? = some 'c' := by
  rw [query_prefix,
    prefix_char 0 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

theorem query_char7 : query.toList[7]? = some 'n' := by
  rw [query_prefix,
    prefix_char 7 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

theorem query_char22 : query.toList[22]? = some 'a' := by
  rw [query_prefix,
    prefix_char 22 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

theorem query_char27 : query.toList[27]? = some 'n' := by
  rw [query_prefix,
    prefix_char 27 "c43-r1-north[north17[base,ln[" _ (by simp)] <;> rfl

theorem prefix_ne_query (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length)
    (hne : pre.toList[k]? ≠ query.toList[k]?) : pre ++ tail ≠ query := by
  intro he
  have hc := congrArg (fun text : String => text.toList[k]?) he
  rw [prefix_char k pre tail hk] at hc
  exact hne hc

theorem wrapped_ne_query (l : Label) :
    labelSpell (.downDown l) ≠ query := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]") ≠ query
  simpa only [String.append_assoc] using
    prefix_ne_query 0 "z9-down[z9-down[" (labelSpell l ++ "]]")
      (by simp) (by rw [query_char0]; simp)

/-- Constructor-prefix separation is independent of every state/index payload. -/
theorem noLN_label_ne_query (l : Label) (h : lnKey l = none) :
    Tile.Construction.Prefix.EvenStation.evenSpell l ≠ query := by
  cases l with
  | north n =>
    cases n with
    | ln p s i => cases h
    | lo p s n =>
      change (("c43-r1-north[north17[base," ++ ("lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "," ++ toString n ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "lo[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | bi p s =>
      change (("c43-r1-north[north17[base," ++ ("bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "bi[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | cp p s =>
      change (("c43-r1-north[north17[base," ++ ("cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "cp[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | branch p s b =>
      change (("c43-r1-north[north17[base," ++ ("branch[" ++ paritySpell p ++ "," ++
          stateSpell p s ++ "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "branch[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | q p s b =>
      change (("c43-r1-north[north17[base," ++ ("q[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "q[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | d p s b =>
      change (("c43-r1-north[north17[base," ++ ("d[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "d[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | sa p s b =>
      change (("c43-r1-north[north17[base," ++ ("sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++
          "," ++ bitSpell b ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "sa[")
          (paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | store tr edge =>
      change (("c43-r1-north[north17[base," ++ ("store[" ++ transitionSpell tr ++ "," ++
          storeEdgeSpell edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "store[")
          (transitionSpell tr ++ "," ++ storeEdgeSpell edge ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | northPath tr edge =>
      change (("c43-r1-north[north17[base," ++ ("np[" ++ transitionSpell tr ++ "," ++
          toString edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "np[")
          (transitionSpell tr ++ "," ++ toString edge ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | evenJog tr edge =>
      change (("c43-r1-north[north17[base," ++ ("even-jog[" ++ transitionSpell tr ++ "," ++
          toString edge.val ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "even-jog[")
          (transitionSpell tr ++ "," ++ toString edge.val ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | evenDrop tr edge =>
      change (("c43-r1-north[north17[base," ++ ("even-drop[" ++ transitionSpell tr ++ "," ++
          toString edge.val ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "even-drop[")
          (transitionSpell tr ++ "," ++ toString edge.val ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | oddRepair tr edge =>
      change (("c43-r1-north[north17[base," ++ ("odd-repair[" ++ transitionSpell tr ++ "," ++
          toString edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "odd-repair[")
          (transitionSpell tr ++ "," ++ toString edge ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | returnPath tr edge =>
      change (("c43-r1-north[north17[base," ++ ("return[" ++ transitionSpell tr ++ "," ++
          toString edge ++ "]")) ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 27 ("c43-r1-north[north17[base," ++ "return[")
          (transitionSpell tr ++ "," ++ toString edge ++ "]" ++ "]]") (by simp)
              (by rw [query_char27]; simp)
    | bridge tr number outgoing =>
      change ("c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 22 "c43-r1-north[north17[bridge,"
          (transitionSpell tr ++ "," ++ toString number.val ++ "," ++
            (if outgoing then "out" else "in") ++ "]]")
          (by simp) (by rw [query_char22]; simp)
  | downDown l => exact wrapped_ne_query l
  | guide p s port =>
    cases port with
    | entrance =>
      change ("c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 7 "c43-r1-guide-in[" (paritySpell p ++ "," ++ sourceName s ++ "]")
          (by simp) (by rw [query_char7]; simp)
    | edge i =>
      change ("c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          toString i.val ++ "]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 7 "c43-r1-edge[guide," (paritySpell p ++ "," ++ sourceName s ++ "," ++
            toString i.val ++ "]")
          (by simp) (by rw [query_char7]; simp)
    | fork =>
      change ("c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]") ≠ query
      simpa only [String.append_assoc] using
        prefix_ne_query 7 "c43-r1-guide-fork[" (paritySpell p ++ "," ++ sourceName s ++ "]")
          (by simp) (by rw [query_char7]; simp)
  | entryRoute =>
    change "c43-r1-Q6SER[entry-route]" ≠ query
    simpa only [String.append_empty] using
      prefix_ne_query 7 "c43-r1-Q6SER[entry-route]" ""
        (by simp) (by rw [query_char7]; simp)
  | resetStart p key =>
    change ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-reset-start[" (paritySpell p ++ "," ++ resetKeySpell key ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | doubleIn p s b =>
    change ("c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        bitSpell b ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-Q6SER-double-in[" (paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | doubleOut p s b =>
    change ("c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        bitSpell b ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-Q6SER-double-out[" (paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | doubleEdge p s b i =>
    change ("c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        bitSpell b ++ "," ++ toString i.val ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-edge[Q6SER,double-store,"
          (paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "," ++ toString i.val ++
          "]")
        (by simp) (by rw [query_char7]; simp)
  | markIn p s =>
    change ("c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-Q6SEAL-mark[" (guidePortSpell p s .entrance ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | markEdge p s i =>
    change ("c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++ "," ++ toString i ++
        "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-edge[Q6SEAL,mark," (guidePortSpell p s .entrance ++ "," ++
          toString i ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | backwriteIn =>
    change "c43-r1-Q6SER[backwrite,e,in]" ≠ query
    simpa only [String.append_empty] using
      prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,in]" ""
        (by simp) (by rw [query_char7]; simp)
  | backwriteEdge i =>
    change ("c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]") ≠ query
    simpa only [String.append_assoc] using
      prefix_ne_query 7 "c43-r1-edge[Q6SER,backwrite,o," (toString i.val ++ "]")
        (by simp) (by rw [query_char7]; simp)
  | backwriteResume =>
    change "c43-r1-Q6SER[backwrite,e,resume]" ≠ query
    simpa only [String.append_empty] using
      prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,resume]" ""
        (by simp) (by rw [query_char7]; simp)

theorem noLN_port_ne_query (g : Option Label) (h : g.bind lnKey = none) :
    g.map Tile.Construction.Prefix.EvenStation.evenSpell ≠ some query := by
  intro hf
  obtain ⟨l, hg, hl⟩ := Option.map_eq_some_iff.mp hf
  have hk : lnKey l = none := by simpa only [hg, Option.bind_some] using h
  exact noLN_label_ne_query l hk hl

theorem noLN_tile_ne_query (t : PhysicalTile 3 Label) (h : NoLN t)
    (e : Direction 3) : Tile.Construction.Prefix.EvenStation.spellTile t e ≠ some query :=
  noLN_port_ne_query (t e) (h e)

theorem wrap_noLN (s : State) (t : PhysicalTile 3 Label)
    (h : NoLN t) : NoLN (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, lnKey] using h e
  · exact h e

theorem northRun_noLN (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    NoLN (northRunTile false s b i) := by
  intro e
  unfold northRunTile tile2
  split_ifs <;> rfl

theorem rawStore_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ rawStorePiece false s b) : NoLN t := by
  have hh : ∀ a ∈ rawStorePiece false s b, NoLN a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | (intro a ha; exact False.elim (List.not_mem_nil ha))
      | (intro i hi; exact northRun_noLN s b i)
      | (intro e
         try simp only [startTile, bridgeStartTile, northCornerTile, northRunTile,
           Bool.false_eq_true, ↓reduceIte, tile2]
         split_ifs <;> rfl)
  exact hh (q,t) hm

theorem shiftedStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (shiftedStoreTile false s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

theorem nativeStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeStoreTile false s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedStore_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece false s b) :
    NoLN (nativeStoreTile false s b q t) := by
  apply nativeStoreTile_noLN
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_flatMap.mp h
  have ht := rawStore_noLN s b q0 t0 hm
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      intro e
      simp only [storeBridge, tile2]
      split_ifs <;> rfl
    · rcases he with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noLN s b q0 t0 ht
  · rcases he with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noLN s b q0 t0 ht

theorem double_noLN (s : State) (b : Bool) (i : Fin 28) :
    NoLN (Tile.Construction.Prefix.EvenStation.doubleTile s b i) := by
  intro e
  unfold Tile.Construction.Prefix.EvenStation.doubleTile
  split_ifs <;> rfl

theorem returnTile_noLN (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoLN (shiftedReturnTile false s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeReturnTile false s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedReturn_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece false s b) :
    NoLN (nativeReturnTile false s b q t) := by
  apply nativeReturnTile_noLN
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      exact returnTile_noLN s b i
    · rcases he with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases he with ⟨rfl,rfl⟩
    exact returnTile_noLN s b i

theorem shiftedLo_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail false s b) :
    NoLN (nativeLoTile false s b q t) := by
  have hn : NoLN t := by
    simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      intro e
      simp only [tile2]
      split_ifs <;> rfl
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noLN s t hn e

theorem marker_noLN (s : State) (i : Fin 90) :
    NoLN (markerTile false s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem guide_noLN (s : State) (b : Bool)
    (q : Position 3) (i : Fin 63) :
    NoLN (firstGuideTile false s b q (guideTile false (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noLN (s : State) (b : Bool) :
    NoLN (forkTile false s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

/-- Reindex the real even source before looking at physical label equality. -/
theorem native_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Tile.Construction.Prefix.EvenStation.native s b) :
    (∃ r : Role, t = Tile.Construction.Prefix.EvenStation.reader s b r) ∨ NoLN t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    exact Or.inl ⟨r, (congrArg Prod.snd he).symm⟩
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedStore_source_noLN s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noLN s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noLN s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noLN s b q0 t0 hm

theorem backwriteIn_ne_query :
    Tile.Construction.Prefix.EvenStation.backwriteIn ≠ query := by
  change "c43-r1-Q6SER[backwrite,e,in]" ≠ query
  simpa only [String.append_empty] using
    prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,in]" ""
      (by simp) (by rw [query_char7]; simp)

theorem backwriteResume_ne_query :
    Tile.Construction.Prefix.EvenStation.backwriteResume ≠ query := by
  change "c43-r1-Q6SER[backwrite,e,resume]" ≠ query
  simpa only [String.append_empty] using
    prefix_ne_query 7 "c43-r1-Q6SER[backwrite,e,resume]" ""
      (by simp) (by rw [query_char7]; simp)

theorem backwriteEdge_ne_query (i : Nat) :
    Tile.Construction.Prefix.EvenStation.backwriteEdge i ≠ query := by
  change ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]") ≠ query
  simpa only [String.append_assoc] using
    prefix_ne_query 7 "c43-r1-edge[Q6SER,backwrite,e," (toString i ++ "]")
      (by simp) (by rw [query_char7]; simp)

theorem detour_no_query (i : Fin Tile.Construction.Prefix.EvenStation.detour.length)
    (e : Direction 3) : Tile.Construction.Prefix.EvenStation.detourTile i e ≠ some query := by
  intro hf
  unfold Tile.Construction.Prefix.EvenStation.detourTile at hf
  beta_reduce at hf
  split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
  all_goals first
    | exact backwriteIn_ne_query hf
    | exact backwriteEdge_ne_query _ hf
    | exact backwriteResume_ne_query hf

theorem station_query_reader (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q,t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (hf : t xm = some query) :
    ∃ r : Role, t = Tile.Construction.Prefix.EvenStation.spellTile
      (Tile.Construction.Prefix.EvenStation.reader s b r) := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩,hsource,he⟩ := List.mem_map.mp hm
    cases he
    rcases List.mem_append.mp hsource with hn | hn
    · rcases native_reader_or_noLN s b q0 t0 hn with ⟨r,hr⟩ | hn
      · exact ⟨r, congrArg Tile.Construction.Prefix.EvenStation.spellTile hr⟩
      · exact False.elim (noLN_tile_ne_query t0 hn xm hf)
    · split_ifs at hn
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hn
        cases he
        exact False.elim (noLN_tile_ne_query _ (marker_noLN (step s b).2 i) xm hf)
      · simp at hn
  · split_ifs at hm
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
      cases he
      exact False.elim (detour_no_query i xm hf)
    · simp at hm
  · obtain ⟨⟨q0,t0⟩,hsource,he⟩ := List.mem_map.mp hm
    cases he
    rcases List.mem_append.mp hsource with hg | hg
    · obtain ⟨⟨q1,t1⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0
      cases he
      exact False.elim (noLN_tile_ne_query _ (guide_noLN s b _ i) xm hf)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      cases hg
      exact False.elim (noLN_tile_ne_query _ (fork_noLN s b) xm hf)

/-- All non-LN/PB reader roles avoid LN even after the direct-even LU fix. -/
theorem reader_xm_key (s : State) (b : Bool) (r : Role) :
    ((Tile.Construction.Prefix.EvenStation.reader s b r) xm).bind lnKey =
      match r with
      | .ln => some (false,s,0)
      | .pb => some (false,s,1)
      | _ => none := by
  cases r <;> cases b
  all_goals
    by_cases hs : s = .head
    · subst s
      simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile, hasTail, lnKey,
        xm, xp, ym, yp, zm, zp]
    · cases ht : hasTail s <;>
        simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile, hs, ht, lnKey,
          xm, xp, ym, yp, zm, zp]

theorem ln_render (s : State) (i : Fin 2) :
    labelSpell (.north (.ln false s i)) =
      lnStem s ++ ("," ++ toString i.val ++ "]]]") := by
  change
    (("c43-r1-north[north17[base," ++
      ("ln[" ++ paritySpell false ++ "," ++ stateSpell false s ++ "," ++
        toString i.val ++ "]")) ++ "]]") =
      ("c43-r1-north[north17[base," ++
        ("ln[" ++ paritySpell false ++ "," ++ stateSpell false s)) ++
          ("," ++ toString i.val ++ "]]]")
  rw [show "]]]" = "]" ++ "]]" from rfl]
  simp only [String.append_assoc]

theorem ln_one_ne_query (s : State) :
    labelSpell (.north (.ln false s 1)) ≠ query := by
  intro h
  change labelSpell (.north (.ln false s 1)) =
    labelSpell (.north (.ln false .head 0)) at h
  rw [ln_render, ln_render] at h
  have hc := congrArg (fun a : String => a.toList.reverse[3]?) h
  simp only [String.toList_append, List.reverse_append] at hc
  change (some '1' : Option Char) = some '0' at hc
  have hn := congrArg Char.toNat (Option.some.inj hc)
  change (49 : Nat) = 48 at hn
  cases hn

theorem pb_no_query (s : State) (b : Bool) :
    Tile.Construction.Prefix.EvenStation.spellTile (Tile.Construction.Prefix.EvenStation.reader s
        b .pb) xm ≠
      some query := by
  intro hf
  cases ht : hasTail s <;>
    simp [Tile.Construction.Prefix.EvenStation.spellTile,
        Tile.Construction.Prefix.EvenStation.reader,
      readerTile, rawTile, Tile.Construction.Prefix.EvenStation.evenSpell, ht, xm, xp, zm] at hf
  · exact ln_one_ne_query s hf
  · exact wrapped_ne_query _ hf

theorem reader_query_role (s : State) (b : Bool) (r : Role)
    (hf : Tile.Construction.Prefix.EvenStation.spellTile
      (Tile.Construction.Prefix.EvenStation.reader s b r) xm = some query) : r = .ln := by
  cases r <;> first
    | rfl
    | exact False.elim (pb_no_query s b hf)
    | exact False.elim (noLN_port_ne_query _ (by rw [reader_xm_key]) hf)

theorem ln_physical_of_input (s : State) (b : Bool)
    (hf : Tile.Construction.Prefix.EvenStation.spellTile
      (Tile.Construction.Prefix.EvenStation.reader s b .ln) xm = some query) :
    Tile.Construction.Prefix.EvenStation.spellTile
      (Tile.Construction.Prefix.EvenStation.reader s b .ln) = receiver := by
  cases ht : hasTail s
  · have he : labelSpell (.north (.ln false s 0)) =
        labelSpell (.north (.ln false .head 0)) := by
      simpa [Tile.Construction.Prefix.EvenStation.spellTile,
          Tile.Construction.Prefix.EvenStation.reader,
        readerTile, rawTile, Tile.Construction.Prefix.EvenStation.evenSpell, query, ht, xm, xp, zm]
        using hf
    rw [ln_render, ln_render] at he
    have hs : lnStem s = lnStem .head := (String.append_left_inj _).mp he
    funext e
    by_cases hx : e = xm <;> by_cases hp : e = xp <;>
      simp_all [receiver, Tile.Construction.Prefix.EvenStation.spellTile,
        Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile,
        Tile.Construction.Prefix.EvenStation.evenSpell, hasTail, ht, ln_render, xm, xp, zm]
  · have he : labelSpell (.downDown (.north (.ln false s 0))) = query := by
      simpa [Tile.Construction.Prefix.EvenStation.spellTile,
          Tile.Construction.Prefix.EvenStation.reader,
        readerTile, rawTile, Tile.Construction.Prefix.EvenStation.evenSpell, ht, xm, xp, zm]
        using hf
    exact False.elim (wrapped_ne_query _ he)

/-- Source membership retains station, bit, and actual placement before quotienting. -/
theorem mem_station_iff (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.EvenStation.family.stock ↔
      ∃ (s : State) (b : Bool) (q : Position 3),
        (q,t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  constructor
  · rintro ⟨i,rfl⟩
    let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
    exact ⟨i.1.1, i.1.2, cell.1, List.getElem_mem i.2.isLt⟩
  · rintro ⟨s,b,q,hm⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    refine ⟨⟨(s,b), ⟨i,hi⟩⟩, ?_⟩
    exact congrArg Prod.snd he

theorem receiver_unique (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (hf : t xm = some query) : t = receiver := by
  obtain ⟨s,b,q,hm⟩ := (mem_station_iff t).mp ht
  obtain ⟨r,hr⟩ := station_query_reader s b q t hm hf
  rw [hr] at hf ⊢
  have hrole := reader_query_role s b r hf
  subst r
  exact ln_physical_of_input s b hf

theorem receiver_input : receiver xm = some query := by
  rfl

theorem receiver_bit_independent (b : Bool) :
    Tile.Construction.Prefix.EvenStation.spellTile
      (Tile.Construction.Prefix.EvenStation.reader .head b .ln) = receiver := by
  rfl

theorem receiver_member : receiver ∈ Tile.Construction.Prefix.EvenStation.family.stock := by
  apply (mem_station_iff receiver).mpr
  refine ⟨.head, false, readerPos false .ln, ?_⟩
  have hr : (readerPos false .ln, Tile.Construction.Prefix.EvenStation.reader .head false .ln) ∈
      Tile.Construction.Prefix.EvenStation.native .head false := by
    simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append]
    apply Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inl
    exact List.mem_map.mpr ⟨.ln, by simp, rfl⟩
  have hn : (readerPos false .ln, Tile.Construction.Prefix.EvenStation.reader .head false .ln) ∈
      Tile.Construction.Prefix.EvenStation.native .head false ++
        (if hasTail .head then markerPiece false (step .head false).2 else []) :=
    List.mem_append_left _ hr
  have hs : (readerPos false .ln, receiver) ∈
      (Tile.Construction.Prefix.EvenStation.native .head false ++
        (if hasTail .head then markerPiece false (step .head false).2 else [])).map
          (fun (q,t) => (q,Tile.Construction.Prefix.EvenStation.spellTile t)) :=
    List.mem_map.mpr ⟨_, hn, rfl⟩
  unfold Tile.Construction.Prefix.EvenStation.stationPiece
  exact List.mem_append_left _ (List.mem_append_left _ hs)

/-- Full local xm fibre in the actual source-role even station. -/
theorem station_fibre :
    Tile.Construction.Prefix.EvenStation.family.fibre xm (some query) = {receiver} := by
  ext t
  constructor
  · intro ht
    obtain ⟨hm,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    exact Finset.mem_singleton.mpr (receiver_unique t hm hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact Tile.Construction.Family.Family.mem_fibre.mpr ⟨receiver_member, receiver_input⟩

end Tile.Construction.Head.EvenHeadStation



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- **Every Q6SER state name begins with `Q6SER.`** (one case per state constructor). -/
theorem q6ser_name_stem (s : Tile.Construction.Prefix.State.State) :
    ∃ r, Tile.Construction.Prefix.State.sourceName s = "Q6SER." ++ r := by
  have key : ("Q6SER." : String).toList <+: (Tile.Construction.Prefix.State.sourceName
      s).toList := by
    cases s <;>
      simp only [Tile.Construction.Prefix.State.sourceName, ← String.append_assoc,
          String.reduceAppend] <;>
      repeat (first
        | (decide)
        | apply prefix_append_str)
  obtain ⟨t, ht⟩ := key
  refine ⟨String.ofList t, ?_⟩
  calc Tile.Construction.Prefix.State.sourceName s
        = String.ofList (Tile.Construction.Prefix.State.sourceName s).toList :=
            (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_ne_rbracket {j : Fin 4} (hj : j ≠ 0) : digit j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_ne_zero {j : Fin 4} (hj : j ≠ 0) : digit j ≠ '0' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

theorem Shaped.ne_digit {ℓ : String} (h : Shaped ℓ) {j : Fin 4} (hj : j ≠ 0) :
    lastChar ℓ ≠ some (digit j) := by
  intro hd
  rcases h with hc | hc
  · exact digit_ne_rbracket hj (Option.some.inj (hd.symm.trans hc))
  · exact digit_ne_zero hj (Option.some.inj (hd.symm.trans hc))

theorem Shaped.unframed {m : String} (h : Shaped m) : Unframed m := by
  intro j hj ℓ hm
  exact h.ne_digit hj (by rw [hm, lastChar_label hj])

theorem Closed.unframed {m : String} (h : Closed m) : Unframed m :=
  Shaped.unframed (Or.inl h)

theorem unframed_of_closed_or_side {ℓ : String} (h : Closed ℓ ∨ ∃ a, ℓ = a ++ "#side0") :
    Unframed ℓ := by
  rcases h with h | ⟨a, rfl⟩
  · exact Closed.unframed h
  · refine Shaped.unframed (Or.inr ?_)
    rw [lastChar_append _ (by decide)]
    rfl

/-- **A closed source label framed in any frame never equals a non-closed source label framed
in a nonzero frame.** -/
theorem label_ne_of_closed {j j' : Fin 4} (hj' : j' ≠ 0) {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' ≠ some ']') : label j ℓ ≠ label j' ℓ' := by
  intro h
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj : j = 0
  · subst hj
    rw [Tile.Construction.Frames.Frozen.label_zero] at h
    have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
    exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
  · have h1 : some (digit j) = some (digit j') := by
      rw [← lastChar_label hj, ← lastChar_label hj', h]
    have hjj := digit_injective hj hj' (Option.some.inj h1)
    subst hjj
    have hℓℓ := Tile.Construction.Frames.Frozen.label_injective j h
    subst hℓℓ
    exact hℓ' hℓ0

/-- A closed source label framed in any frame never equals a `0`-terminated source label framed
in any frame. -/
theorem label_ne_of_closed_zero {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' = some '0') : label j ℓ ≠ label j' ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero]
    intro h
    by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      subst h
      exact absurd (hℓ0.symm.trans hℓ') (by decide)
    · have h1 : lastChar (label j ℓ) = some '0' := by rw [h, hℓ']
      rw [lastChar_label hj] at h1
      exact digit_ne_zero hj (Option.some.inj h1)
  · exact label_ne_of_closed hj' hℓ (by rw [hℓ']; decide)

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (oldFork seamLabel outputDir Delete6)

open Tile.Construction.FrameZero.ApexSeamRepair (seamFork seamRepairAll)

open Tile.Construction.Frames.Frozen (label suffix tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

theorem tile_turn (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turn j e) = (t e).map (label j) := by
  change (t ((turn j).symm (turn j e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem turn_opp (j : Fin 4) (e : Direction 3) : turn j e.opposite = (turn j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem mem_installed_iff (F : Tile.Construction.Family.Family String) (x : PhysicalTile 3 String) :
    x ∈ (installed F).stock ↔ ∃ y ∈ F.stock, seamRepairAll y = x := by
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- An installed tile is a surviving v7g tile of the family, or the seam key that replaced an
old fork of the family (as `Tile.Construction.Family.ExemptWorld.mem_installed_family_cases`). -/
theorem mem_installed_cases {F : Tile.Construction.Family.Family String} {x : PhysicalTile 3 String}
    (hx : x ∈ (installed F).stock) :
    (x ∈ F.stock ∧ ¬ Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = seamFork j p ∧ oldFork j p ∈ F.stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_iff F x).1 hx
  by_cases hd : Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

/-- The output face of an old fork carries the framed side-zero reset-terminal label. -/
theorem oldFork_output (j : Fin 4) (p : Bool) :
    oldFork j p (outputDir j) = some (label j (sideZeroLabel p)) := by
  unfold oldFork outputDir
  rw [tile_turn]
  rfl

theorem lastChar_sideZero (p : Bool) : lastChar (sideZeroLabel p) = some '0' := by
  rw [lastChar_append _ (by decide)]
  rfl

/-- The seam label is the frame-`2` image of a side-tagged (not closed) source label. -/
theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    seamLabel s p = label 2 (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) := rfl

theorem lastChar_seamSpell (s : Fin 4) (p : Bool) :
    lastChar (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) ≠ some ']' := by
  change lastChar (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
      ("#side" ++ toString s.val)) ≠ _
  rw [lastChar_append _ (by fin_cases s <;> decide)]
  fin_cases s <;> decide

/-- A seam fork's output face never carries a closed framed label. -/
theorem seamFork_output_ne (j'' : Fin 4) (p : Bool) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) :
    seamFork j'' p (outputDir j'') ≠ some (label j ℓ) := by
  rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output, seamLabel_eq]
  intro h
  exact label_ne_of_closed (by decide) hℓ (lastChar_seamSpell _ p) (Option.some.inj h).symm

/-- **The installed tile presents the framed label on the turned face** (a closed label is never
on the replaced output face of an old fork). -/
theorem inst_face (j : Fin 4) (u : PhysicalTile 3 String) (e0 : Direction 3) (ℓ : String)
    (hℓ : Closed ℓ) (hu : u e0 = some ℓ) :
    seamRepairAll (tile j u) (turn j e0) = some (label j ℓ) := by
  by_cases hdel : Delete6 (tile j u)
  · obtain ⟨j'', p, -, hold⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdel
    rw [hold, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    by_cases hout : turn j e0 = outputDir j''
    · exfalso
      have h1 : tile j u (turn j e0) = some (label j ℓ) := by
        rw [tile_turn, hu]
        rfl
      rw [hout, hold, oldFork_output] at h1
      exact label_ne_of_closed_zero hℓ (lastChar_sideZero p) (Option.some.inj h1).symm
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hold,
        tile_turn, hu]
      rfl
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hdel, tile_turn,
      hu]
    rfl

/-- **A framed source tile presents a framed class label only in its own frame.** -/
theorem framed_frame_eq {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Shaped ℓ) (hℓc : Cls ℓ)
    {d : Direction 3} (h : tile j' y d = some (label j ℓ)) : j' = j := by
  by_contra hjj
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero] at hml
    have hj : j ≠ 0 := fun h0 => hjj h0.symm
    have hcm : Cls m := by
      rw [hml]
      exact hCls _ _ hℓc
    exact hcls y hy _ m hm hcm j hj ℓ hml
  · by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at hml
      have h1 : lastChar ℓ = some (digit j') := by rw [← hml, lastChar_label hj']
      exact hℓ.ne_digit hj' h1
    · have h1 : some (digit j') = some (digit j) := by
        rw [← lastChar_label hj', ← lastChar_label hj, hml]
      exact hjj (digit_injective hj' hj (Option.some.inj h1))

/-- **Receivers in a frozen-frame family at a framed closed class label come from the same frame
and the frame-zero face.** -/
theorem framed_recv {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) (hℓc : Cls ℓ)
    {d0 : Direction 3} (h : tile j' y (turn j d0) = some (label j ℓ)) :
    j' = j ∧ y d0 = some ℓ := by
  have hjj := framed_frame_eq hy hCls hcls (Or.inl hℓ) hℓc h
  subst hjj
  refine ⟨rfl, ?_⟩
  rw [tile_turn] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  rw [hm, Tile.Construction.Frames.Frozen.label_injective j' hml]

/-- **The installed fibre of a frozen-frame family at a framed closed class label.**  In the
frame of the label it is the installation image of the frame-zero fibre; in every other frame it
is empty.  `hk` identifies the v7g family `F` as the frame-`j'` image of the frame-zero family
`F0`; `hcls` says the class labels of `F0` are unframed; `hside` that the side-zero
reset-terminal tag of the old forks is in the class (it is read on the output face of a seam
fork of another frame). -/
theorem recv_frame (F0 F : Tile.Construction.Family.Family String) (j' : Fin 4)
    (hk : F.stock = F0.stock.image (tile j'))
    (Cls : String → Prop) (hCls : ∀ a b, Cls a → Cls (a ++ b)) (hcls : ClassShaped F0 Cls)
    (hside : ∀ p, Cls (sideZeroLabel p))
    (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hℓc : Cls ℓ) (d0 : Direction 3) :
    Recv F (turn j d0) (label j ℓ) =
      if j' = j then (F0.fibre d0 (some ℓ)).image (fun y => seamRepairAll (tile j y)) else ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxs, hxd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
    rcases mem_installed_cases hxs with ⟨hold, hnd⟩ | ⟨j'', p, -, rfl, hold⟩
    · rw [hk] at hold
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hold
      obtain ⟨rfl, hyd⟩ := framed_recv hy hCls hcls hℓ hℓc hxd
      rw [if_pos rfl]
      refine Finset.mem_image.mpr ⟨y, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, hyd⟩, ?_⟩
      exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hnd
    · rw [hk] at hold
      obtain ⟨y0, hy0, hy0e⟩ := Finset.mem_image.mp hold
      -- the old fork of frame `j''` is the frame-`j'` image of `y0`: so `j' = j''`
      have hfr : j' = j'' := by
        have hout : tile j' y0 (turn j'' Tile.Construction.Race.Race55Source.yp) =
            some (label j'' (sideZeroLabel p)) := by
          rw [hy0e]
          exact oldFork_output j'' p
        exact framed_frame_eq hy0 hCls hcls (Or.inr (lastChar_sideZero p)) (hside p) hout
      subst hfr
      by_cases hout : turn j d0 = outputDir j'
      · rw [hout] at hxd
        exact absurd hxd (seamFork_output_ne j' p hℓ)
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hy0e]
          at hxd
        obtain ⟨rfl, hyd⟩ := framed_recv hy0 hCls hcls hℓ hℓc hxd
        rw [if_pos rfl]
        refine Finset.mem_image.mpr ⟨y0, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy0, hyd⟩,
            ?_⟩
        rw [hy0e, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
  · intro hx
    by_cases hjj : j' = j
    · subst hjj
      rw [if_pos rfl] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hyd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
      refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, inst_face j' y d0 ℓ hℓ hyd⟩
      refine (mem_installed_iff F _).mpr ⟨tile j' y, ?_, rfl⟩
      rw [hk]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · rw [if_neg hjj] at hx
      exact absurd hx (Finset.notMem_empty _)

/-- **Every label of the structural Q6E source is unframed** (closed or side-zero tagged,
`Tile.Construction.Prefix.EvenSourceLabels.base_closed`). -/
theorem classShaped_q6e (Cls : String → Prop) :
    ClassShaped Tile.Construction.Prefix.Lo3PrefixEven.sourceBase Cls :=
  fun y hy d m hm _ =>
      unframed_of_closed_or_side (Tile.Construction.Prefix.EvenSourceLabels.base_closed y hy d m hm)

end Tile.Construction.FrameZero.ProbeTailOwnFibre



end

-- source: Tile.Construction.Head.EvenHeadPrefixEven
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadPrefixEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Head.EvenHeadStation

attribute [local irreducible] Tile.Construction.Family.Family.stock
    Tile.Construction.Family.Inventory.stock

theorem fibre_empty_of_no_query (F : Tile.Construction.Family.Family String)
    (h : ∀ (t : PhysicalTile 3 String), t ∈ F.stock → t xm ≠ some query) :
    F.fibre xm (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hm,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  exact h t hm hf

theorem seal_fibre_empty :
    Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _ (fun t ht => Tile.Construction.Head.EvenHeadExtras.seal_no_q t ht xm)

theorem probe_station_fibre_empty :
    Tile.Construction.FrameZero.Probe.stationFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _
    (fun t ht => Tile.Construction.Head.EvenHeadExtras.probe_station_no_q t ht xm)

theorem probe_reset_fibre_empty :
    Tile.Construction.FrameZero.Probe.resetFamily.fibre xm (some query) = ∅ :=
  fibre_empty_of_no_query _
    (fun t ht => Tile.Construction.Head.EvenHeadExtras.probe_reset_no_q t ht xm)

/-- Exact full local receiver fibre, including every actual source summand. -/
theorem sourceBase_fibre :
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre xm (some query) = {receiver} := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.fibre_union,
    station_fibre, seal_fibre_empty, probe_station_fibre_empty,
    probe_reset_fibre_empty, Finset.union_empty]

end Tile.Construction.Head.EvenHeadPrefixEven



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

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

theorem not_cover_of_three {α : Type} (t : PhysicalTile 3 α)
    (h3 : ThreePorts t) : ¬ PortCover t := by
  rintro ⟨u,v,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h3
  rcases h a ha with hau | hav <;>
    rcases h b hb with hbu | hbv <;>
    rcases h c hc with hcu | hcv <;> simp_all

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

theorem three_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : ThreePorts t) : ThreePorts (GlueLift.liftTile f t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,(map_ne_none f _).mpr ha,
    (map_ne_none f _).mpr hb,(map_ne_none f _).mpr hc⟩

theorem three_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : ThreePorts t) :
    ThreePorts (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  refine ⟨π a,π b,π c,fun h => hab (π.injective h),
    fun h => hac (π.injective h),fun h => hbc (π.injective h),?_,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using ha
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hb
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hc

/-- The three source fork ports are distinct for every symbolic parity. -/
theorem nativeFork_three (p : Bool) : ThreePorts (Tile.Construction.Race.Race55Source.nativeTile
    (.fork p)) := by
  refine ⟨Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Tile.Construction.Race.Race55Source.nativeTile,
      Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp]

theorem sideZeroFork_three (t : PhysicalTile 3 String) (h : ThreePorts t) :
    ThreePorts (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have hs (d : Direction 3) : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d ≠ none ↔
      t d ≠ none := by
    by_cases hd : d = yp <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,hd,
        map_ne_none]
  exact ⟨a,b,c,hab,hac,hbc,(hs a).mpr ha,(hs b).mpr hb,(hs c).mpr hc⟩

/-- All actual P5-deleted fork functions retain three ports after framing. -/
theorem oldFork_three (j : Fin 4) (p : Bool) :
    ThreePorts (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  apply three_image
  apply sideZeroFork_three
  apply three_lift
  exact nativeFork_three p

end Tile.Construction.Passes.Delay.DepositRepairStock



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

-- source: Tile.Construction.Probe.TailOwnPlatform
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailOwnPlatform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zp)

open Tile.Construction.FrameZero.ApexSeamRepair (seamRepairAll)

open Tile.Construction.Frames.Frozen (label tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnBase

theorem q6e_stock (j' : Fin 4) :
    (Inv.family (.q6e j')).stock = Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock.image
        (tile j') := by
  change
      (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase).stock = _
  exact Tile.Construction.Frames.Frozen.stock_family _ _

end Tile.Construction.Probe.TailOwnPlatform



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem query_mode (q : Query) : ∃ stem μ,
    querySpell q = stem ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
  cases q with
  | reset μ p t =>
    refine ⟨"c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]",μ,?_⟩
    unfold querySpell Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [show "]~" = "]" ++ "~" from by decide]
    simp only [String.append_assoc]
  | tail μ p k => exact ⟨_,μ,rfl⟩
  | excursion μ p ph b f z n => exact ⟨_,μ,rfl⟩

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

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

/-- Q6 north LO states begin with Q6SER, including both parities. -/
theorem q6_north_head (port : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    Head (Tile.Construction.Prefix.Spelling.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase,
      Tile.Construction.Prefix.Spelling.stateSpell, Tile.Construction.Prefix.Spelling.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> ((
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The complete Q6 typed spelling grammar, before framing. -/
theorem q6_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.guidePortSpell] <;> ((
                                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.paritySpell,
        Tile.Construction.Prefix.Spelling.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> ((
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ => dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; ((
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

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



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

-- source: Tile.Construction.Orientation.Retention
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Retention

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E

/-- Any source tile with closed labels excludes every framed DELAY boundary
query after a frozen frame. The statement is facewise and stock-independent. -/
theorem query_ne_frozen_closed (tile : PhysicalTile 3 String)
    (closed : ∀ (e : Direction 3) (label : String),
      tile e = some label → Tile.Construction.Labels.SourceLabelGrammar.Closed label)
    (turn : Fin 4) (query : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query)
        (frame : Fin 4)
    (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile turn tile e ≠
      some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery query frame) := by
  intro h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨label,hlabel,heq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨stem,mode,hmode⟩ := Tile.Construction.Passes.Delay.DepositProbeTailBoundary.query_mode
      query
  exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed stem mode label
    (closed _ label hlabel) frame turn
    (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,hmode,
      Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] using heq.symm)

/-- The deleted set's mandatory excursion face rules out a closed-label source.
This is E exclusion, rather than an assumption about family disjointness. -/
theorem frozen_closed_not_E (tile : PhysicalTile 3 String)
    (closed : ∀ (e : Direction 3) (label : String),
      tile e = some label → Tile.Construction.Labels.SourceLabelGrammar.Closed label)
    (turn : Fin 4) :
    Tile.Construction.Frames.Frozen.tile turn tile ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro hdeleted
  obtain ⟨e,mode,parity,phase,bit,first,final,index,frame,hface⟩ :=
    Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ hdeleted
  exact query_ne_frozen_closed tile closed turn
    (.excursion mode parity phase bit first final index) frame e hface

end Tile.Construction.Orientation.Retention



end

-- source: Tile.Construction.Orientation.Heads
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Heads

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

theorem base_output (parity : Bool) :
    base parity xp = some (outputLabel parity) := by
  change ((Tile.Construction.Prefix.Decrement.reader parity false) xp).map labelSpell = _
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw] <;> rfl

theorem base_support (parity : Bool) (e : Direction 3)
    (h : base parity e ≠ none) : e = zm ∨ e = xp := by
  by_cases hi : e = zm
  · exact Or.inl hi
  by_cases ho : e = xp
  · exact Or.inr ho
  exfalso
  apply h
  change ((Tile.Construction.Prefix.Decrement.reader parity false) e).map labelSpell = none
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw]
  simp only [rawTile, if_neg hi, if_neg ho, Option.map_none]

theorem rotation_zm (turn : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        zm = zm := by
  generalize Tile.Construction.Native.QT.rhoPow turn.val = q
  cases q <;> rfl

theorem output_face (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn (output turn) =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  change (base parity ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        xp))).map
      (Tile.Construction.Frames.Frozen.label turn) = _
  rw [Equiv.symm_apply_apply, base_output] <;> rfl

/-- The support statement keeps the actual rotated output, not a chosen alias. -/
theorem support (parity : Bool) (turn : Fin 4) (e : Direction 3)
    (h : ordinaryHead parity turn e ≠ none) : e = zm ∨ e = output turn := by
  have hbase : base parity
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          turn.val)).symm e) ≠ none :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none
        (Tile.Construction.Frames.Frozen.label turn) _).mp h
  rcases base_support parity _ hbase with hi | ho
  · exact Or.inl (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) hi
      simpa only [Equiv.apply_symm_apply, rotation_zm] using he)
  · exact Or.inr (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) ho
      simpa only [Equiv.apply_symm_apply, output] using he)

/-- The two structural roles are individually the installed two Q6D keys. -/
theorem base_eq_installed (parity : Bool) :
    base parity = if parity then Tile.Construction.Family.FamiliesSmall.q6dKeys[1]
      else Tile.Construction.Family.FamiliesSmall.q6dKeys[0] := by
  cases parity
  · exact Tile.Construction.Prefix.Decrement.even_key.symm
  · exact Tile.Construction.Prefix.Decrement.odd_key.symm

theorem base_member (parity : Bool) : base parity ∈
    Tile.Construction.Family.FamiliesSmall.q6dFamily.stock := by
  rw [Tile.Construction.Family.FamiliesSmall.q6dFamily,
      Tile.Construction.Family.Family.stock_ofList]
  apply List.mem_toFinset.mpr
  rw [base_eq_installed]
  cases parity <;> simp [Tile.Construction.Family.FamiliesSmall.q6dKeys]

/-- Normalize only the designated Q6D catalog row, including frame zero. -/
theorem catalog_stock (turn : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)).stock =
      (Tile.Construction.Frames.Frozen.family turn
          Tile.Construction.Family.FamiliesSmall.q6dFamily).stock := by
  by_cases hz : turn.val = 0
  · have ht : turn = 0 := Fin.ext hz
    subst turn
    change Tile.Construction.Family.FamiliesSmall.q6dFamily.stock =
      (Tile.Construction.Frames.Frozen.family 0
          Tile.Construction.Family.FamiliesSmall.q6dFamily).stock
    exact (Tile.Construction.Frames.Frozen.stock_family_zero
        Tile.Construction.Family.FamiliesSmall.q6dFamily).symm
  · change (if turn.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily else
      Tile.Construction.Frames.FrozenFamilies.frame .q6d turn).stock = _
    rw [if_neg hz] <;> rfl

theorem member_U0 (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.q6d turn, ?_⟩
  rw [catalog_stock]
  exact Tile.Construction.Frames.Frozen.mem_stock_image (base_member parity)

theorem not_delete6 (parity : Bool) (turn : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (ordinaryHead parity turn) := by
  intro hdelete
  obtain ⟨j, p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdelete
  have hcover : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (ordinaryHead parity turn) :=
    ⟨zm, output turn, support parity turn⟩
  rw [he] at hcover
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three j p) hcover

theorem member_U5 (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff _).mpr
    (Or.inl ⟨member_U0 parity turn, not_delete6 parity turn⟩)

end Tile.Construction.Orientation.Heads



end

-- source: Tile.Construction.Head.NewExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Head.NewExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem head_ne_query (parity : Bool) (turn : Fin 4)
    (μ : Mode) (p : Parity) (g : String) (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn (outputLabel parity) ≠
      Tile.Construction.Family.F0DelayTagged.render (g,j) :=
  ((q6_label_head (.north (.ln parity .head 0))).frame turn).ne_query
    (foreign_query_rendered μ p g hg j)

theorem head_ne_final (parity : Bool) (turn : Fin 4) (a : Params) (j : Fin 4)
    (d : Direction 3) (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l)) :
    Tile.Construction.Frames.Frozen.label turn (outputLabel parity) ≠
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [hk] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply head_ne_query parity turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false, by rfl, rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply head_ne_query parity turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- All actual N roles and all faces are excluded; neither output parity
is assumed absent merely from an informal family name. -/
theorem new_no_head (parity : Bool) (turn : Fin 4) (a : Params) (j : Fin 4)
    (i : Fin (newPoints a).length) (e : Direction 3) :
    newTile a j i e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_, _, hspell⟩ | ⟨n, hfresh⟩ | ⟨d, l, hf, _, hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact head_ne_query parity turn a.1 a.2.1 _
      (Or.inl ⟨key a, Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a, rfl⟩) j hspell
  · have hold : ordinaryHead parity turn ∈
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ (member_U5 parity turn)
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      (ordinaryHead parity turn) hold (output turn)
      (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) (output_face parity turn)
      hfresh.symm
  · exact head_ne_final parity turn a j d l hf hspell

theorem N_no_head (parity : Bool) (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  exact new_no_head parity turn a j i e

end Tile.Construction.Head.NewExclusion



end

-- source: Tile.Construction.Head.EvenHeadInstalled
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenHeadInstalled

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

theorem receiverBase_input : receiverBase xm = some (outputLabel false) :=
  Tile.Construction.Head.EvenHeadStation.receiver_input

theorem receiverBase_output :
    receiverBase xp = some (labelSpell (.north (.ln false .head 1))) := rfl

theorem receiverBase_support (e : Direction 3) (h : receiverBase e ≠ none) :
    e = xm ∨ e = xp := by
  by_cases hi : e = xm
  · exact Or.inl hi
  by_cases ho : e = xp
  · exact Or.inr ho
  exfalso
  apply h
  simp [receiverBase, Tile.Construction.Head.EvenHeadStation.receiver,
    Tile.Construction.Prefix.EvenStation.spellTile, Tile.Construction.Prefix.EvenStation.reader,
    Tile.Construction.Prefix.EvenStation.evenSpell, readerTile, rawTile,
    Tile.Construction.Prefix.Transition.hasTail, hi, ho]

theorem receiverBase_closed (e : Direction 3) (label : String)
    (h : receiverBase e = some label) : Tile.Construction.Labels.SourceLabelGrammar.Closed
        label := by
  have hn : receiverBase e ≠ none := by
    rw [h]
    exact Option.some_ne_none label
  rcases receiverBase_support e hn with hi | ho
  · subst e
    have hl : label = outputLabel false :=
      Option.some.inj (h.symm.trans receiverBase_input)
    rw [hl] <;> rfl
  · subst e
    have hl : label = labelSpell (.north (.ln false .head 1)) :=
      Option.some.inj (h.symm.trans receiverBase_output)
    rw [hl] <;> rfl

theorem headLabel_closed : Tile.Construction.Prefix.EvenSourceLabels.Closed (outputLabel false) :=
    (rfl)

theorem receiver_support (turn : Fin 4) (e : Direction 3)
    (h : receiver turn e ≠ none) : e = receiverPred turn ∨ e = output turn := by
  have hb : receiverBase ((Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn).symm e) ≠
      none :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none
        (Tile.Construction.Frames.Frozen.label turn) _).mp h
  rcases receiverBase_support _ hb with hi | ho
  · left
    have he := congrArg (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn) hi
    simpa only [Equiv.apply_symm_apply, receiverPred] using he
  · right
    have he := congrArg (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn) ho
    simpa only [Equiv.apply_symm_apply, output] using he

theorem receiverPred_eq_opposite (turn : Fin 4) :
    receiverPred turn = (output turn).opposite :=
  Tile.Construction.FrameZero.ProbeTailOwnFibre.turn_opp turn xp

theorem receiver_not_delete6 (turn : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 (receiver turn) := by
  intro hd
  obtain ⟨j,p,_,he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have hc : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover (receiver turn) :=
    ⟨receiverPred turn, output turn, receiver_support turn⟩
  rw [he] at hc
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three j p) hc

theorem receiver_seam_identity (turn : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll (receiver turn) = receiver turn :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _
      (receiver_not_delete6 turn)

/-- The generic frame theorem is instantiated with True, never with an
unproved P5 label-class membership assertion. -/
theorem q6e_installed_fibre (turn frame : Fin 4) :
    (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6e frame)).fibre
      (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) =
        if frame = turn then {receiver turn} else ∅ := by
  have hbase : Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre xm
      (some (outputLabel false)) = {receiverBase} :=
    Tile.Construction.Head.EvenHeadPrefixEven.sourceBase_fibre
  have h := Tile.Construction.FrameZero.ProbeTailOwnFibre.recv_frame
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e frame))
    frame (Tile.Construction.Probe.TailOwnPlatform.q6e_stock frame)
    (fun _ => True) (fun _ _ _ => True.intro)
    (Tile.Construction.FrameZero.ProbeTailOwnFibre.classShaped_q6e (fun _ => True))
        (fun _ => True.intro)
    turn (outputLabel false) headLabel_closed True.intro xm
  rw [hbase, Finset.image_singleton] at h
  change (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6e frame)).fibre
    (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) =
      (if frame = turn then {Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
                              (receiver turn)} else ∅) at h
  simpa only [receiver_seam_identity] using h

theorem q6e_same_frame_fibre (turn : Fin 4) :
    (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6e turn)).fibre
      (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) =
        {receiver turn} := by
  rw [q6e_installed_fibre, if_pos rfl]

theorem receiver_member_q6e_U5 (turn : Fin 4) :
    receiver turn ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.q6e turn)).stock := by
  have hm : receiver turn ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
      (.q6e turn)).fibre
      (receiverPred turn) (some (Tile.Construction.Frames.Frozen.label turn
          (outputLabel false))) := by
    rw [q6e_same_frame_fibre]
    exact Finset.mem_singleton_self _
  exact (Tile.Construction.Family.Family.mem_fibre.mp hm).1

theorem receiver_member_U5 (turn : Fin 4) :
    receiver turn ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.q6e turn, receiver_member_q6e_U5 turn⟩

theorem receiver_not_E (turn : Fin 4) : receiver turn ∉
    Tile.Construction.Passes.Delay.DepositRepairStock.E :=
  Tile.Construction.Orientation.Retention.frozen_closed_not_E receiverBase receiverBase_closed turn

theorem receiver_member_star (turn : Fin 4) :
    receiver turn ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (receiver_member_U5 turn)
      (receiver_not_E turn)

end Tile.Construction.Head.EvenHeadInstalled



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

theorem next_ordinal (k : Edge) : ordinal k + 1 < 8 := by cases k <;> decide

/-- The source edge's current cell is the same full emitted reader move. -/
theorem reader_current (s : State) (b : Bool) (k : Edge) :
    cell s b (ordinal k) =
      (readerPos b (sourceRole k), Tile.Construction.Prefix.EvenStation.spellTile
        (Tile.Construction.Prefix.EvenStation.reader s b (sourceRole k))) := by
  have entry := reader_cell s b ⟨ordinal k, source_ordinal k⟩
  cases k <;> exact entry

/-- The next cell is the original chronological reader successor. -/
theorem reader_next (s : State) (b : Bool) (k : Edge) :
    cell s b (ordinal k + 1) =
      (readerPos b (targetRole k), Tile.Construction.Prefix.EvenStation.spellTile
        (Tile.Construction.Prefix.EvenStation.reader s b (targetRole k))) := by
  have entry := reader_cell s b ⟨ordinal k + 1, next_ordinal k⟩
  cases k <;> exact entry

/-- The reader's source positions step along the reader's own output faces. -/
theorem readerPos_step (b : Bool) (k : Edge) :
    nbr (readerPos b (sourceRole k)) (out b k) = readerPos b (targetRole k) := by
  cases k <;> cases b <;> decide

/-- Source constructor geometry, independent of semantic-state enumeration. -/
theorem reader_step (s : State) (b : Bool) (k : Edge) :
    nbr (cell s b (ordinal k)).1 (out b k) = (cell s b (ordinal k + 1)).1 := by
  rw [reader_current, reader_next]
  exact readerPos_step b k

/-- The interface's geometrically chosen output is the original source output. -/
theorem reader_outDir (s : State) (b : Bool) (k : Edge) :
    outDir s b (ordinal k) = out b k := outDir_eq (reader_step s b k)

/-- The chronological input is induced by the actual preceding reader edge. -/
theorem reader_inDir (s : State) (b : Bool) (k : Edge) :
    inDir s b (ordinal k) = readerInput b k := by
  cases k with
  | lu => rfl
  | ln =>
    change (outDir s b (ordinal .lu)).opposite = xm
    rw [reader_outDir]
    rfl
  | pb =>
    change (outDir s b (ordinal .ln)).opposite = xm
    rw [reader_outDir]
    rfl
  | bl =>
    change (outDir s b (ordinal .pb)).opposite = zp
    rw [reader_outDir]
    rfl
  | en =>
    change (outDir s b (ordinal .bl)).opposite = xm
    rw [reader_outDir]
    rfl
  | branch =>
    change (outDir s b (ordinal .en)).opposite = (if b then ym else yp)
    rw [reader_outDir]
    cases b <;> rfl
  | back =>
    change (outDir s b (ordinal .branch)).opposite = xp
    rw [reader_outDir]
    rfl

end Tile.Construction.Prefix.EvenReaderGeometry



end

-- source: Tile.Construction.Head.ContactEven
section

set_option autoImplicit false

namespace Tile.Construction.Head.ContactEven

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Head.EvenHeadInstalled

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- All-U* classification, including every newly inserted deposit tile. -/
theorem star_receiver_unique (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : tile (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) :
    tile = receiver turn := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff tile).mp ht with
      ⟨hold, _⟩ | hnew
  · exact U5_receiver_unique turn tile hold hf
  · exact False.elim (Tile.Construction.Head.NewExclusion.N_no_head false turn tile hnew
      (output turn).opposite hf)

/-- Every actual physical receiver of an even HEAD is retained. -/
theorem positive_contact (turn : Fin 4) (tile : PhysicalTile 3 String)
    (e : Direction 3)
        (ht : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (ordinaryHead false turn) tile e) :
    e = zm ∨ (tile = receiver turn ∧ receiverPred turn = e.opposite) := by
  obtain ⟨label, hsource, hother⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _
      hpos
  have hn : ordinaryHead false turn e ≠ none := by
    rw [hsource]
    exact Option.some_ne_none label
  rcases support false turn e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hl : label = Tile.Construction.Frames.Frozen.label turn (outputLabel false) :=
      Option.some.inj (hsource.symm.trans (output_face false turn))
    refine Or.inr ⟨star_receiver_unique turn tile ht ?_, receiverPred_eq_opposite turn⟩
    simpa only [hl] using hother

end Tile.Construction.Head.ContactEven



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

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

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

/-- Route occurrence one is the original LN, with the entire physical tile. -/
theorem head_reader_one (b : Bool) :
    cell .head b 1 =
      (readerPos b .ln,
        Tile.Construction.Prefix.EvenStation.spellTile
          (Tile.Construction.Prefix.EvenStation.reader .head b .ln)) :=
  reader_next .head b .lu

/-- Correct index: HEAD's LN0 receiver is occurrence 1, independently of the bit. -/
theorem head_ln_receiver_eq_reader_one (turn : Fin 4) (b : Bool) :
    Tile.Construction.Head.EvenHeadInstalled.receiver turn =
      Tile.Construction.Frames.Frozen.tile turn (cell .head b 1).2 := by
  rw [head_reader_one]
  exact congrArg (Tile.Construction.Frames.Frozen.tile turn)
    (Tile.Construction.Head.EvenHeadStation.receiver_bit_independent b).symm

/-- The receiver predecessor is exactly occurrence 1's chronological input. -/
theorem head_ln_receiverPred_eq_input_one (turn : Fin 4) (b : Bool) :
    Tile.Construction.Head.EvenHeadInstalled.receiverPred turn =
      turnJ turn (inDir .head b 1) := by
  have hi : inDir .head b 1 = xm := reader_inDir .head b .ln
  rw [hi]
  rfl

/-- Consequently the corrected receiver is a member of the actual repaired U*. -/
theorem head_reader_one_member_star (turn : Fin 4) (b : Bool) :
    Tile.Construction.Frames.Frozen.tile turn (cell .head b 1).2 ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  rw [← head_ln_receiver_eq_reader_one turn b]
  exact Tile.Construction.Head.EvenHeadInstalled.receiver_member_star turn

/-- The HEAD LN0 child lies in the bounded original READER source occurrences.
This is the row-25 hand-off fact, without creating or modifying a cone carrier. -/
theorem head_ln0_reader_source (turn : Fin 4) (b : Bool) :
    ∃ i : Nat, i < (seg .head b .reader).length ∧
      Tile.Construction.Head.EvenHeadInstalled.receiver turn =
        Tile.Construction.Frames.Frozen.tile turn (cell .head b (segStart .head b .reader + i)).2 ∧
      Tile.Construction.Head.EvenHeadInstalled.receiverPred turn =
        turnJ turn (inDir .head b (segStart .head b .reader + i)) ∧
      Tile.Construction.Frames.Frozen.tile turn (cell .head b (segStart .head b .reader + i)).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  refine ⟨1, ?_, ?_⟩
  · rw [reader_length]
    decide
  · simp only [reader_start_index, Nat.zero_add]
    exact ⟨head_ln_receiver_eq_reader_one turn b,
      head_ln_receiverPred_eq_input_one turn b,
      head_reader_one_member_star turn b⟩

/-- Consume the existing even-HEAD LN0 child alternative directly as an original
reader occurrence with its exact back-pointing designated input. -/
theorem head_ln0_child_is_reader_source (turn : Fin 4) (b : Bool)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (h : u = Tile.Construction.Head.EvenHeadInstalled.receiver turn ∧
      e.opposite = Tile.Construction.Head.EvenHeadInstalled.receiverPred turn) :
    ∃ i : Nat, i < (seg .head b .reader).length ∧
      u = Tile.Construction.Frames.Frozen.tile turn (cell .head b
          (segStart .head b .reader + i)).2 ∧
      e.opposite = turnJ turn (inDir .head b (segStart .head b .reader + i)) := by
  obtain ⟨i, hi, ht, hd, _⟩ := head_ln0_reader_source turn b
  exact ⟨i, hi, h.1.trans ht, h.2.trans hd⟩

end Tile.Construction.Prefix.EvenReaderReceivers



end

-- source: Tile.Construction.Orientation.OrientationCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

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

/-- Contact of an even HEAD: the input `zm`, or the actual even reader LN0 cell of the Q6E
station with its own predecessor. -/
theorem evenHead_contact (turn : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.head (false, turn))) u e) :
    e = input (.head (false, turn)) ∨
      (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (u = Tile.Construction.Head.EvenHeadInstalled.receiver turn ∧
        e.opposite = Tile.Construction.Head.EvenHeadInstalled.receiverPred turn) := by
  rcases Tile.Construction.Head.ContactEven.positive_contact turn u e hu hpos with hz | ⟨ht, hp⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inr ⟨ht, hp.symm⟩)

end Tile.Construction.Orientation.OrientationCertificate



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

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.stationPiece
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.seg
      Tile.Construction.Prefix.EvenRoute.segStart

section Reader

open Tile.Construction.Prefix.ReaderSchedule (Edge ordinal out targetRole)

open Tile.Construction.Prefix.EvenReaderGeometry Tile.Construction.Prefix.EvenReaderRoute

open Tile.Construction.Prefix.EvenReaderReceivers

end Reader

section Return

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (returnFirst)

end Return

/-- The existing even-HEAD LN0 child is an original reader source at index 1. -/
theorem ln0_src (turn : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (h : u = Tile.Construction.Head.EvenHeadInstalled.receiver turn ∧
      e.opposite = Tile.Construction.Head.EvenHeadInstalled.receiverPred turn) :
    ∃ s : Src, tileRaw s = u ∧ e.opposite = input s := by
  obtain ⟨i, hi, ht, hd⟩ :=
    Tile.Construction.Prefix.EvenReaderReceivers.head_ln0_child_is_reader_source turn false u e h
  exact ⟨ofSegment turn .head false .reader i hi, ht.symm, hd⟩

end Tile.Construction.Orientation.Prefixe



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

/-- The even HEAD reader LN0 child is an original source of the Q6E block. -/
theorem headLN0Open : HeadLN0Open := by
  intro turn
  obtain ⟨s, ht, hi⟩ := Tile.Construction.Orientation.Prefixe.ln0_src turn
    (Tile.Construction.Head.EvenHeadInstalled.receiver turn)
    (Tile.Construction.Head.EvenHeadInstalled.receiverPred turn).opposite
    ⟨rfl, Direction.opposite_opposite _⟩
  refine ⟨.q6e s, ht, ?_⟩
  change Tile.Construction.Head.EvenHeadInstalled.receiverPred turn =
    Tile.Construction.Orientation.Prefixe.input s
  exact (Direction.opposite_opposite
    (Tile.Construction.Head.EvenHeadInstalled.receiverPred turn)).symm.trans hi

theorem evenHead_case_proof (turn : Fin 4) :
    SumCase (.base (.head (false, turn))) := by
  intro u e hu hpos
  rcases Tile.Construction.Orientation.OrientationCertificate.evenHead_contact turn u e hu hpos with
    h | ⟨s', ht, hi⟩ | ⟨ht, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩
  · obtain ⟨s, hs, hi⟩ := headLN0Open turn
    exact Or.inr ⟨s, hs.trans ht.symm, hp.trans hi⟩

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
    ∀ (turn : Fin 4),
    SumCase (.base (.head (false, turn))) :=
  @Tile.Construction.Orientation.Closure.evenHead_case_proof
end
