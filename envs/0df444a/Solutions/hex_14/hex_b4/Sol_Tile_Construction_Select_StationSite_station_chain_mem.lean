-- Prove2me | solution 1 for Tile.Construction.Select.StationSite.station_chain_mem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T03:03:19.855365+00:00
-- url     : https://prove2.me/submissions/e0644516-41d1-4e43-81c4-ee71a554c917

import Definitions.hex_93.hex_77.Def_Tile_Construction_Select_Station
import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp
import Theorems.hex_64.hex_96.Thm_Tile_Construction_Take_PrimeRecognition_prefixEffectFact_even
import Theorems.hex_fd.hex_d1.Thm_Tile_Construction_Select_TakeUnique_take_role_eq
import Definitions.hex_ad.hex_42.Def_Tile_Construction_Select_StationSite
import Theorems.hex_88.hex_4a.Thm_Tile_Construction_Select_StationSamePath_later_row_eq
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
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
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import Init.Core
import Mathlib.Data.String.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Id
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
import Init.PropLemmas
import Init.SizeOf
import Init.WF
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
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Batteries.Data.Fin.Lemmas
import Init.Data.List.BasicAux
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Rat.Basic
import Init.Util
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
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
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.System.IO
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Star.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.WithBot
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic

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

theorem notMem_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs) {e : Pt}
    (h : PointOff e bs) : e ∉ L := by
  intro he
  obtain ⟨bx, hbx, hin⟩ := hc e he
  exact h bx hbx hin

theorem nodup_append_single {L : List Pt} {e : Pt} (hL : L.Nodup) (he : e ∉ L) :
    (L ++ [e]).Nodup := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.nodup_cons] at hL ⊢
    simp only [List.mem_cons, not_or] at he
    refine ⟨?_, ih hL.2 he.2⟩
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hL.1, fun h => he.1 h.symm⟩

/-- **A polyline has no repeated cell** if its segment boxes are pairwise apart and its first
corner lies in none of them. -/
theorem nodup_polyline {a : Pt} {rest : List Pt} (h : (segPairs a rest).Pairwise SegmentApart)
    (ha : PointOff a ((segPairs a rest).map (fun ab => (firstStep ab.1 ab.2, ab.2)))) :
    (polyline (a :: rest)).Nodup := by
  simp only [polyline]
  refine List.nodup_cons.mpr ⟨notMem_of_covers (covers_polyFrom a rest) ha, ?_⟩
  rw [polyFrom_eq_flatMap]
  exact pairSegments_nodup _ h

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Family.DecimalOrderWeight
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalOrderWeight

theorem wcount_append (f : Nat → Nat) :
    ∀ l l' : List Nat, wcount f (l ++ l') = wcount f l + wcount f l'
  | [], _ => by simp only [List.nil_append, wcount, Nat.zero_add]
  | _ :: l, l' => by
      simp only [List.cons_append, wcount, wcount_append f l l', Nat.add_assoc]

/-- The weighted count of a concatenation over `0, …, m - 1`. -/
theorem wcount_flatMap_range (f : Nat → Nat) (g : Nat → List Nat) :
    ∀ m, wcount f ((List.range m).flatMap g) = rsum (fun d => wcount f (g d)) m
  | 0 => by simp only [List.range_zero, List.flatMap_nil, wcount, rsum]
  | m + 1 => by
      rw [List.range_succ, List.flatMap_append, wcount_append, wcount_flatMap_range f g m]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rsum]

/-- Telescoping, in additive form. -/
theorem rsum_telescope (S A : Nat → Nat) (h : ∀ d, S d + A d = A (d + 1)) :
    ∀ m, rsum S m + A 0 = A m
  | 0 => by simp only [rsum, Nat.zero_add]
  | m + 1 => by
      have ih := rsum_telescope S A h m
      have hm := h m
      simp only [rsum]
      omega

theorem rsum_succ' (g : Nat → Nat) :
    ∀ m, rsum g (m + 1) = g 0 + rsum (fun k => g (k + 1)) m
  | 0 => by simp only [rsum, Nat.zero_add, Nat.add_zero]
  | m + 1 => by
      have ih := rsum_succ' g m
      simp only [rsum] at ih ⊢
      omega

theorem rsum_four (g : Nat → Nat) : rsum g 4 = 0 + g 0 + g 1 + g 2 + g 3 := rfl

theorem rsum_one (g : Nat → Nat) : rsum g 1 = 0 + g 0 := rfl

theorem prefixW_succ (f : Nat → Nat) {N n : Nat} (h : n ≤ N) :
    prefixW f N (n + 1) = prefixW f N n + f n := by
  simp only [prefixW, Nat.min_eq_left (show n + 1 ≤ N + 1 by omega),
    Nat.min_eq_left (show n ≤ N + 1 by omega), rsum]

theorem prefixW_top (f : Nat → Nat) {N x : Nat} (h : N < x) :
    prefixW f N x = rsum f (N + 1) := by
  simp only [prefixW, Nat.min_eq_right (show N + 1 ≤ x by omega)]

theorem mul_ten_pow (a k : Nat) : a * 10 ^ (k + 1) = 10 * a * 10 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, ← Nat.mul_assoc, Nat.mul_comm a 10]

theorem ten_mul_succ (n : Nat) : 10 * (n + 1) = 10 * n + 10 := by omega

theorem one_le_ten_pow : ∀ k : Nat, 1 ≤ 10 ^ k
  | 0 => Nat.le_of_eq (Nat.pow_zero 10).symm
  | k + 1 => by
      have ih := one_le_ten_pow k
      rw [Nat.pow_succ]
      omega

theorem lt_mul_ten_pow {N n : Nat} (h : N < n) (k : Nat) : N < n * 10 ^ k := by
  have hm := Nat.mul_le_mul_left n (one_le_ten_pow k)
  rw [Nat.mul_one] at hm
  exact Nat.lt_of_lt_of_le h hm

section Order

variable (F : Nat → Nat → Nat → List Nat)

/-- **The weighted count of the order started at `n`**: the weights of the intervals
`[n 10^k, (n + 1) 10^k)`, `k < fuel`, cut at `N`. -/
theorem wcount_from (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) :
    ∀ fuel n, wcount f (F N fuel n) + rsum (fun k => prefixW f N (n * 10 ^ k)) fuel =
      rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) fuel
  | 0, _ => by simp only [hF0, wcount, rsum, Nat.zero_add]
  | fuel + 1, n => by
      by_cases h : n ≤ N
      · rw [hFs, if_pos h]
        simp only [wcount]
        rw [wcount_flatMap_range]
        have htel : rsum (fun d => wcount f (F N fuel (10 * n + d))) 10 +
            rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel =
              rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel :=
          rsum_telescope (fun d => wcount f (F N fuel (10 * n + d)))
            (fun d => rsum (fun k => prefixW f N ((10 * n + d) * 10 ^ k)) fuel)
            (fun d => by
              have hd := wcount_from hF0 hFs f N fuel (10 * n + d)
              rw [show 10 * n + d + 1 = 10 * n + (d + 1) by omega] at hd
              exact hd) 10
        have h0 : rsum (fun k => prefixW f N (n * 10 ^ k)) (fuel + 1) =
            prefixW f N n + rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one, Nat.add_zero]
          simp only [mul_ten_pow]
        have h1 : rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) (fuel + 1) =
            prefixW f N (n + 1) + rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one]
          simp only [mul_ten_pow, ten_mul_succ]
        rw [h0, h1, prefixW_succ f h]
        omega
      · rw [hFs, if_neg h]
        simp only [wcount, Nat.zero_add]
        congr 1
        funext k
        rw [prefixW_top f (lt_mul_ten_pow (Nat.lt_of_not_le h) k),
          prefixW_top f (lt_mul_ten_pow (show N < n + 1 by omega) k)]

/-- **The weighted count of the whole order**: every number `1, …, N` once, for `N < 10000`. -/
theorem wcount_order (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) (hN : N < 10000) :
    wcount f ((List.range 9).flatMap (fun d => F N 4 (d + 1))) + f 0 = rsum f (N + 1) := by
  rw [wcount_flatMap_range]
  have htel : rsum (fun d => wcount f (F N 4 (d + 1))) 9 +
      rsum (fun k => prefixW f N ((0 + 1) * 10 ^ k)) 4 =
        rsum (fun k => prefixW f N ((9 + 1) * 10 ^ k)) 4 :=
    rsum_telescope (fun d => wcount f (F N 4 (d + 1)))
      (fun d => rsum (fun k => prefixW f N ((d + 1) * 10 ^ k)) 4)
      (fun d => wcount_from F hF0 hFs f N 4 (d + 1)) 9
  rw [rsum_four, rsum_four] at htel
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at htel
  have hp1 : prefixW f N 1 = 0 + f 0 := by
    rw [prefixW, Nat.min_eq_left (show 1 ≤ N + 1 by omega), rsum_one]
  have hpT : prefixW f N 10000 = rsum f (N + 1) := prefixW_top f hN
  omega

end Order

theorem gapW_eq_one {us : List Nat} {m : Nat} (h : us.contains m = false) : gapW us m = 1 := by
  unfold gapW
  rw [h]
  exact if_pos rfl

theorem gapW_eq_zero {us : List Nat} {m : Nat} (h : us.contains m = true) : gapW us m = 0 := by
  unfold gapW
  rw [h]
  exact if_neg Bool.false_ne_true

theorem length_filter_gap (us : List Nat) :
    ∀ l : List Nat, (l.filter (fun n => !us.contains n)).length = wcount (gapW us) l
  | [] => by simp only [List.filter_nil, List.length_nil, wcount]
  | m :: l => by
      have ih := length_filter_gap us l
      cases hc : us.contains m
      · have hp : (!us.contains m) = true := by simp only [hc, Bool.not_false]
        rw [List.filter_cons, if_pos hp, List.length_cons, ih, wcount, gapW_eq_one hc]
        omega
      · have hp : ¬ (!us.contains m) = true := by
          simp only [hc, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
        rw [List.filter_cons, if_neg hp, ih, wcount, gapW_eq_zero hc, Nat.zero_add]

theorem gapW_off {u₁ u₂ u₃ u₄ m : Nat} (h₁ : m ≠ u₁) (h₂ : m ≠ u₂) (h₃ : m ≠ u₃)
    (h₄ : m ≠ u₄) : gapW [u₁, u₂, u₃, u₄] m = 1 := by
  apply gapW_eq_one
  rw [Bool.eq_false_iff]
  intro hc
  have hm := List.contains_iff_mem.mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

theorem gapW_on {u₁ u₂ u₃ u₄ m : Nat} (h : m = u₁ ∨ m = u₂ ∨ m = u₃ ∨ m = u₄) :
    gapW [u₁, u₂, u₃, u₄] m = 0 := by
  apply gapW_eq_zero
  apply List.contains_iff_mem.mpr
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact h

theorem rsum_ones (g : Nat → Nat) (a : Nat) :
    ∀ b, (∀ k, k < b → g (a + k) = 1) → rsum g (a + b) = rsum g a + b
  | 0, _ => by simp only [Nat.add_zero]
  | b + 1, h => by
      have ih := rsum_ones g a b (fun k hk => h k (by omega))
      have hb := h b (by omega)
      rw [show a + (b + 1) = a + b + 1 from (Nat.add_assoc a b 1).symm]
      simp only [rsum]
      omega

theorem rsum_zero_step (g : Nat → Nat) (a : Nat) (h : g a = 0) : rsum g (a + 1) = rsum g a := by
  simp only [rsum, h, Nat.add_zero]

/-- The numbers below `M` off four numbers `0 < u₁ < u₂ < u₃ < u₄ < M`. -/
theorem rsum_gaps (u₁ u₂ u₃ u₄ M : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃)
    (h₃₄ : u₃ < u₄) (h₄ : u₄ < M) : rsum (gapW [u₁, u₂, u₃, u₄]) M = M - 4 := by
  have r0 : rsum (gapW [u₁, u₂, u₃, u₄]) 0 = 0 := by simp only [rsum]
  have s0 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) 0 u₁
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z1 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₁ (gapW_on (Or.inl rfl))
  have s1 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₁ + 1) (u₂ - u₁ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z2 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₂ (gapW_on (Or.inr (Or.inl rfl)))
  have s2 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₂ + 1) (u₃ - u₂ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z3 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₃ (gapW_on (Or.inr (Or.inr (Or.inl rfl))))
  have s3 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₃ + 1) (u₄ - u₃ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z4 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₄ (gapW_on (Or.inr (Or.inr (Or.inr rfl))))
  have s4 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₄ + 1) (M - u₄ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  rw [Nat.zero_add] at s0
  rw [show u₁ + 1 + (u₂ - u₁ - 1) = u₂ by omega] at s1
  rw [show u₂ + 1 + (u₃ - u₂ - 1) = u₃ by omega] at s2
  rw [show u₃ + 1 + (u₄ - u₃ - 1) = u₄ by omega] at s3
  rw [show u₄ + 1 + (M - u₄ - 1) = M by omega] at s4
  omega

/-- **The order with four numbers removed** has `N - 4` entries. -/
theorem filter_length (F : Nat → Nat → Nat → List Nat) (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (N : Nat) (hN : N < 10000) (u₁ u₂ u₃ u₄ : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂)
    (h₂₃ : u₂ < u₃) (h₃₄ : u₃ < u₄) (h₄ : u₄ ≤ N) :
    (((List.range 9).flatMap (fun d => F N 4 (d + 1))).filter
      (fun n => !([u₁, u₂, u₃, u₄].contains n))).length = N - 4 := by
  rw [length_filter_gap]
  have h1 := wcount_order F hF0 hFs (gapW [u₁, u₂, u₃, u₄]) N hN
  have h2 := rsum_gaps u₁ u₂ u₃ u₄ (N + 1) h₀ h₁₂ h₂₃ h₃₄ (by omega)
  have h3 : gapW [u₁, u₂, u₃, u₄] 0 = 1 := gapW_off (by omega) (by omega) (by omega) (by omega)
  omega

end Tile.Construction.Family.DecimalOrderWeight



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

end Data

namespace Data

variable (D : Data)

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Family.SelectSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectSpelling

open Tile.Checker (LocatedTree)

open Tile.Checker.CBPDescriptor (Template Private)

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- The size of the positive order, from its rule (`Tile.Construction.Family.DecimalOrderWeight.filter_length`): the decimal
order lists `1, …, 2903` once each, and the four unused numbers are removed. -/
theorem stationPositiveQOrder_size : stationPositiveQOrder.size = 2899 := by
  have h := Tile.Construction.Family.DecimalOrderWeight.filter_length decimalOrderFrom
    (fun _ _ => by simp only [decimalOrderFrom]) (fun _ _ _ => by simp only [decimalOrderFrom])
    2903 (by omega) 1314 2549 2701 2841 (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [stationPositiveQOrder, usedQOrder, decimalOrder, unusedQ, List.size_toArray,
    List.length_map]
  exact h

theorem stationStateNames_size : stationStateNames.size = 2904 := by
  simp [stationStateNames, stationPositiveQOrder_size]

end Tile.Construction.Family.SelectSpelling



end

-- source: Tile.Construction.Select.Word
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

namespace Data

variable (D : Data)

end Data

namespace Data

variable {D : Data}

end Data

end Tile.Construction.Select.Select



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

-- source: Tile.Construction.Select.Station
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFStation

open Tile.Geometry

open Tile.Geometry.Segments (Pt polyline polyFrom segPairs pieceBoxes InBox Covers covers_polyline nodup_polyline)

open Tile.Checker.TreeStock (tripleKey)

/-- **The installed shapes are the rule**: the cells are the corner polyline, the modes are
`modeRule`. The one comparison with the installed literal shapes. -/
theorem station_rule (odd b bp : Bool) :
    (((stock odd).slots b bp).map Prod.fst).map tripleKey = polyline (stationCorners odd b bp) ∧
      ((stock odd).slots b bp).map (fun s => s.2.2) = modeRule odd b bp := by
  cases odd <;> cases b <;> cases bp <;> exact ⟨rfl, by decide +kernel⟩

/-- **No shape repeats a cell**: the half-open segment boxes are pairwise apart and the first
corner lies in none of them. -/
theorem station_nodup (odd b bp : Bool) : (polyline (stationCorners odd b bp)).Nodup := by
  cases odd <;> cases b <;> cases bp <;>
    exact nodup_polyline (by decide +kernel) (by decide +kernel)

theorem geomBox_sound {bx : Pt × Pt} {q : Pt} (hq : InBox bx.1 bx.2 q)
    (h : geomBox bx = true) : geomPt q = true := by
  obtain ⟨⟨ax, ay, az⟩, ⟨bvx, bvy, bvz⟩⟩ := bx
  obtain ⟨qx, qy, qz⟩ := q
  simp only [InBox] at hq
  simp only [geomBox, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  simp only [geomPt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Prod.mk.injEq]
  omega

/-- **Every cell of a shape passes the extent test**: so does every segment box. -/
theorem station_geom (odd b bp : Bool) :
    ∀ q ∈ polyline (stationCorners odd b bp), geomPt q = true := by
  have hb : ∀ bx ∈ pieceBoxes (stationCorners odd b bp), geomBox bx = true := by
    apply List.all_eq_true.mp
    cases odd <;> cases b <;> cases bp <;> decide +kernel
  intro q hq
  obtain ⟨bx, hbx, hin⟩ := covers_polyline _ q hq
  exact geomBox_sound hin (hb bx hbx)

/-- Neither exit cell lies on a shape (it fails the extent test). -/
theorem exit_not_mem (odd b bp final : Bool) :
    tripleKey (Data.exitPos final) ∉ polyline (stationCorners odd b bp) := by
  intro h
  have hg := station_geom odd b bp _ h
  cases final <;> revert hg <;> decide

/-- No shape repeats a cell, and the exit cell is not on it (`Data.WF.nodup`). -/
theorem data_nodup (odd : Bool) : ∀ b bp final : Bool,
    ((((stock odd).slots b bp).map Prod.fst) ++ [Data.exitPos final]).Nodup := by
  intro b bp final
  apply List.Nodup.of_map tripleKey
  rw [List.map_append, List.map_cons, List.map_nil, (station_rule odd b bp).1]
  exact Tile.Geometry.Segments.nodup_append_single (station_nodup odd b bp)
    (exit_not_mem odd b bp final)

end Tile.Construction.Select.Select.BFStation



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- No shape repeats a cell and no exit cell lies on a shape: the shapes are corner polylines
(`BFStation.station_rule`, `BFStation.data_nodup`). -/
theorem data_nodup : ∀ b bp final : Bool,
    (((data.slots b bp).map Prod.fst) ++ [exitPos final]).Nodup :=
  BFStation.data_nodup false

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

variable {D}

end Data

theorem flagSyms_sel (L : Bool) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L none none i ms, x ∈ selAlphabetF
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases m <;> simp [selAlphabetF, alphabet]
      · exact flagSyms_sel L (i + 1) ms x hx

/-- Every symbol of the carried word SELECT reads (only `LIVE` marked) is in
the SELECT alphabet. -/
theorem rowF_sel (c : Content) (lv : ℕ × Fin 4) : ∀ x ∈ rowF c (selInMarks lv), x ∈
    selAlphabetF := by
  have hseg : ∀ r, ∀ x ∈ segsOf c (some lv) none none r, x ∈ selAlphabetF := by
    intro r x hx
    simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    all_goals first
      | (subst h; cases decide (some lv = some (r, _)) <;> simp [selAlphabetF, alphabet])
      | exact flagSyms_sel _ 0 _ x h
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈
      selAlphabetF := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · simp [selAlphabetF, auxAlphabet]
        · cases y.1 <;> cases y.2 <;> simp [selAlphabetF, auxAlphabet]
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c (selInMarks lv) r k, x ∈ selAlphabetF := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [selInMarks, selAlphabetF, alphabet]
        · exact hseg r x hx
        · exact ih (r + 1) x hx
  have hD : ∀ y, Sym.D y ∈ selAlphabetF := by intro y; cases y <;> simp [selAlphabetF, alphabet]
  intro x hx
  simp only [rowF, preSyms, selInMarks, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; cases y <;> simp [selAlphabetF, auxAlphabet])
    | (subst h; first
        | exact hD _
        | simp [selAlphabetF, alphabet, auxAlphabet])

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

theorem semTakeB_spec (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ Tile.Construction.Take.Prime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,Tile.Construction.Take.Prime.SemTake]

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : Tile.Construction.Native.CommonSelectSourceDecoder.StateName)
    (hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧
        Tile.Construction.Take.Prime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_nodup polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

theorem toPt_pos (x y z : ℤ) : toPt (pos x y z) = (x, y, z) := by
  simp [toPt, pos]

theorem toPt_inj {p q : Position 3} (h : toPt p = toPt q) : p = q := by
  simp only [toPt, Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Seed.Input
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Input

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Tile3 Edge)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming)

open Tile.Construction.Select.Payload (Encodes rowWord)

open Tile.Construction.Select.Select (Framed)

theorem seed_framed (n : ℕ) :
    Framed (codeContent code hcode (false, false) (seedCB n) (seedProbe n)) := by
  have hw := widths_pos n
  refine ⟨by simp [codeContent, seedCB, seedCounters_length], ?_, ?_⟩
  · intro x hx
    simp only [codeContent, seedCB, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  · intro h
    have h' := congrArg List.length h
    simp [codeContent, seedProbe] at h'
    omega

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

/-- The station polyline begins with the reader points (a computation on the corners only). -/
theorem reader_take (b bp : Bool) :
    (Tile.Geometry.Segments.polyline (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners false
        b bp)).take 10 =
      readerPts b := by
  cases b <;> cases bp <;> decide

/-- Slot `j < 10` of an even shape sits at reader point `j`
(`Tile.Construction.Select.SlotGeometry.even_points`). -/
theorem slot_pt (i : Fin 4) (b bp : Bool) (j : ℕ) (hj : j < 10) :
    (((Tile.Construction.Family.Select.evenData i).slots b bp)[j]?).map
        (fun z => Tile.Construction.Passes.Cbp.Level.toPt z.1) =
      (readerPts b)[j]? := by
  rw [Tile.Construction.Family.Select.evenData_slots i, ← List.getElem?_map,
      Tile.Construction.Select.SlotGeometry.even_points,
    ← reader_take b bp, List.getElem?_take_of_lt hj]

/-- A slot position below index `10`, from the reader points. -/
theorem slot_any (i : Fin 4) (b bp : Bool) (j : ℕ) (hj : j < 10) (x y w : ℤ)
    (h : (readerPts b)[j]? = some (x, y, w)) :
    (((Tile.Construction.Family.Select.evenData i).slots b bp)[j]?).any
        (fun z => decide (z.1 = pos x y w)) =
      true := by
  have h1 := slot_pt i b bp j hj
  rw [h] at h1
  cases hz : ((Tile.Construction.Family.Select.evenData i).slots b bp)[j]? with
  | none => rw [hz] at h1; simp at h1
  | some z =>
      rw [hz] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      have hz1 : z.1 = pos x y w :=
        Tile.Construction.Select.SlotGeometry.toPt_inj (h1.trans
            (Tile.Construction.Select.SlotGeometry.toPt_pos x y w).symm)
      simp [hz1]

/-- The commit slot `8` of a read-zero shape: the installed choice slot
(`Tile.Construction.Native.SelectClassifier.even_commit_getElem`). -/
theorem commit_slot (i : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).any (fun z =>
      decide (z.1 = pos 0 (-1) 0) &&
        decide (z.2.1 = Tile.Construction.Native.SelectClassifier.commitKind i false bp)) =
            true := by
  rw [Tile.Construction.Native.SelectClassifier.even_commit_getElem i bp]
  simp

/-- The commit, its parents, the fork and the read-one choice: the commit slot is the installed
choice slot `8` (`Tile.Construction.Native.SelectClassifier.even_commit_getElem`), the other cells
are reader points of the station corners. -/
theorem commitAll_eq (i : Fin 4) : commitAll i (Tile.Construction.Family.Select.evenData i) =
    true := by
  have h8 := commit_slot i
  unfold commitAll
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_assoc]
  refine ⟨h8 false, slot_any i false false 7 (by omega) 1 (-1) 0 rfl,
    slot_any i false false 9 (by omega) 0 (-1) 1 rfl,
    h8 true, slot_any i false true 7 (by omega) 1 (-1) 0 rfl,
    slot_any i false true 9 (by omega) 0 (-1) 1 rfl, ?_,
    slot_any i true false 5 (by omega) 2 2 0 rfl, slot_any i true true 5 (by omega) 2 2 0 rfl⟩
  intro bb _
  cases hb : bb.1
  · exact slot_any i false bb.2 4 (by omega) 2 1 0 rfl
  · exact slot_any i true bb.2 4 (by omega) 2 1 0 rfl

end Tile.Construction.Select.ShapeFacts



end

-- source: Tile.Construction.Select.ShapeIdx
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

open Tile.Construction.Select.ShapeFacts (shapes boundary after cls recvOK recvAll launchAll commitAll)

/-- The commit layout of the read-zero shapes, the fork and the read-one choice. -/
theorem commit_pos (i : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).map Prod.fst =
        some (pos 0 (-1) 0) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).map (fun z => z.2.1) =
      some (Tile.Construction.Native.SelectClassifier.commitKind i false bp) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[7]?).map Prod.fst =
        some (pos 1 (-1) 0) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[9]?).map Prod.fst =
        some (pos 0 (-1) 1) := by
  have h := Tile.Construction.Select.ShapeFacts.commitAll_eq i
  unfold commitAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1 bp (by cases bp <;> simp)
  obtain ⟨⟨a, b⟩, c⟩ := h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · cases hz8 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[8]? <;>
    cases hz7 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[7]? <;>
    cases hz9 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[9]? <;>
    simp_all

end Tile.Construction.Select.ShapeIdx



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

/-- A prefix of a concatenation is a prefix of the first part, or extends it. -/
theorem prefix_append_cases {l l₁ l₂ : List Bool} (h : l <+: l₁ ++ l₂) :
    (∃ k, k ≤ l₁.length ∧ l = l₁.take k) ∨ ∃ l', l = l₁ ++ l' ∧ l' <+: l₂ := by
  by_cases hle : l.length ≤ l₁.length
  · left
    refine ⟨l.length, hle, ?_⟩
    have h1 : l <+: l₁ := List.prefix_of_prefix_length_le h (List.prefix_append l₁ l₂) hle
    exact List.prefix_iff_eq_take.mp h1
  · right
    have h1 : l₁ <+: l :=
      List.prefix_of_prefix_length_le (List.prefix_append l₁ l₂) h (by omega)
    obtain ⟨l', rfl⟩ := h1
    refine ⟨l', rfl, ?_⟩
    obtain ⟨r, hr⟩ := h
    rw [List.append_assoc] at hr
    exact ⟨r, List.append_cancel_left hr⟩

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem EffectPath.output {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    OutputPath D s input out t := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out events t r hr hs hb hk h ih => exact .cons s b bs out t r hr hs hb hk ih

theorem effectPath_of_outputPath {D : Data} (edge : Nat → Bool → Bool → Nat → Bool)
    {s t : Nat} {input out : List Bool} (h : OutputPath D s input out t) :
    ∃ events, EffectPath D edge s input out events t := by
  induction h with
  | nil s => exact ⟨[],.nil s⟩
  | cons s b bs out t r hr hs hb hk h ih =>
    obtain ⟨events,he⟩ := ih
    exact ⟨edge s b r.bp r.t :: events,.cons s b bs out events t r hr hs hb hk he⟩

theorem EffectPath.append {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s u t : Nat} {i₁ i₂ o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : EffectPath D edge s i₁ o₁ e₁ u) (h₂ : EffectPath D edge u i₂ o₂ e₂ t) :
    EffectPath D edge s (i₁ ++ i₂) (o₁ ++ o₂) (e₁ ++ e₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out events u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) (events ++ e₂) t r hr hs hb hk (ih h₂)

theorem EffectPath.lengths {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    out.length = input.length ∧ events.length = input.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.PrefixEffect

/-- A true edge annotation exposes the actual two entries of the shared
source-name array together with both bit fields. -/
theorem namedTake_names (s t : Nat) (b bp : Bool) (h : namedTakeB s b bp t = true) :
    ∃ a z : StateName, Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a ∧
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z ∧
      b = false ∧ bp = true ∧ Tile.Construction.Take.Prime.SemTake a z := by
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? with
  | none => simp [namedTakeB,hs] at h
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | none => simp [namedTakeB,hs,ht] at h
    | some z => exact ⟨a,z,rfl,rfl,(namedTakeB_spec s t b bp a z hs ht).mp h⟩

/-- The semantic TAKE guard is a live, still untaken y/f flag and the
TAKE action. The installed written bit does not define this guard. -/
theorem semanticTake_spec (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) :
    semanticTake g s a = true ↔ g.2.1 = true ∧ g.2.2.2 = false ∧ a = .take ∧
      ∃ m em t, s = .flag m em t ∧ (m = .y ∨ m = .f) := by
  cases s with
  | flag m em t => cases m <;> cases a <;> simp [semanticTake,isTake,and_assoc]
  | _ => cases a <;> simp [semanticTake,isTake]

/-- Split an actual history by input while preserving both output vectors
and the same actual intermediate table state. -/
theorem effectPath_split {D : Data} {edge : Nat → Bool → Bool → Nat → Bool} :
    ∀ (i₁ i₂ : List Bool) (s t : Nat) (out events : List Bool),
      EffectPath D edge s (i₁ ++ i₂) out events t →
      ∃ u o₁ o₂ e₁ e₂, out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
        EffectPath D edge s i₁ o₁ e₁ u ∧ EffectPath D edge u i₂ o₂ e₂ t := by
  intro i₁
  induction i₁ with
  | nil =>
    intro i₂ s t out events h
    exact ⟨s,[],out,[],events,rfl,rfl,.nil s,h⟩
  | cons b bs ih =>
    intro i₂ s t out events h
    cases h with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ := ih i₂ r.t t out events hrest
      exact ⟨u,r.bp :: o₁,o₂,edge s b r.bp r.t :: e₁,e₂,
        congrArg (List.cons r.bp) ho,congrArg (List.cons (edge s b r.bp r.t)) he,
        .cons s b bs o₁ e₁ u r hr hs hb hk h₁,h₂⟩

/-- The representative-state check lifts back to the actual semantic state,
retaining its ordinal and its successor signature. -/
theorem step_of_canon (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) (canon (sig q)) s =
        some (s',q')) :
    ∃ r, Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',r) ∧
        sig r = sig q' := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z,r⟩,hr,he⟩ := Option.map_eq_some_iff.mp hh
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,hsig⟩ := he
  exact ⟨r,hr,hsig⟩

/-- SELECT changes marks inside a symbol and preserves its physical width.
The counter-pair constructor keeps its actual twelve-bit encoding. -/
theorem step_encoding_length (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
    (encF s').length = (encF s).length := by
  cases s with
  | flag m em tb =>
    by_cases hl : q.live = true
    · simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hl,↓reduceIte] at h
      obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp h
      have hs := congrArg Prod.fst he
      dsimp only at hs
      rw [← hs]
      rfl
    · have hf : q.live = false := Bool.eq_false_iff.mpr hl
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hf,Bool.false_eq_true,
          ↓reduceIte,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      rfl
  | _ =>
    simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,Prod.mk.injEq]
        at h
    obtain ⟨rfl,_⟩ := h
    rfl

/-- An arbitrary actual body/E prefix determines a legal sequence of
semantic symbol steps and a final cut, retaining both complete histories. -/
theorem body_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Tile.Construction.Passes.Out.CarriedWord.Sym) (p : Ph)
        (q : Tile.Construction.Passes.Out.CarriedWord.SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body →
      body.foldl phStep p = phFin → lookupCode ct (p,sig q) = some c →
      ∀ (input out events : List Bool) (t : Nat),
        input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF →
        EffectPath D namedTakeB c input out events t →
        SemanticPrefix q (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) input out
            events := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hfin hc input out events t hpre hpath
    have hp : p = phFin := hfin
    subst p
    have hpre' : input <+: encF Tile.Construction.Passes.Out.CarriedWord.Sym.E := by simpa only [List.nil_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using hpre
    have hi := List.prefix_iff_eq_take.mp hpre'
    have hk := hpre'.length_le
    have hpath' :
        EffectPath D namedTakeB c ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take
        input.length)
        out events t := by rw [← hi]; exact hpath
    obtain ⟨ho,he⟩ := hFact.terminal_reverse ((phFin,sig q),c)
      (mem_of_lookupCode hc) rfl input.length hk t out events hpath'
    rw [hi,ho,he]
    exact .terminal q input.length hk
  | cons s body ih =>
    intro p q c halpha hph hfin hc input out events t hpre hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    have hpre' : input <+: encF s ++
        (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
      simpa only [List.cons_append,List.flatMap_cons] using hpre
    rcases Tile.Construction.Select.WordTrace.prefix_append_cases hpre' with
        ⟨k,hk,hi⟩ | ⟨rest,hi,hrest⟩
    · subst input
      obtain ⟨a,s',q',hstep,ho,he,_⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 k hk t out events hpath
      obtain ⟨qnext,hactual,_⟩ := step_of_canon q s a s' q' hstep
      rw [ho,he]
      exact .cut q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext k hk
          hactual
    · subst input
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ :=
        effectPath_split (encF s) rest c t out events hpath
      have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) o₁ e₁ u := by
        simpa only [List.take_length] using h₁
      obtain ⟨a,s',q',hstep,ho₁,he₁,hcode⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u o₁ e₁ h₁'
      obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q' hstep
      have hnext : lookupCode ct (phStep p s,sig qnext) = some u := by
        rw [hsig]
        exact hcode rfl
      have hout : o₁ = encF s' := by
        simpa only [← step_encoding_length q s s' a qnext hactual,List.take_length] using ho₁
      have htail := ih (phStep p s) qnext u
        (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hfin hnext
        rest o₂ e₂ t hrest h₂
      rw [ho,he,hout,he₁]
      exact .next q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext rest o₂
          e₂ hactual htail

/-- Header authenticity and the local body correspondence apply to every
actual H.sel history; no chosen pass schedule or completion is required. -/
theorem hsel_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) (body : List Tile.Construction.Passes.Out.CarriedWord.Sym)
    (halpha : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (input out events : List Bool) (t : Nat)
    (hpre : input <+: true :: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF)
    (hpath : EffectPath D namedTakeB start input out events t) :
    HselSemanticPrefix body input out events := by
  cases input with
  | nil => cases hpath; exact .empty
  | cons b input =>
    obtain ⟨suffix,hfull⟩ := hpre
    have hb : b = true := (List.cons.inj hfull).1
    have hinput : input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF :=
      ⟨suffix,(List.cons.inj hfull).2⟩
    subst b
    cases hpath with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      have hhead : EffectPath D namedTakeB start [true] [r.bp]
          [namedTakeB start true r.bp r.t] r.t :=
        .cons start true [] [] [] r.t r hr hs hb hk (.nil r.t)
      obtain ⟨ho,he,hcode⟩ := hFact.header_reverse r.t [r.bp]
        [namedTakeB start true r.bp r.t] hhead
      have hw : r.bp = true := (List.cons.inj ho).1
      have hev : namedTakeB start true r.bp r.t = false := (List.cons.inj he).1
      have hbody := body_prefix_effect D ct start hFact body ph0 Data.q0 r.t
        halpha hph hfin hcode input out events t hinput hrest
      rw [hev,hw]
      exact .header input out events hbody

theorem encF_length_ne_five (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : (encF s).length ≠
    5 := by
  cases s <;> simp [encF,enc]

/-- This uses the semantic guard, independently of installed source names. -/
theorem expectedEvents_last_true (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) (k : Nat) :
    (expectedEvents g s a k).getLast? = some true ↔ k = 5 ∧ semanticTake g s a = true := by
  by_cases hk : k = 0
  · subst k
    simp [expectedEvents]
  · simp only [expectedEvents,List.getLast?_map,List.getLast?_range,hk,if_false,
      Option.map_some,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩

theorem SemanticTakePrefix.last {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {word : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticTakePrefix q word input out events) :
    events.getLast? = some true := by
  induction h with
  | here q s rest a s' q' hk step ht =>
    exact (expectedEvents_last_true _ _ _ 5).mpr ⟨rfl,ht⟩
  | next q s rest a s' q' input out events step tail ih =>
    simp only [List.getLast?_append,ih,Option.some_or]

/-- A true last event localizes the legal semantic derivation to one fifth
flag-bit cut. A full six/twelve-bit symbol or E cannot be that last cut. -/
theorem semantic_take_of_last {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {word : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticPrefix q word input out events) :
    events.getLast? = some true → SemanticTakePrefix q word input out events := by
  induction h with
  | cut q s rest a s' q' k hk step =>
    intro hl
    obtain ⟨rfl,ht⟩ := (expectedEvents_last_true _ _ _ k).mp hl
    exact .here q s rest a s' q' hk step ht
  | next q s rest a s' q' input out events step tail ih =>
    intro hl
    cases he : events.getLast? with
    | none =>
      have hnil : events = [] := List.getLast?_eq_none_iff.mp he
      subst events
      simp only [List.append_nil] at hl
      exact False.elim (encF_length_ne_five s ((expectedEvents_last_true _ _ _ _).mp hl).1)
    | some b =>
      have hb : b = true := by
          simpa only [List.getLast?_append,he,Option.some_or,Option.some.injEq] using hl
      subst b
      exact .next q s rest a s' q' input out events step (ih he)
  | terminal q k hk =>
    intro hl
    by_cases hz : k = 0 <;> simp only [List.getLast?_replicate,hz,if_true,if_false]
                                at hl <;> cases hl

theorem last_false_cons_iff (events : List Bool) :
    (false :: events).getLast? = some true ↔ events.getLast? = some true := by
  cases he : events.getLast? with
  | none =>
    simp only [List.getLast?_cons,he,Option.getD_none,Option.some.injEq,Bool.false_eq_true,
        iff_false]
    constructor <;> intro h <;> cases h
  | some b => cases b <;> simp only [List.getLast?_cons,he,Option.getD_some,Option.some.injEq]

theorem HselTakePrefix.last {body : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool}
    (h : HselTakePrefix body input out events) : events.getLast? = some true := by
  cases h with
  | header input out events tail => exact (last_false_cons_iff events).mpr tail.last

theorem hsel_take_of_last {body : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool}
    (h : HselSemanticPrefix body input out events) (hl : events.getLast? = some true) :
    HselTakePrefix body input out events := by
  cases h with
  | empty => cases hl
  | header input out events tail =>
    exact .header input out events (semantic_take_of_last tail ((last_false_cons_iff events).mp hl))

/-- Canonical source semantics for any actual prefix, at the source index
of the physical side. The installed tables supply the entire Fact premise. -/
theorem encodes_prefix_effect (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    (input out events : List Bool) (t : Nat) (hpre : input <+: v)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 input out events t) :
    ∃ dig cb probe,
      Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe) ∧
      (∀ x ∈ cb, x.length = W) ∧ v = Tile.Construction.Select.Payload.rowWord code hcode dig cb
          probe p s ∧
      HselSemanticPrefix
        (rowF (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
            (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)))
        input out events := by
  obtain ⟨_,dig,cb,probe,hfr,hw,hv⟩ := hEnc
  let c := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  have hv' : v = true :: (rowF c (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)) ++
      [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun c hfr (Tile.Construction.Passes.Out.CarriedWord.selInMarks
      (p,s)) rfl
  refine ⟨dig,cb,probe,hfr,hw,hv,?_⟩
  apply hsel_prefix_effect (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
    (evenCode (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) 3 (prefixEffectFact_even _)
    (rowF c (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s))) (rowF_sel c (p,s)) hph hfin
        input out events t
  · rw [← hv']
    exact hpre
  · exact hpath

theorem CanonicalTakePrefix.last {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {W : Nat} {v : List Bool} {p : Nat} {s : Fin 4} {input out events : List Bool}
    (h : CanonicalTakePrefix code hcode W v p s input out events) : events.getLast? =
        some true := by
  obtain ⟨dig,cb,probe,_,_,_,ht⟩ := h
  exact ht.last

/-- The current actual row is appended to its actual prefix before semantic
extraction. Both bit fields, endpoint and complete histories are preserved. -/
theorem canonical_current_iff_named (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s) (st : Nat) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows)
    (hbit : v[st]? = some r.b)
    (hk : 4 ≤ (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf r.s)
    (out events : List Bool)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 (v.take st) out events r.s) :
    CanonicalTakePrefix code hcode W v p s (v.take st ++ [r.b]) (out ++ [r.bp])
      (events ++ [namedTakeB r.s r.b r.bp r.t]) ↔ namedTakeB r.s r.b r.bp r.t = true := by
  constructor
  · intro ht
    have hl := ht.last
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] using
        hl
  · intro hn
    have hrow : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
        r.s [r.b] [r.bp] [namedTakeB r.s r.b r.bp r.t] r.t :=
      .cons r.s r.b [] [] [] r.t r hr rfl rfl hk (.nil r.t)
    have hfull := hpath.append hrow
    have ht : v.take st ++ [r.b] = v.take (st+1) := by
      rw [List.take_add_one,hbit,Option.toList_some]
    have hpre : v.take st ++ [r.b] <+: v := by
      rw [ht]
      exact ⟨v.drop (st+1),List.take_append_drop _ _⟩
    obtain ⟨dig,cb,probe,hfr,hw,hv,hsem⟩ := encodes_prefix_effect code hcode d W v p s hEnc
      _ _ _ r.t hpre hfull
    refine ⟨dig,cb,probe,hfr,hw,hv,hsel_take_of_last hsem ?_⟩
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,hn]

end Tile.Construction.Take.PrimeRecognition



end

-- source: Tile.Construction.Select.ExitTake
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

open Tile.Construction.Take.PrimeRecognition (step_of_canon effectPath_split evenCode prefixEffectFact_even)

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

end Tile.Construction.Select.ExitTake



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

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
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

/-- **Every registered SELECT station has a receiver C′/D′ ancestor** whose SELECT data it
carries. -/
theorem select_station_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        Anc raw src child ∧ (ancestry.registration src).source = .receiver context (.cd index) ∧
        role.word = context.selectWord ∧ role.side = context.selectSide ∧ role.odd = false ∧
        role.frame = context.selectFrame hcode hseed := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, Relation.ReflTransGen.single hpc, hps, word, side,
          parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := stationEdge_facts edge
        obtain ⟨src, context, index, hanc, hreg, hw', hs', ho', hf'⟩ :=
          ih _ hlt parent rfl before oldChoice hps
        exact ⟨src, context, index, hanc.tail hpc, hreg, hw.symm.trans hw', hs.symm.trans hs',
          ho.symm.trans ho', hf.symm.trans hf'⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Invariant.StationTake
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationTake

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Prefix.Source

open Tile.Construction.Tower.History

open Tile.Construction.Select.Select (Row)

/-- **A TAKE source state is not keyed.**  Its source name is a `SemTake` source, while
every installed state with key id `< 4` carries one of the four live key names. -/
theorem take_source_keyed (side : Fin 4) (odd : Bool) (s : Nat) (b bp : Bool) (t : Nat)
    (hn : Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t = true) :
    4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s := by
  obtain ⟨a, z, hs, -, -, -, hsem⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names s t b
      bp hn
  have hlt : s < 2904 := by
    have := (Array.getElem?_eq_some_iff.mp hs).1
    rwa [Tile.Construction.Family.SelectSpelling.stationStateNames_size] at this
  obtain ⟨hnD, -, -, -, hkey, hname, -⟩ := Tile.Construction.Passes.Cbp.Keys.liveKeyTables side odd
  have hsD : s < (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).n := by
      rw [hnD]; exact hlt
  by_contra hcon
  have hk : ∃ key : Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey,
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = key.id := by
    have h4 : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s < 4 := by omega
    rcases (by omega : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 0 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 1 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 2 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s =
            3) with h | h | h | h
    · exact ⟨.align, h⟩
    · exact ⟨.fup, h⟩
    · exact ⟨.pace, h⟩
    · exact ⟨.bterm, h⟩
  obtain ⟨key, hkid⟩ := hk
  have hidx : s = key.index := ((hkey s hsD key).mp hkid)
  have hnm : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some key.name := by
    rw [hidx]; exact (hname key).1
  rw [hs] at hnm
  have ha : a = key.name := Option.some.inj hnm
  subst ha
  cases key <;> simp [Tile.Construction.Take.Prime.SemTake,
                  Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.name] at hsem

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Invariant.StationTake



end

-- source: Tile.Construction.Select.Trace
section

set_option autoImplicit false

namespace Tile.Construction.Select.Trace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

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

/-- The written-prefix facts of one SELECT station edge. -/
theorem stationEdge_trace {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    (after.slot.val = before.slot.val + 1 ∧
        before.trace.writtenPrefix = after.trace.writtenPrefix ∧
        (before.trace.row = after.trace.row ∨ before.choiceReached = false)) ∨
      (after.slot.val = 0 ∧
        after.trace.writtenPrefix = before.trace.writtenPrefix ++ [before.trace.row.bp]) :=
  match edge with
  | .serial _ _ _ _ _ _ _ row _ written next => Or.inl ⟨next, written, Or.inl row⟩
  | .pending _ _ refinement next =>
      Or.inl ⟨next, refinement.2.2.2.2.2.2.1, Or.inr refinement.2.2.2.2.2.2.2.1⟩
  | .nextColumn _ _ _ _ _ _ _ first _ _ written => Or.inr ⟨first, written⟩

/-- The read bit of a station is its word bit at its column. -/
theorem read_at {r : SelectStationRole} {w : List Bool} {c : Nat}
    (hw : r.word.bits = w) (hc : r.column.val = c) : w[c]? = some r.trace.row.b := by
  have key : ∀ (l : List Bool) (i : Fin l.length) (b : Bool), l[i.val]'i.isLt = b → l = w →
      i.val = c → w[c]? = some b := by
    intro l i b h hl hi
    subst hl; subst hi
    rw [List.getElem?_eq_getElem i.isLt, h]
  exact key r.word.bits r.column r.trace.row.b r.trace.read_eq.symm hw hc

/-- Two stations of one word at one column read the same bit. -/
theorem read_eq_of {r r' : SelectStationRole} (hw : r.word = r'.word)
    (hc : r.column.val = r'.column.val) : r.trace.row.b = r'.trace.row.b := by
  have h1 := read_at (r := r) (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
      hw) hc
  have h2 := read_at (r := r') rfl rfl
  rw [h2] at h1
  exact (Option.some.inj h1).symm

/-- An even read-zero station at slot `≥ 8` has reached its choice slot. -/
theorem choiceReached_of_eight (r : SelectStationRole) (hodd : r.odd = false)
    (hb : r.trace.row.b = false) (h8 : 8 ≤ r.slot.val) : r.choiceReached = true := by
  have key : ∀ (o b : Bool), o = false → b = false →
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side o).slots b r.trace.row.bp).take
        (r.slot.val+1)).any (fun slot => decide (slot.2.2 =
            Tile.Construction.Select.Select.Mode.choice)) = true := by
    intro o b ho hb'
    subst ho; subst hb'
    have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem r.side r.trace.row.bp
    have h8' : (((Tile.Construction.Family.Select.evenData r.side).slots false r.trace.row.bp).take
        (r.slot.val+1))[8]? =
        some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
          Tile.Construction.Native.SelectClassifier.commitKind r.side false r.trace.row.bp,
          Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
      rw [List.getElem?_take_of_lt (by omega)]
      exact hget
    apply List.any_eq_true.mpr
    exact ⟨_, List.mem_of_getElem? h8', by simp⟩
  unfold SelectStationRole.choiceReached
  exact key r.odd r.trace.row.b hodd hb

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **Every earlier slot of the same column is an ancestor station with the same
written prefix**, and from slot 8 of an even read-zero row on, with the same row. -/
theorem slot_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ i ≤ role.slot.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = role.column.val ∧ role'.slot.val = i ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix = role.trace.writtenPrefix ∧
        (role.odd = false → role.trace.row.b = false → 8 ≤ i →
          role'.trace.row = role.trace.row) := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc i hi
  by_cases heq : i = role.slot.val
  · exact ⟨child, role, choice, .refl, hsrc, rfl, heq.symm, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ => rfl⟩
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases stationEdge_trace edge with ⟨hslot, hwp, hrow⟩ | ⟨hslot, -⟩
        · have hcol : role.column.val = before.column.val := by
            rcases hstep with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · omega
          obtain ⟨anc, r', c', hanc, hreg, hcol', hslot', hw', hs', ho', hf', hwp', hrow'⟩ :=
            ih _ hlt parent rfl before oldChoice hps i (by omega)
          refine ⟨anc, r', c', hanc.tail hpc, hreg, hcol'.trans hcol.symm, hslot',
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf, hwp'.trans hwp, ?_⟩
          intro hodd hb h8
          have hodd' : before.odd = false := ho.trans hodd
          have hb' : before.trace.row.b = false :=
            (read_eq_of hw hcol.symm).trans hb
          have hbr : before.trace.row = role.trace.row := by
            rcases hrow with h | h
            · exact h
            · have := choiceReached_of_eight before hodd' hb' (by omega)
              rw [h] at this
              cases this
          exact (hrow' hodd' hb' h8).trans hbr
        · omega

/-- **Every earlier column `c` has an ancestor station at its last slot whose
written bit is entry `c` of the descendant's written prefix.** -/
theorem column_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ c < role.column.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = c ∧
        role'.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role'.side
            role'.odd).slots
          role'.trace.row.b role'.trace.row.bp).length ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix ++ [role'.trace.row.bp] <+: role.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc c hc
  obtain ⟨a0, r0, c0, hanc0, hreg0, hcol0, hslot0, hw0, hs0, ho0, hf0, hwp0, -⟩ :=
    slot_ancestor_trace ancestry child role choice hsrc 0 (Nat.zero_le _)
  have hle0 := anc_rank_le hanc0
  rcases ancestry.source_edge a0 with hinit | ⟨parent, href, hedge⟩
  · rw [hreg0] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent a0 := href
    have hlt := parentOf_rank_lt hpc
    rw [hreg0] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases stationEdge_trace edge with ⟨hslot, -, -⟩ | ⟨-, hwp⟩
        · omega
        · rcases hstep with ⟨hslot', -⟩ | ⟨-, hcol, hlast⟩
          · omega
          · have hpre : before.trace.writtenPrefix ++ [before.trace.row.bp] <+:
                role.trace.writtenPrefix := by
              rw [← hwp0, hwp]
            by_cases hcb : c = before.column.val
            · exact ⟨parent, before, oldChoice, (hanc0.head hpc), hps, hcb.symm, hlast,
                hw.trans hw0, hs.trans hs0, ho.trans ho0, hf.trans hf0, hpre⟩
            · rw [← hn] at ih
              obtain ⟨anc, r', c', hanc, hreg, hcol', hlast', hw', hs', ho', hf', hpre'⟩ :=
                ih _ (by omega) parent rfl before oldChoice hps c (by omega)
              exact ⟨anc, r', c', hanc.trans (hanc0.head hpc), hreg, hcol', hlast',
                hw'.trans (hw.trans hw0), hs'.trans (hs.trans hs0), ho'.trans (ho.trans ho0),
                hf'.trans (hf.trans hf0),
                hpre'.trans ((List.prefix_append _ _).trans hpre)⟩

/-- The written prefix of a station has its column's length. -/
theorem writtenPrefix_length (r : SelectStationRole) :
    r.trace.writtenPrefix.length = r.column.val := by
  rw [r.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt r.column.isLt)]

/-- **Entry `c` of a station's written prefix is the written bit of its actual
last-slot ancestor at column `c`.** -/
theorem written_of_column_ancestor {role r : SelectStationRole}
    (hpre : r.trace.writtenPrefix ++ [r.trace.row.bp] <+: role.trace.writtenPrefix) :
    role.trace.writtenPrefix[r.column.val]? = some r.trace.row.bp := by
  obtain ⟨t, ht⟩ := hpre
  rw [← ht, List.getElem?_append_left (by simp [writtenPrefix_length]),
    List.getElem?_append_right (le_of_eq (writtenPrefix_length r)),
    writtenPrefix_length, Nat.sub_self]
  rfl

end

end Tile.Construction.Select.Trace



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- Every choice slot of an even read-zero CBP row is the cell `(0, -1, 0)`. -/
theorem choice_slot_pos (side : Fin 4) (odd b bp : Bool) (hodd : odd = false) (hb : b = false)
    (x : Tile.Construction.Select.Select.Slot) (hx : x ∈
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)
    (hc : x.2.2 = Tile.Construction.Select.Select.Mode.choice) : x.1 =
        Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  subst hodd hb
  have hall : ∀ (side : Fin 4) (bp : Bool),
      ((Tile.Construction.Family.Select.evenData side).slots false bp).all (fun x =>
        !(decide (x.2.2 = Tile.Construction.Select.Select.Mode.choice)) ||
          decide (x.1 = Tile.Construction.Select.Select.pos 0 (-1) 0)) = true := by
    intro side bp
    rw [Tile.Construction.Family.Select.evenData_slots side]
    cases bp <;> decide +kernel
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false =
      Tile.Construction.Family.Select.evenData side := rfl
  rw [hD] at hx
  have := List.all_eq_true.mp (hall side bp) x hx
  simpa [hc] using this

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Invariant.FirstDecodeChronology
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.FirstDecodeChronology

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Native.CommitLegal

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Invariant.FirstDecodeLocal

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

theorem sideIdx_injective : Function.Injective Tile.Construction.Seed.MacroSeedLane.sideIdx := by
  intro a b h
  revert h
  fin_cases a <;> fin_cases b <;> decide

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Invariant.FirstDecodeChronology



end

-- source: Tile.Construction.Progress.CaseClaimNoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseClaimNoEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Seed.Interior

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

/-- The centre depends only on the receiver block. -/
theorem centre_eq {c₁ c₂ : ReceiverContext code} (h : c₁.receiver = c₂.receiver) :
    c₁.centre hcode hseed = c₂.centre hcode hseed := by
  unfold ReceiverContext.centre
  rw [h]

end

end Tile.Construction.Progress.CaseClaimNoEntry



end

-- source: Tile.Construction.Take.Decode
section

set_option autoImplicit false

namespace Tile.Construction.Take.Decode

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Invariant.SourceAncestry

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

/-- The only choice slot of an even read-zero row is slot 8. -/
theorem choice_index_eight (side : Fin 4) (bp : Bool) (i : Nat)
    (hi : i < ((Tile.Construction.Family.Select.evenData side).slots false bp).length)
    (hc : (((Tile.Construction.Family.Select.evenData side).slots false bp)[i]'hi).2.2 =
        Tile.Construction.Select.Select.Mode.choice) :
    i = 8 := by
  -- A choice slot sits on the commit cell `(0,-1,0)` (`choice_slot_pos`), slot `8` sits there
  -- (`commit_pos`), and the cells of a shape are distinct (`BF.data_nodup`).
  have hx := Tile.Construction.Take.Address.choice_slot_pos side false false bp rfl rfl _
    (List.getElem_mem hi) hc
  have h8 := (Tile.Construction.Select.ShapeIdx.commit_pos side bp).1
  have hnd : (((Tile.Construction.Family.Select.evenData side).slots false bp).map
      Prod.fst).Nodup := by
    rw [Tile.Construction.Family.Select.evenData_slots side]
    exact (List.nodup_append.mp (Tile.Construction.Select.Select.BF.data_nodup false bp false)).1
  have hi' : i < (((Tile.Construction.Family.Select.evenData side).slots false bp).map
      Prod.fst).length := by
    rw [List.length_map]
    exact hi
  apply (List.getElem?_inj hi' hnd).mp
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, h8]
  exact congrArg some hx

/-- A semantic TAKE station sits at slot 8. -/
theorem take_slot (role : SelectStationRole) (hodd : role.odd = false) (htake : role.IsTake) :
    role.slot.val = 8 := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  have key : ∀ (o b : Bool) (i : Nat)
      (hi : i < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).slots b
          role.trace.row.bp).length),
      o = false → b = false →
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).slots b
          role.trace.row.bp)[i]'hi).2.2 =
        Tile.Construction.Select.Select.Mode.choice → i = 8 := by
    intro o b i hi ho hb' hc
    subst ho; subst hb'
    exact choice_index_eight role.side role.trace.row.bp i hi hc
  exact key role.odd role.trace.row.b role.slot.val role.slot.isLt hodd hb htake.1

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Take.Decode



end

-- source: Tile.Construction.Take.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Take.Sites

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed)

open Tile.Construction.Select.PrefixEffect (semanticTake)

open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix CanonicalTakePrefix)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_flagSyms)

open Tile.Construction.Prefix.Source

theorem selMark_taken {tk : Option ℕ} {i : ℕ} {m : Mark} {a : Act} {r : Option ℕ × Bool}
    (h : selMark tk i m a = some r) : (tk.isSome = true → r.1.isSome = true) ∧
      (r.2 = true → r.1.isSome = true) := by
  cases tk <;> cases m <;> cases a <;> simp [selMark] at h <;> subst h <;> simp

theorem step_taken_some {q : SState} {s : Sym} {a : Act} {s' : Sym} {q' : SState}
    (h : selectStep (fun _ => a) q s = some (s', q')) (hq : q.taken.isSome = true) :
    q'.taken.isSome = true := by
  cases s with
  | B st dg =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | SEG l =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | flag m e t =>
      by_cases hl : q.live = true
      · simp only [selectStep, hl, ↓reduceIte] at h
        obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        rw [← he.2]
        exact (selMark_taken hr).1 hq
      · simp only [selectStep, hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h
        rw [← h.2]; exact hq
  | _ =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq

/-- The state before a semantic TAKE prefix is untaken. -/
theorem stp_untaken : ∀ {q : SState} {w : List Sym} {i o e : List Bool},
    SemanticTakePrefix q w i o e → q.taken.isSome = false := by
  intro q w i o e h
  induction h with
  | here q s rest a s' q' hk step take =>
      obtain ⟨-, hu, -⟩ := (Tile.Construction.Take.PrimeRecognition.semanticTake_spec _ _ _).mp take
      simpa [sig] using hu
  | next q s rest a s' q' input out events step tail ih =>
      cases hq : q.taken.isSome
      · rfl
      · have := step_taken_some step hq
        rw [ih] at this
        cases this

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Take.Sites



end

-- source: Tile.Construction.Select.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Select.Select

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem pref8_eq (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp).take 8 = pref8 d := by
  unfold pref8
  rw [Tile.Construction.Family.Select.evenData_slots d]
  cases bp <;> decide +kernel

theorem pref8_closed (d : Fin 4) :
    (pref8 d).all (fun z => Data.closedB z.2.1 [Sel.s]) = true := by
  unfold pref8
  rw [Tile.Construction.Family.Select.evenData_slots d]
  decide +kernel

theorem pref8_get (d : Fin 4) (bp bp' : Bool) (i : Nat) (hi : i < 8) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[i]? =
      ((Tile.Construction.Family.Select.evenData d).slots false bp')[i]? := by
  have h := congrArg (fun l : List Slot => l[i]?)
    ((pref8_eq d bp).trans (pref8_eq d bp').symm)
  simpa only [List.getElem?_take_of_lt hi] using h

/-- First-eight symbolic full tiles depend only on the row's source state. -/
theorem preSA_symbolic (d : Fin 4) (r r' : Row)
    (hs : r.s = r'.s) (i : Nat) (hi : i < 8) (x x' : Slot)
    (hx : ((Tile.Construction.Family.Select.evenData d).slots false r.bp)[i]? = some x)
    (hx' : ((Tile.Construction.Family.Select.evenData d).slots false r'.bp)[i]? = some x') :
    x = x' ∧ (Tile.Construction.Family.Select.evenData d).tile x.2.1 r =
      (Tile.Construction.Family.Select.evenData d).tile x'.2.1 r' := by
  have he : x = x' := Option.some.inj
    (hx.symm.trans ((pref8_get d r.bp r'.bp i hi).trans hx'))
  subst x'
  have hpref : (pref8 d)[i]? = some x := by
    have h := congrArg (fun l : List Slot => l[i]?) (pref8_eq d r.bp)
    rw [List.getElem?_take_of_lt hi] at h
    exact h.symm.trans hx
  have hc := List.all_eq_true.mp (pref8_closed d) x (List.mem_of_getElem? hpref)
  refine ⟨rfl,?_⟩
  apply (Tile.Construction.Family.Select.evenData d).closedB_sound x.2.1 [Sel.s] hc r' r
  change [r.s] = [r'.s]
  rw [hs]

end

end Tile.Construction.Select.PrefixGeometry



end

-- source: Tile.Construction.Return.Take
section

set_option autoImplicit false

namespace Tile.Construction.Return.Take

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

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

theorem outputPath_unique {D : Tile.Construction.Select.Select.Data} (hW : D.WF) :
    ∀ {s : Nat} {input out : List Bool} {t : Nat}, OutputPath D s input out t →
      ∀ {out' : List Bool} {t' : Nat}, OutputPath D s input out' t' → out = out' → t = t' := by
  intro s input out t h
  induction h with
  | nil s => intro out' t' h' _; cases h'; rfl
  | cons s b bs out t r hr hs hb hk h ih =>
    intro out' t' h' hout
    cases h' with
    | cons _ _ _ out₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst heq
      exact ih h₂ (List.cons.inj hout).2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem cbpData_even {side : Fin 4} {odd : Bool} (h : odd = false) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd =
        Tile.Construction.Family.Select.evenData side := by
  rw [h]; rfl

/-- The choice slot 8 of an even read-zero row. -/
theorem slot_eight (side : Fin 4) (odd b bp : Bool) (ho : odd = false) (hb : b = false) :
    ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)[8]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind side false bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
  subst ho; subst hb
  exact Tile.Construction.Native.SelectClassifier.even_commit_getElem side bp

end

end Tile.Construction.Return.Take



end

-- source: Tile.Construction.Select.NoTakeOutput
section

set_option autoImplicit false

namespace Tile.Construction.Select.NoTakeOutput

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect Tile.Construction.Take.PrimeRecognition

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- With functional options, fixed input and output determine the annotated events
and the final control as well as the entire row sequence. -/
theorem effectPath_unique {D : Data} (hW : D.WF) (event : Nat → Bool → Bool → Nat → Bool) :
    ∀ {s : Nat} {input out events : List Bool} {t : Nat},
      EffectPath D event s input out events t →
      ∀ {out' events' : List Bool} {t' : Nat},
        EffectPath D event s input out' events' t' → out = out' → events = events' ∧ t = t' := by
  intro s input out events t h
  induction h with
  | nil s => intro out' events' t' h' hout; cases h'; exact ⟨rfl,rfl⟩
  | cons s b bs out events t r hr hs hb hk h ih =>
    intro out' events' t' h' hout
    cases h' with
    | cons _ _ _ out₂ events₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst r'
      obtain ⟨hev,ht⟩ := ih h₂ (List.cons.inj hout).2
      exact ⟨congrArg (List.cons (event s b r.bp r.t)) hev,ht⟩

/-- Legal steps without a semantic TAKE have the same output and successor state. -/
theorem step_plain_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (ha : semanticTake (sig q) s a = false)
    (ha' : semanticTake (sig q) s a' = false) : u = u' ∧ r = r' := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;> cases a' <;>
      simp_all [selectStep, selMark, semanticTake, sig, isTake]
  all_goals simp_all [selectStep]

/-- The first four encoded output bits are independent of the chosen legal action. -/
theorem step_four_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r')) :
    (encF u).take 4 = (encF u').take 4 := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;> cases a' <;>
      simp_all [selectStep, selMark, encF, enc] <;>
      rcases h with ⟨rfl,rfl⟩ <;> rcases h' with ⟨rfl,rfl⟩ <;> simp [encF,enc]
  all_goals simp_all [selectStep]

/-- Observing the fifth event as false excludes the semantic TAKE. -/
theorem zero_event_means_plain
    (q : SState) (s : Sym) (a : Act) (k : Nat) (hk : 5 ≤ k)
    (hz : ∀ e ∈ expectedEvents (sig q) s a k, e = false) :
    semanticTake (sig q) s a = false := by
  apply hz
  unfold expectedEvents
  apply List.mem_map.mpr
  refine ⟨4, List.mem_range.mpr (by omega), ?_⟩
  simp

/-- Any two equally long event-free cuts of one symbol emit identical output. -/
theorem step_zero_output_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState) (k : Nat)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (hz : ∀ e ∈ expectedEvents (sig q) s a k, e = false)
    (hz' : ∀ e ∈ expectedEvents (sig q) s a' k, e = false) :
    (encF u).take k = (encF u').take k := by
  by_cases hk : k ≤ 4
  · have h4 := step_four_unique q s a a' u u' r r' h h'
    calc
      (encF u).take k = ((encF u).take 4).take k := by
        simp only [List.take_take, Nat.min_eq_left hk]
      _ = ((encF u').take 4).take k := congrArg (fun x : List Bool => x.take k) h4
      _ = (encF u').take k := by simp only [List.take_take, Nat.min_eq_left hk]
  · obtain ⟨heq,-⟩ := step_plain_unique q s a a' u u' r r' h h'
      (zero_event_means_plain q s a k (by omega) hz)
      (zero_event_means_plain q s a' k (by omega) hz')
    rw [heq]

/-- Every symbol has at least five encoded bits. -/
theorem encF_five (s : Sym) : 5 ≤ (encF s).length := by
  cases s <;> simp [encF, enc]

/-- Semantic prefixes preserve the observed input length in both retained histories. -/
theorem semanticPrefix_lengths {q : SState} {word : List Sym}
    {input out events : List Bool} (h : SemanticPrefix q word input out events) :
    out.length = input.length ∧ events.length = input.length := by
  induction h with
  | cut q s rest a s' q' k hk step =>
    have he := step_encoding_length q s s' a q' step
    simp only [List.length_take, List.length_map, List.length_range,
      expectedEvents, he, Nat.min_eq_left hk, and_self]
  | next q s rest a s' q' input out events step tail ih =>
    have he := step_encoding_length q s s' a q' step
    simp only [List.length_append, expectedEvents, List.length_map, List.length_range,
      he, ih.1, ih.2, and_self]
  | terminal q k hk =>
    simp only [List.length_take, List.length_replicate, Nat.min_eq_left hk, and_self]

/-- Event-free semantic prefixes of one word with equal observed lengths have equal output.
Using lengths avoids imposing any uniqueness requirement on partial-step semantic states. -/
theorem semanticPrefix_zero_output_unique_length
    {q : SState} {word : List Sym} {input₁ input₂ out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : SemanticPrefix q word input₁ out₁ ev₁)
    (h₂ : SemanticPrefix q word input₂ out₂ ev₂)
    (hlen : input₁.length = input₂.length)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) :
    out₁ = out₂ := by
  induction h₁ generalizing input₂ out₂ ev₂ with
  | cut q s rest a u r k hk step =>
    cases h₂ with
    | cut _ _ _ a' u' r' k' hk' step' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      subst k'
      exact step_zero_output_unique q s a a' u u' r r' k step step' z₁ z₂
    | next _ _ _ a' u' r' input out events step' tail =>
      have hkfull : k = (encF s).length := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have hi0 : input.length = 0 := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have ho0 : out = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).1.trans hi0)
      have zhead : ∀ e ∈ expectedEvents (sig q) s a' k, e = false := by
        intro e he
        rw [hkfull] at he
        exact z₂ e (List.mem_append_left _ he)
      have he := step_zero_output_unique q s a a' u u' r r' k step step' z₁ zhead
      have hu' := step_encoding_length q s u' a' r' step'
      have hright : (encF u').take k = encF u' := by
        rw [hkfull, ← hu', List.take_length]
      rw [hright] at he
      simpa only [ho0, List.append_nil] using he
    | terminal _ k' hk' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      have hu : u = Sym.E := by
        have hh := step
        simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hh
        exact hh.1.symm
      subst u
      rw [he]
  | next q s rest a u r input out events step tail ih =>
    have zhead : ∀ e ∈ expectedEvents (sig q) s a (encF s).length, e = false :=
      fun e he => z₁ e (List.mem_append_left _ he)
    have ztail : ∀ e ∈ events, e = false := fun e he => z₁ e (List.mem_append_right _ he)
    cases h₂ with
    | cut _ _ _ a' u' r' k hk step' =>
      have hkfull : k = (encF s).length := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have hi0 : input.length = 0 := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have ho0 : out = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).1.trans hi0)
      have he := step_zero_output_unique q s a a' u u' r r' k step step'
        (by simpa only [hkfull] using zhead) z₂
      have hu := step_encoding_length q s u a r step
      have hleft : (encF u).take k = encF u := by
        rw [hkfull, ← hu, List.take_length]
      rw [hleft] at he
      simpa only [ho0, List.append_nil] using he
    | next _ _ _ a' u' r' input' out' events' step' tail' =>
      have zhead' : ∀ e ∈ expectedEvents (sig q) s a' (encF s).length, e = false :=
        fun e he => z₂ e (List.mem_append_left _ he)
      obtain ⟨hu,hr⟩ := step_plain_unique q s a a' u u' r r' step step'
        (zero_event_means_plain q s a _ (encF_five s) zhead)
        (zero_event_means_plain q s a' _ (encF_five s) zhead')
      subst u'
      subst r'
      have htlen : input.length = input'.length := by
        simpa only [List.length_append, Nat.add_left_cancel_iff] using hlen
      rw [ih tail' htlen ztail (fun e he => z₂ e (List.mem_append_right _ he))]
    | terminal _ k hk =>
      cases tail
  | terminal q k hk =>
    cases h₂ with
    | cut _ _ _ a' u' r' k' hk' step' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      have hu : u' = Sym.E := by
        have hh := step'
        simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hh
        exact hh.1.symm
      subst u'
      rw [he]
    | next _ _ _ _ _ _ _ _ _ _ tail' => cases tail'
    | terminal _ k' hk' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      rw [he]

/-- Same-input event-free semantic prefixes have identical complete output. -/
theorem semanticPrefix_zero_output_unique
    {q : SState} {word : List Sym} {input out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : SemanticPrefix q word input out₁ ev₁)
    (h₂ : SemanticPrefix q word input out₂ ev₂)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) : out₁ = out₂ :=
  semanticPrefix_zero_output_unique_length h₁ h₂ rfl z₁ z₂

/-- A step whose successor is still untaken cannot have emitted a semantic TAKE. -/
theorem step_plain_of_next_untaken
    (q : SState) (s : Sym) (a : Act) (u : Sym) (r : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (hr : r.taken.isSome = false) : semanticTake (sig q) s a = false := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;>
      simp_all [selectStep, selMark, semanticTake, sig, isTake] <;>
      rcases h with ⟨rfl,rfl⟩ <;> simp_all
  all_goals simp only [semanticTake, Bool.and_false]

/-- The event list of a semantic TAKE consists of a plain prefix and its one final event. -/
theorem semanticTakePrefix_plain {q : SState} {word : List Sym}
    {input out events : List Bool} (h : SemanticTakePrefix q word input out events) :
    ∃ plain, events = plain ++ [true] ∧ ∀ e ∈ plain, e = false := by
  induction h with
  | here q s rest a u r hk step ht =>
    refine ⟨[false,false,false,false], ?_, ?_⟩
    · simp only [expectedEvents, ht]
      rfl
    · intro e he
      simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using he
  | next q s rest a u r input out events step tail ih =>
    obtain ⟨plain,he,hplain⟩ := ih
    have hfalse := step_plain_of_next_untaken q s a u r step
        (Tile.Construction.Take.Sites.stp_untaken tail)
    refine ⟨expectedEvents (sig q) s a (encF s).length ++ plain, ?_, ?_⟩
    · rw [he, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i,hi,hie⟩ := List.mem_map.mp he
        simpa only [hfalse, Bool.and_false] using hie.symm
      · exact hplain e he

/-- Canonical installed TAKE recognition retains the unique final event and every plain prefix
event, including when several semantic presentations of the same word exist. -/
theorem canonicalTakePrefix_plain
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {W : Nat} {v : List Bool}
    {p : Nat} {s : Fin 4} {input out events : List Bool}
    (h : CanonicalTakePrefix code hcode W v p s input out events) :
    ∃ plain, events = plain ++ [true] ∧ ∀ e ∈ plain, e = false := by
  obtain ⟨dig,cb,probe,hfr,hw,hv,ht⟩ := h
  cases ht with
  | header input out events tail =>
    obtain ⟨plain,he,hplain⟩ := semanticTakePrefix_plain tail
    refine ⟨false :: plain, ?_, ?_⟩
    · rw [he]; rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact hplain e he

/-- The complete option path before an encoded semantic TAKE has only plain events. -/
theorem take_trace_events_false
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    (take : Tile.Construction.Prefix.Source.SelectStationRole) (hodd : take.odd = false)
    (htake : take.IsTake) (d : Fin 4) (hside : take.side =
        Tile.Construction.Seed.MacroSeedLane.sideIdx d)
    (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W take.word.bits p s) :
    ∃ events, EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd)
        namedTakeB
      3 (take.word.bits.take take.column.val) take.trace.writtenPrefix events take.trace.state ∧
      ∀ e ∈ events, e = false := by
  obtain ⟨events,hev⟩ := effectPath_of_outputPath namedTakeB take.trace.path
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd =
      Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) := by rw [hodd,hside]; rfl
  have hrow : take.trace.row ∈ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows := by
    rw [← hD]; exact take.trace.row_mem
  have hbit : take.word.bits[take.column.val]? = some take.trace.row.b := by
    rw [List.getElem?_eq_getElem take.column.isLt, take.trace.read_eq]
  have hk := Tile.Construction.Invariant.StationTake.take_source_keyed take.side take.odd
      take.trace.row.s
    take.trace.row.b take.trace.row.bp take.trace.row.t htake.2
  rw [hD] at hk
  have hp : EffectPath (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 (take.word.bits.take take.column.val) take.trace.writtenPrefix events take.trace.row.s := by
    rw [take.trace.source_eq, ← hD]; exact hev
  have ht := (canonical_current_iff_named code hcode d W take.word.bits p s hEnc
    take.column.val take.trace.row hrow hbit hk take.trace.writtenPrefix events hp).mpr htake.2
  obtain ⟨plain,hplain,hzero⟩ := canonicalTakePrefix_plain ht
  have he : events = plain := (List.append_inj' hplain rfl).1
  refine ⟨events,hev,?_⟩
  simpa only [he] using hzero

/-- The SELECT header preserves uniqueness of event-free body output. -/
theorem hsel_zero_output_unique
    {body : List Sym} {input out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : HselSemanticPrefix body input out₁ ev₁)
    (h₂ : HselSemanticPrefix body input out₂ ev₂)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) : out₁ = out₂ := by
  cases h₁ with
  | empty => cases h₂; rfl
  | header input₁ out₁' ev₁' tail₁ =>
    cases h₂ with
    | header input₂ out₂' ev₂' tail₂ =>
      congr 1
      exact semanticPrefix_zero_output_unique tail₁ tail₂
        (fun e he => z₁ e (List.mem_cons_of_mem false he))
        (fun e he => z₂ e (List.mem_cons_of_mem false he))

/-- Every pair of installed event-free prefixes of the same encoded SELECT word
has identical emitted output and final numeric control. -/
theorem even_eventfree_output_unique
    {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (side : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {input out₁ out₂ ev₁ ev₂ : List Bool} {t₁ t₂ : Nat}
    (hpre : input <+: v)
    (h₁ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out₁ ev₁ t₁)
    (h₂ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out₂ ev₂ t₂)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) :
    out₁ = out₂ ∧ t₁ = t₂ := by
  obtain ⟨_, dig, cb, probe, hfr, hw, hv⟩ := hEnc
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  let body := rowF cc (selInMarks (p,s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv, Tile.Construction.Select.Payload.rowWord, render_eq_rowF]
    rfl
  have hword : input <+: true :: (body ++ [Sym.E]).flatMap encF := by
    rw [← hv']; exact hpre
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (selInMarks (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hfact := prefixEffectFact_even side
  have hs₁ := hsel_prefix_effect (Tile.Construction.Family.Select.evenData side) (evenCode side) 3
      hfact
    body halpha hph hfin input out₁ ev₁ t₁ hword h₁
  have hs₂ := hsel_prefix_effect (Tile.Construction.Family.Select.evenData side) (evenCode side) 3
      hfact
    body halpha hph hfin input out₂ ev₂ t₂ hword h₂
  have hout := hsel_zero_output_unique hs₁ hs₂ z₁ z₂
  exact ⟨hout, Tile.Construction.Return.Take.outputPath_unique
    (Tile.Construction.Select.ExitTake.evenData_wf side) h₁.output h₂.output hout⟩

end Tile.Construction.Select.NoTakeOutput



end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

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

/-- The pristine counters have the native width. -/
theorem seedCB_widths (n : ℕ) :
    ∀ x ∈ Tile.Construction.Seed.MacroSeedWord.seedCB n, x.length =
        (Tile.Construction.Model.Scale.widths n).1 := by
  intro x hx
  simp only [Tile.Construction.Seed.MacroSeedWord.seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

/-- `Framed` does not read the digits. -/
theorem framed_seed (dig : Bool × Bool) :
    Tile.Construction.Select.Select.Framed
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) := by
  have h := Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  exact ⟨h.1, h.2.1, h.2.2⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Select.Tail
section

set_option autoImplicit false

namespace Tile.Construction.Select.Tail

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn WordVersion)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

section Generic

variable {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}

theorem colTrace_prefix (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    (colTrace exit c hc).writtenPrefix = exit.output.take c :=
  (Classical.choose_spec (col_exists exit c hc)).1

theorem colTrace_bp (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    (colTrace exit c hc).row.bp = exit.output[c]'(by rw [output_length]; exact hc) :=
  (Classical.choose_spec (col_exists exit c hc)).2.1

variable (hW : (cbpData side odd).WF)

include hW

end Generic

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

theorem sel_wf (sel : SourceSelection cert x u) :
    (cbpData sel.role.side sel.role.odd).WF := by
  rw [sel.even]
  exact Tile.Construction.Select.ExitTake.evenData_wf sel.role.side

theorem take_prefix (sel : SourceSelection cert x u) :
    sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] =
      sel.exit.output.take (sel.role.column.val + 1) := by
  obtain ⟨tl, htl⟩ := sel.exit_prefix
  have hlen : (sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp]).length =
      sel.role.column.val + 1 := by
    rw [List.length_append, sel.role.trace.path.length, List.length_take]
    simp only [List.length_singleton]
    have := sel.role.column.isLt
    omega
  rw [← htl, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

end Selection

end

end Tile.Construction.Select.Tail



end

-- source: Tile.Construction.Intake.ProspectiveWordCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveWordCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Actual claims at one receiver centre have the same complete context,
including in an omega history. -/
theorem claim_context_unique_any
    {history : SourceHistory code hcode hseed G} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {q₁ q₂ : history.NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code}
    (h₁ : (ancestry.registration q₁).source=.receiver c₁ .claim)
    (h₂ : (ancestry.registration q₂).source=.receiver c₂ .claim)
    (hr : c₁.receiver=c₂.receiver) : c₁=c₂ := by
  have n₁ := (ancestry.registration q₁).node_eq
  have n₂ := (ancestry.registration q₂).node_eq
  rw [h₁] at n₁
  rw [h₂] at n₂
  have p₁ := congrArg Prod.fst n₁
  have p₂ := congrArg Prod.fst n₂
  simp only [AuthSource.move,ReceiverRole.move] at p₁ p₂
  have hq : q₁=q₂ := Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position history
    (p₁.symm.trans ((Tile.Construction.Progress.CaseClaimNoEntry.centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  exact (AuthSource.receiver.inj h₂).1

end

end Tile.Construction.Intake.ProspectiveWordCoupling



end

-- source: Tile.Construction.Select.TakeUnique
section

set_option autoImplicit false

namespace Tile.Construction.Select.TakeUnique

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (render_eq_rowF)

open Tile.Construction.Take.PrimeRecognition (HselTakePrefix CanonicalTakePrefix)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- The local position of a semantic TAKE station: choice slot 8 of read zero. -/
theorem take_localPosition (r : SelectStationRole) (hodd : r.odd = false) (htake : r.IsTake) :
    r.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  have h8 := Tile.Construction.Take.Decode.take_slot r hodd htake
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      r.trace.row.s
    r.trace.row.t r.trace.row.b r.trace.row.bp htake.2
  have hget := Tile.Construction.Return.Take.slot_eight r.side r.odd r.trace.row.b r.trace.row.bp
      hodd hb
  have h : ((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind r.side false r.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    rw [h8]; exact hget
  rw [List.getElem?_eq_getElem r.slot.isLt] at h
  have h' := congrArg Prod.fst (Option.some.inj h)
  exact h'

end

end Tile.Construction.Select.TakeUnique



end

-- source: Tile.Construction.Select.StationSamePath
section

set_option autoImplicit false

namespace Tile.Construction.Select.StationSamePath

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Invariant.ParentPresent

open Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData CbpColumn)

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB effectPath_of_outputPath)

noncomputable section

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem mem_drop_of_getElem {α : Type} (l : List α) (i j : ℕ) (hj : j < l.length)
    (hij : i ≤ j) : l[j] ∈ l.drop i := by
  have h := List.getElem_mem (show j - i < (l.drop i).length by simp only [List.length_drop]; omega)
  rw [List.getElem_drop] at h
  convert h using 2
  omega

/-- A station's move is the entry at its slot of its own placed raw station. -/
theorem mem_placed_station (r : SelectStationRole) (i : ℕ) (hi : i ≤ r.slot.val) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryMoves.placed r.frame
      ((Tile.Construction.Intake.DeliveryMoves.stationRaw r.side r.odd r.word.bits.length
          r.column.val
        r.trace.row).drop i) := by
  have hlen : r.slot.val < (Tile.Construction.Intake.DeliveryMoves.placed r.frame
      (Tile.Construction.Intake.DeliveryMoves.stationRaw r.side r.odd r.word.bits.length
          r.column.val
        r.trace.row)).length := by
    simp only [Tile.Construction.Intake.DeliveryMoves.placed,
        Tile.Construction.Intake.DeliveryMoves.stationRaw, List.length_map]
    exact r.slot.isLt
  have h := mem_drop_of_getElem _ i r.slot.val hlen hi
  have e : Tile.Construction.Intake.DeliveryMoves.placed r.frame
      ((Tile.Construction.Intake.DeliveryMoves.stationRaw r.side r.odd r.word.bits.length
          r.column.val
        r.trace.row).drop i) = (Tile.Construction.Intake.DeliveryMoves.placed r.frame
      (Tile.Construction.Intake.DeliveryMoves.stationRaw r.side r.odd r.word.bits.length
          r.column.val
        r.trace.row)).drop i := by
    unfold Tile.Construction.Intake.DeliveryMoves.placed; simp [List.map_drop]
  rw [e]
  convert h using 1
  simp only [Tile.Construction.Intake.DeliveryMoves.placed,
      Tile.Construction.Intake.DeliveryMoves.stationRaw, List.getElem_map]
  rfl

theorem station_script (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) :
    r.word = sel.role.word ∧ r.side = sel.role.side ∧ r.odd = false ∧
      r.frame = sel.role.frame := by
  obtain ⟨cdA, ctxA, idxA, -, hcdA, hwordA, hsideA, hoddA, hframeA⟩ :=
    select_station_ancestor cert.ancestry o r c hreg
  obtain ⟨claimA, -, hclaimA⟩ :=
    claim_ancestor cert.ancestry cdA ctxA (.cd idxA) hcdA trivial
  obtain ⟨cdP, ctxP, idxP, -, hcdP, hwordP, hsideP, -, hframeP⟩ :=
    select_station_ancestor cert.ancestry sel.take sel.role sel.choice sel.take_reg
  obtain ⟨claimP, -, hclaimP⟩ :=
    claim_ancestor cert.ancestry cdP ctxP (.cd idxP) hcdP trivial
  have hsenderP : sel.role.word.sender = x := by
    rw [sel.word_eq]; exact sel.receiver_eq
  have hrA : ctxA.receiver = x := by
    calc ctxA.receiver = ctxA.selectWord.sender := rfl
      _ = r.word.sender := (congrArg WordVersion.sender hwordA).symm
      _ = x := hsender
  have hrP : ctxP.receiver = x := by
    calc ctxP.receiver = ctxP.selectWord.sender := rfl
      _ = sel.role.word.sender := (congrArg WordVersion.sender hwordP).symm
      _ = x := hsenderP
  have hctx : ctxA = ctxP :=
    Tile.Construction.Intake.ProspectiveWordCoupling.claim_context_unique_any cert.ancestry hclaimA
        hclaimP
      (hrA.trans hrP.symm)
  subst hctx
  exact ⟨hwordA.trans hwordP.symm, hsideA.trans hsideP.symm, hoddA,
    hframeA.trans hframeP.symm⟩

/-- The local position of an even read-zero station at slot 8. -/
theorem slot8_localPosition (r : SelectStationRole) (hodd : r.odd = false)
    (hb : r.trace.row.b = false) (h8 : r.slot.val = 8) :
    r.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  have hget := Tile.Construction.Return.Take.slot_eight r.side r.odd r.trace.row.b r.trace.row.bp
      hodd hb
  have h : ((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind r.side false r.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    rw [h8]; exact hget
  rw [List.getElem?_eq_getElem r.slot.isLt] at h
  have h' := congrArg Prod.fst (Option.some.inj h)
  exact h'

theorem take_read_zero {cert : LineageCertificate code hcode hseed G alpha}
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
        sel.role.trace.row.b = false := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _
      sel.is_take.2
  exact hb

/-- **A station of the TAKE column at slot `≥ 8` has the TAKE's row and written prefix.** -/
theorem take_column_row (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hcol : r.column.val = sel.role.column.val) (h8 : 8 ≤ r.slot.val) :
    r.trace.row = sel.role.trace.row ∧
      r.trace.writtenPrefix = sel.role.trace.writtenPrefix := by
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  have hb : r.trace.row.b = false :=
    (Tile.Construction.Select.Trace.read_eq_of hw hcol).trans (take_read_zero sel)
  obtain ⟨a8, r'', c'', -, hreg8, hcol8, hslot8, hw8, hs8, ho8, hf8, hwp8, hrow8⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace cert.ancestry o r c hreg 8 h8
  have hrow'' : r''.trace.row = r.trace.row := hrow8 hodd hb le_rfl
  have ho'' : r''.odd = false := ho8.trans hodd
  have hb'' : r''.trace.row.b = false := by rw [hrow'']; exact hb
  have hloc : r''.station.localPosition = sel.role.station.localPosition := by
    rw [slot8_localPosition r'' ho'' hb'' hslot8,
      Tile.Construction.Select.TakeUnique.take_localPosition sel.role sel.even sel.is_take]
  have hlen : r''.word.bits.length = sel.role.word.bits.length := by rw [hw8, hw]
  have hpos : r''.position = sel.role.position := by
    unfold SelectStationRole.position SelectStationRole.localPosition
    rw [hf8.trans hf, hloc, hs8.trans hs, ho'', sel.even, hcol8.trans hcol, hlen]
  have nA := (cert.ancestry.registration a8).node_eq
  have nP := (cert.ancestry.registration sel.take).node_eq
  rw [hreg8] at nA
  rw [sel.take_reg] at nP
  have pA := congrArg Prod.fst nA
  have pP := congrArg Prod.fst nP
  change r''.position = _ at pA
  change sel.role.position = _ at pP
  have ho := Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position cert.history
    (pA.symm.trans (hpos.trans pP))
  subst ho
  rw [sel.take_reg] at hreg8
  cases hreg8
  exact ⟨hrow''.symm, hwp8.symm⟩

/-- **Same-path identity at the TAKE column.** -/
theorem take_column_mem_takeRest (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hcol : r.column.val = sel.role.column.val) (hslot : sel.role.slot.val < r.slot.val) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryMoves.takeRest sel := by
  have h8sel := Tile.Construction.Take.Decode.take_slot sel.role sel.even sel.is_take
  obtain ⟨hrow, -⟩ := take_column_row cert sel hreg hsender hcol (by omega)
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  have hod : r.odd = sel.role.odd := hodd.trans sel.even.symm
  have hlen : r.word.bits.length = sel.role.word.bits.length := by rw [hw]
  have h := mem_placed_station r (sel.role.slot.val + 1) hslot
  rw [hrow, hcol, hlen, hf, hs, hod] at h
  exact h

/-- **Same-path identity at a later column.** -/
theorem later_column_mem (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hcol : sel.role.column.val < r.column.val) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryMoves.laterStations sel := by
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  -- the TAKE prefix is a prefix of the station's written prefix
  obtain ⟨anc, r', c', -, hreg', hcol', hlast', hw', hs', ho', hf', hpre'⟩ :=
    Tile.Construction.Select.Trace.column_ancestor_trace cert.ancestry o r c hreg
        sel.role.column.val hcol
  have hsender' : r'.word.sender = x := by rw [hw']; exact hsender
  have hb' : r'.trace.row.b = false :=
    (Tile.Construction.Select.Trace.read_eq_of (hw'.trans hw) hcol').trans (take_read_zero sel)
  have h8' : 8 ≤ r'.slot.val := by
    have hget := Tile.Construction.Return.Take.slot_eight r'.side r'.odd r'.trace.row.b
        r'.trace.row.bp
      (ho'.trans hodd) hb'
    have := (List.getElem?_eq_some_iff.mp hget).1
    omega
  obtain ⟨hrow', hwp'⟩ := take_column_row cert sel hreg' hsender' hcol' h8'
  have hT : sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] <+:
      r.trace.writtenPrefix := by
    rw [← hrow', ← hwp']; exact hpre'
  -- transport the station to the TAKE's word, side, parity and frame
  obtain ⟨w, sd, od, col, tr, sl, fr, fe⟩ := r
  simp only at hw hs hodd hf hcol hT ⊢
  subst hw
  subst hs
  have hod : od = sel.role.odd := hodd.trans sel.even.symm
  subst hod
  subst hf
  have hrow := later_row_eq cert sel col tr hcol hT
  unfold Tile.Construction.Intake.DeliveryMoves.laterStations
  refine List.mem_flatMap.mpr ⟨col, List.mem_filter.mpr
      ⟨List.mem_finRange col, by simpa using hcol⟩, ?_⟩
  have hm := mem_placed_station ⟨sel.role.word, sel.role.side, sel.role.odd, col, tr, sl,
    sel.role.frame, fe⟩ 0 (Nat.zero_le _)
  simp only [List.drop_zero] at hm
  rw [hrow] at hm
  exact hm

/-- **Same-path identity for SELECT stations after the TAKE.** -/
theorem post_take_mem_continuation (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hpost : sel.role.column.val < r.column.val ∨
      (r.column.val = sel.role.column.val ∧ sel.role.slot.val < r.slot.val)) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryMoves.selectContinuation sel := by
  unfold Tile.Construction.Intake.DeliveryMoves.selectContinuation
  simp only [List.mem_append]
  rcases hpost with h | ⟨h1, h2⟩
  · exact Or.inl (Or.inl (Or.inr (later_column_mem cert sel hreg hsender h)))
  · exact Or.inl (Or.inl (Or.inl (take_column_mem_takeRest cert sel hreg hsender h1 h2)))

end

end Tile.Construction.Select.StationSamePath



end

-- source: Tile.Construction.Select.ContinuationConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Select.ContinuationConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

open Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.BtermLiftJ (Pt sh tailC segC headPiece segsC bodyM)

open Tile.Construction.Passes.Cbp.GridNodup (Bits X fam LevelData)

open Tile.Construction.Passes.Lift.Lift1J (P3)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
      {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

/-- Every selected station still reads its original source-word bit. -/
theorem selectedRows_b (sel : SourceSelection cert x u)
    (c : Fin sel.role.word.bits.length) :
    (selectedRows sel c).b = sel.role.word.bits[c.val]'c.isLt := by
  unfold selectedRows
  split_ifs with hc
  · have heq : c = sel.role.column := Fin.ext hc
    subst c
    exact sel.role.trace.read_eq
  · exact (Tile.Construction.Select.Tail.colTrace sel.exit c.val c.isLt).read_eq

/-- Every actual continuation move belongs to the placed original full row. -/
theorem continuation_subset (sel : SourceSelection cert x u) :
    ∀ m ∈ selectContinuation sel,
      m ∈ placed sel.role.frame (fullRow (selectedRows sel) sel.exit) := by
  have station_mem (c : Fin sel.role.word.bits.length)
      (m : Tile.Construction.Intake.DeliveryLinks.Move)
      (hm : m ∈ placed sel.role.frame
        (stationRaw sel.role.side sel.role.odd sel.role.word.bits.length c.val
            (selectedRows sel c))) :
      m ∈ placed sel.role.frame (fullRow (selectedRows sel) sel.exit) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    apply List.mem_map.mpr
    refine ⟨a,List.mem_append_left _ ?_,rfl⟩
    exact List.mem_flatMap.mpr ⟨c,List.mem_finRange c,ha⟩
  intro m hm
  have hm' : m ∈ takeRest sel ∨ m ∈ laterStations sel ∨
      m ∈ placed sel.role.frame sel.exit.extraMoves ∨
      m ∈ placed sel.role.frame sel.exit.returnMoves := by
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hm' with ht | hl | he | hr
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    apply station_mem sel.role.column
    apply List.mem_map.mpr
    refine ⟨a,?_,rfl⟩
    simpa only [selectedRows,if_pos rfl,if_true] using List.mem_of_mem_drop ha
  · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hl
    have hlt : sel.role.column.val < c.val := of_decide_eq_true (List.mem_filter.mp hc).2
    apply station_mem c
    simpa only [selectedRows,if_neg (by omega : ¬ c.val = sel.role.column.val)] using hm
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    apply List.mem_map.mpr
    exact ⟨a,List.mem_append_right _ (List.mem_append_left _ ha),rfl⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    apply List.mem_map.mpr
    exact ⟨a,List.mem_append_right _ (List.mem_append_right _ ha),rfl⟩

end

end Tile.Construction.Select.ContinuationConsistent



end

-- source: Tile.Construction.Select.StationSite
section

set_option autoImplicit false

namespace Tile.Construction.Select.StationSite

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Invariant.ParentPresent

open Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData CbpColumn)

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB effectPath_of_outputPath)

open Tile.Construction.Select.StationSamePath

open Tile.Construction.Select.ContinuationConsistent (fullRow selectedRows)

noncomputable section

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

section Selection

variable {cert : LineageCertificate code hcode hseed G alpha}
  {x : Position 2} {u : TileType 2 (GluePort code.Label)}

theorem sel_encodes (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      sel.role.word.bits sel.p sel.s :=
  ⟨sel.hp, sel.dig, Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length,
    Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length,
    Tile.Construction.Transport.SenderPrime.framed_seed sel.dig,
        Tile.Construction.Transport.SenderPrime.seedCB_widths code.tiles.length,
    sel.input⟩

theorem take_wp_eq (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    sel.role.trace.writtenPrefix = sel.exit.output.take sel.role.column.val := by
  have hp := congrArg (List.take sel.role.column.val)
      (Tile.Construction.Select.Tail.take_prefix sel)
  have hlen := Tile.Construction.Select.Trace.writtenPrefix_length sel.role
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.take_take, Nat.min_eq_left (by omega)] at hp
  exact hp

theorem take_events_false (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x
    u) :
    ∃ E, EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB 3
      (sel.role.word.bits.take sel.role.column.val) sel.role.trace.writtenPrefix E
      sel.role.trace.state ∧ ∀ e ∈ E, e = false := by
  obtain ⟨d, hd⟩ : ∃ d : Fin 4, Tile.Construction.Seed.MacroSeedLane.sideIdx d = sel.role.side :=
    (Finite.surjective_of_injective
        Tile.Construction.Invariant.FirstDecodeChronology.sideIdx_injective) sel.role.side
  exact Tile.Construction.Select.NoTakeOutput.take_trace_events_false sel.role sel.even sel.is_take
      d hd.symm
    _ sel.p sel.s (sel_encodes sel)

/-- **The canonical path before the TAKE column is event-free.** Its prefix up to a column
`j` before the TAKE writes the exit output, and the next row is keyed, plain and writes
the exit output's bit `j`. -/
theorem canonical_prefix (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (j : Nat) (hj : j < sel.role.column.val) :
    ∃ (e₀ : List Bool) (t : Nat) (ρ : Tile.Construction.Select.Select.Row),
      EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB 3 (sel.role.word.bits.take j)
        (sel.exit.output.take j) e₀ t ∧ (∀ e ∈ e₀, e = false) ∧
      ρ ∈ (cbpData sel.role.side sel.role.odd).rows ∧ ρ.s = t ∧
      sel.role.word.bits[j]? = some ρ.b ∧ 4 ≤ (cbpData sel.role.side sel.role.odd).keyOf t ∧
      sel.exit.output[j]? = some ρ.bp ∧ namedTakeB t ρ.b ρ.bp ρ.t = false := by
  obtain ⟨E, hE, hz⟩ := take_events_false sel
  have hk := sel.role.column.isLt
  rw [Tile.Construction.Select.Tail.take_split _ j _ hj (le_of_lt hk)] at hE
  obtain ⟨t, o₁, o₂, e₁, e₂, ho, he, Q₁, Q₂⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split _ _ _ _ _ _ hE
  cases Q₂ with
  | cons _ _ _ out2 ev2 _ ρ hρ hs hb hkey _ =>
    have hl₁ := Q₁.lengths.1
    rw [List.length_take, Nat.min_eq_left (by omega)] at hl₁
    have hwp := take_wp_eq sel
    have ho₁ : o₁ = sel.exit.output.take j := by
      have h1 : (o₁ ++ ρ.bp :: out2).take j = o₁ := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have h2 : sel.role.trace.writtenPrefix.take j = sel.exit.output.take j := by
        rw [hwp, List.take_take, Nat.min_eq_left (by omega)]
      rw [← h1, ← ho, h2]
    have hbp : sel.exit.output[j]? = some ρ.bp := by
      have h1 : sel.role.trace.writtenPrefix[j]? = some ρ.bp := by
        rw [ho, List.getElem?_append_right (by omega), hl₁, Nat.sub_self]; rfl
      rw [hwp, List.getElem?_take_of_lt hj] at h1
      exact h1
    refine ⟨e₁, t, ρ, by rw [← ho₁]; exact Q₁,
      fun e he' => hz e (by rw [he]; exact List.mem_append_left _ he'), hρ, hs, ?_, hkey, hbp, ?_⟩
    · rw [hb]; exact List.getElem?_eq_getElem _
    · have h := hz _ (by rw [he]; exact List.mem_append_right _ List.mem_cons_self)
      rw [hb]; exact h

/-- **A plain row before the TAKE column is the selected row.** -/
theorem eventfree_row (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (col : Fin sel.role.word.bits.length) (hj : col.val < sel.role.column.val)
    (tr : Tile.Construction.Prefix.Source.SelectColumn sel.role.side sel.role.odd sel.role.word.bits
        col)
    (hwp : tr.writtenPrefix = sel.exit.output.take col.val)
    (hev : namedTakeB tr.row.s tr.row.b tr.row.bp tr.row.t = false) :
    tr.row = (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row := by
  have hW := Tile.Construction.Select.Tail.sel_wf sel
  have hD := Tile.Construction.Return.Take.cbpData_even (side := sel.role.side) sel.even
  obtain ⟨e₀, t, ρ, Q₁, hz, hρ, hs, hb, hkey, hbp, hρev⟩ := canonical_prefix sel col.val hj
  obtain ⟨e, h₁⟩ := effectPath_of_outputPath namedTakeB tr.path
  rw [hwp] at h₁
  obtain ⟨he, hst⟩ := Tile.Construction.Select.NoTakeOutput.effectPath_unique hW namedTakeB h₁ Q₁
      rfl
  have hbv : ρ.b = sel.role.word.bits[col.val]'col.isLt := by
    rw [List.getElem?_eq_getElem col.isLt] at hb
    exact (Option.some.inj hb).symm
  have hk₁ : 4 ≤ (cbpData sel.role.side sel.role.odd).keyOf tr.state := by rw [hst]; exact hkey
  have s₁ : EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB tr.state
      [sel.role.word.bits[col.val]'col.isLt] [tr.row.bp]
      [namedTakeB tr.state (sel.role.word.bits[col.val]'col.isLt) tr.row.bp tr.row.t] tr.row.t :=
    .cons _ _ [] [] [] _ tr.row tr.row_mem tr.source_eq tr.read_eq hk₁ (.nil _)
  have s₂ : EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB t
      [sel.role.word.bits[col.val]'col.isLt] [ρ.bp]
      [namedTakeB t (sel.role.word.bits[col.val]'col.isLt) ρ.bp ρ.t] ρ.t :=
    .cons _ _ [] [] [] _ ρ hρ hs hbv hkey (.nil _)
  have g₁ := h₁.append s₁
  have g₂ := Q₁.append s₂
  rw [← List.take_succ_eq_append_getElem col.isLt, hD] at g₁ g₂
  have hev₁ : namedTakeB tr.state (sel.role.word.bits[col.val]'col.isLt) tr.row.bp tr.row.t =
      false := by
    rw [← tr.source_eq, ← tr.read_eq]; exact hev
  have hev₂ : namedTakeB t (sel.role.word.bits[col.val]'col.isLt) ρ.bp ρ.t = false := by
    rw [← hbv]; exact hρev
  have z₁ : ∀ y ∈ e ++ [namedTakeB tr.state (sel.role.word.bits[col.val]'col.isLt)
      tr.row.bp tr.row.t], y = false := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · rw [he] at hy; exact hz y hy
    · rw [List.mem_singleton.mp hy]; exact hev₁
  have z₂ : ∀ y ∈ e₀ ++ [namedTakeB t (sel.role.word.bits[col.val]'col.isLt) ρ.bp ρ.t],
      y = false := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hz y hy
    · rw [List.mem_singleton.mp hy]; exact hev₂
  obtain ⟨hout, -⟩ := Tile.Construction.Select.NoTakeOutput.even_eventfree_output_unique hcode
      sel.role.side _
    _ sel.p sel.s (sel_encodes sel) (List.take_prefix _ _) g₁ g₂ z₁ z₂
  have hbpe : tr.row.bp = ρ.bp := List.singleton_inj.mp (List.append_cancel_left hout)
  have hct_st : (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).state = t :=
    Tile.Construction.Return.Take.outputPath_unique hW
        (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).path
      Q₁.output (Tile.Construction.Select.Tail.colTrace_prefix sel.exit col.val col.isLt)
  have hct_bp : (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row.bp =
      ρ.bp := by
    have h := Tile.Construction.Select.Tail.colTrace_bp sel.exit col.val col.isLt
    rw [List.getElem?_eq_getElem (by rw [Tile.Construction.Select.Tail.output_length]; exact
                                        col.isLt)] at hbp
    rw [h]; exact Option.some.inj hbp
  exact Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop
    (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row tr.row
    (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row_mem tr.row_mem
    (by rw [tr.source_eq, (Tile.Construction.Select.Tail.colTrace sel.exit col.val
        col.isLt).source_eq,
      hct_st, hst])
    (by rw [tr.read_eq, (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).read_eq])
    (hbpe.trans hct_bp.symm)

/-- The same statement for a station of the TAKE's word, side and parity. -/
theorem eventfree_station (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (r : SelectStationRole) (hw : r.word = sel.role.word) (hs : r.side = sel.role.side)
    (hodd : r.odd = false) (hj : r.column.val < sel.role.column.val)
    (hwp : r.trace.writtenPrefix = sel.exit.output.take r.column.val)
    (hev : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t = false)
    (hcl : r.column.val < sel.role.word.bits.length) :
    r.trace.row = (Tile.Construction.Select.Tail.colTrace sel.exit r.column.val hcl).row := by
  obtain ⟨w, sd, od, col, tr, sl, fr, fe⟩ := r
  simp only at hw hs hodd hj hwp hev hcl ⊢
  subst hw
  subst hs
  have hod : od = sel.role.odd := hodd.trans sel.even.symm
  subst hod
  exact eventfree_row sel col hj tr hwp hev

end Selection

/-- **A semantic TAKE row at slot `≥ 8` is at the TAKE column.** -/
theorem take_row_column (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) (h8 : 8 ≤ r.slot.val)
    (ht : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t = true) :
    r.column.val = sel.role.column.val := by
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _
      ht
  obtain ⟨a8, r'', c'', -, hreg8, hcol8, hslot8, hw8, -, ho8, -, -, hrow8⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace cert.ancestry o r c hreg 8 h8
  have hrow'' : r''.trace.row = r.trace.row := hrow8 hodd hb le_rfl
  have ho'' : r''.odd = false := ho8.trans hodd
  have hb'' : r''.trace.row.b = false := by rw [hrow'']; exact hb
  have htake : r''.IsTake := by
    refine ⟨?_, ?_⟩
    · have h := Tile.Construction.Return.Take.slot_eight r''.side r''.odd r''.trace.row.b
        r''.trace.row.bp
        ho'' hb''
      rw [← hslot8] at h
      rw [List.get_eq_getElem, (List.getElem_eq_iff r''.slot.isLt).mpr h]
    · rw [hrow'']; exact ht
  have hsender'' : r''.word.sender = x := by rw [hw8]; exact hsender
  obtain ⟨hr, -⟩ := Tile.Construction.Select.TakeUnique.take_role_eq cert sel hreg8 htake ho''
      hsender''
  subst hr
  exact hcol8.symm

/-- **Every station up to the TAKE column writes the selected exit output.** -/
theorem pre_wp (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    ∀ (j : Nat), j ≤ sel.role.column.val →
    ∀ {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef},
    (cert.ancestry.registration o).source = .selectStation r c → r.word.sender = x →
    r.column.val = j → r.trace.writtenPrefix = sel.exit.output.take j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj o r c hreg hsender hcol
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  have hlen : r.trace.writtenPrefix.length = j := by
    rw [Tile.Construction.Select.Trace.writtenPrefix_length, hcol]
  have hout_len : j < sel.exit.output.length := by
    rw [Tile.Construction.Select.Tail.output_length]; have := sel.role.column.isLt; omega
  apply List.ext_getElem?
  intro i
  by_cases hi : i < j
  · obtain ⟨anc, r', c', -, hreg', hcol', hlast', hw', hs', ho', hf', hpre'⟩ :=
      Tile.Construction.Select.Trace.column_ancestor_trace cert.ancestry o r c hreg i (by omega)
    have hsender' : r'.word.sender = x := by rw [hw']; exact hsender
    have hwp' := ih i (by omega) (by omega) hreg' hsender' hcol'
    have hentry := Tile.Construction.Select.Trace.written_of_column_ancestor hpre'
    rw [hcol'] at hentry
    rw [hentry, List.getElem?_take_of_lt hi]
    have hev : namedTakeB r'.trace.row.s r'.trace.row.b r'.trace.row.bp r'.trace.row.t = false := by
      cases ht : namedTakeB r'.trace.row.s r'.trace.row.b r'.trace.row.bp r'.trace.row.t with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _
            _ _ ht
        have h8 : 8 ≤ r'.slot.val := by
          have hget := Tile.Construction.Return.Take.slot_eight r'.side r'.odd r'.trace.row.b
              r'.trace.row.bp
            (ho'.trans hodd) hb
          have := (List.getElem?_eq_some_iff.mp hget).1
          omega
        have := take_row_column cert sel hreg' hsender' h8 ht
        omega
    have hcl' : r'.column.val < sel.role.word.bits.length := by
      have := sel.role.column.isLt; omega
    have hrow := eventfree_station sel r' (hw'.trans hw) (hs'.trans hs) (ho'.trans hodd)
      (by omega) (by rw [hcol']; exact hwp') hev hcl'
    rw [hrow, Tile.Construction.Select.Tail.colTrace_bp]
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [hcol']
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- An alias row before the choice slot of a read-zero row: same position and full tile as the
entry of the same slot in any row of the same source state. -/
theorem alias_mem (r : SelectStationRole) (hodd : r.odd = false)
    (R : Tile.Construction.Select.Select.Row)
    (hb : R.b = r.trace.row.b) (hs : r.trace.row.s = R.s)
    (hb0 : r.trace.row.b = false) (h8 : r.slot.val < 8) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryMoves.placed r.frame
      (Tile.Construction.Intake.DeliveryMoves.stationRaw r.side r.odd r.word.bits.length
          r.column.val R) := by
  have hD : cbpData r.side r.odd = Tile.Construction.Family.Select.evenData r.side :=
    Tile.Construction.Return.Take.cbpData_even hodd
  have hRb : R.b = false := hb.trans hb0
  have hlen : 8 < ((cbpData r.side r.odd).slots R.b R.bp).length :=
    (List.getElem?_eq_some_iff.mp (Tile.Construction.Return.Take.slot_eight r.side r.odd R.b R.bp
        hodd hRb)).1
  have hx : ((Tile.Construction.Family.Select.evenData r.side).slots false
      r.trace.row.bp)[r.slot.val]? =
      some r.station.sourceSlot := by
    have h : ((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]? =
        some r.station.sourceSlot := List.getElem?_eq_getElem r.slot.isLt
    simpa only [hD, hb0] using h
  have hlen' : 8 < ((Tile.Construction.Family.Select.evenData r.side).slots false R.bp).length := by
    simpa only [hD, hRb] using hlen
  obtain ⟨x', hx'⟩ : ∃ x', ((Tile.Construction.Family.Select.evenData r.side).slots false
      R.bp)[r.slot.val]? = some x' :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨hxx, htile⟩ := Tile.Construction.Select.PrefixGeometry.preSA_symbolic r.side r.trace.row R
      hs
    r.slot.val h8 _ _ hx hx'
  have hmem : x' ∈ (cbpData r.side r.odd).slots R.b R.bp := by
    rw [hD, hRb]; exact List.mem_of_getElem? hx'
  unfold Tile.Construction.Intake.DeliveryMoves.placed
      Tile.Construction.Intake.DeliveryMoves.stationRaw
  refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨x', hmem, rfl⟩, ?_⟩
  apply Prod.ext
  · show r.frame.place (Position.translate
        (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd
            r.word.bits.length r.column.val)
        x'.1) =
      r.frame.place (Position.translate
        (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd
            r.word.bits.length r.column.val)
        r.station.sourceSlot.1)
    rw [hxx]
  · show Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      r.side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell r.side (r.odd,l))
          ((cbpData r.side r.odd).tile
            x'.2.1 R)) =
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex r.side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell r.side (r.odd,l))
          ((cbpData r.side r.odd).tile r.station.sourceSlot.2.1 r.trace.row))
    rw [hD, htile]

/-- **An old station before the TAKE is a move of the original full SELECT row.** -/
theorem pre_take_station_mem (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (hpre : r.column.val < sel.role.column.val ∨
      (r.column.val = sel.role.column.val ∧ r.slot.val ≤ 8)) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryMoves.placed sel.role.frame
      (fullRow (selectedRows sel) sel.exit) := by
  obtain ⟨hw, hs, hodd, hf⟩ := station_script cert sel hreg hsender
  have hW := Tile.Construction.Select.Tail.sel_wf sel
  have hod : r.odd = sel.role.odd := hodd.trans sel.even.symm
  have hlenw : r.word.bits.length = sel.role.word.bits.length := by rw [hw]
  have hle : r.column.val ≤ sel.role.column.val := by omega
  have hwp := pre_wp cert sel r.column.val hle hreg hsender rfl
  have hcl : r.column.val < sel.role.word.bits.length := by rw [← hlenw]; exact r.column.isLt
  let C : Fin sel.role.word.bits.length := ⟨r.column.val, hcl⟩
  -- the actual path in the TAKE's table and word
  have hI : r.word.bits.take r.column.val = sel.role.word.bits.take r.column.val := by
    have e := hw
    generalize r.column.val = n
    rw [e]
  have p₁ : OutputPath (cbpData sel.role.side sel.role.odd) 3
      (sel.role.word.bits.take r.column.val) (sel.exit.output.take r.column.val)
      r.trace.state := by
    have hDD : cbpData r.side r.odd = cbpData sel.role.side sel.role.odd := by rw [hs, hod]
    have h := r.trace.path
    rw [hI, hwp, hDD] at h
    exact h
  have hstate : r.trace.row.s = (selectedRows sel C).s := by
    rw [r.trace.source_eq]
    unfold selectedRows
    split_ifs with hk
    · rw [sel.role.trace.source_eq]
      have p₂ := sel.role.trace.path
      rw [take_wp_eq sel, ← hk] at p₂
      exact Tile.Construction.Return.Take.outputPath_unique hW p₁ p₂ rfl
    · rw [(Tile.Construction.Select.Tail.colTrace sel.exit C.val C.isLt).source_eq]
      exact Tile.Construction.Return.Take.outputPath_unique hW p₁
        (Tile.Construction.Select.Tail.colTrace sel.exit C.val C.isLt).path
        (Tile.Construction.Select.Tail.colTrace_prefix sel.exit C.val C.isLt).symm
  have hbr : (selectedRows sel C).b = r.trace.row.b := by
    rw [Tile.Construction.Select.ContinuationConsistent.selectedRows_b]
    have h := Tile.Construction.Select.Trace.read_at (r := r) (congrArg WordVersion.bits hw) rfl
    rw [List.getElem?_eq_getElem hcl] at h
    exact Option.some.inj h
  have hcases : r.trace.row = selectedRows sel C ∨
      (r.trace.row.b = false ∧ r.slot.val < 8) := by
    by_cases h8 : 8 ≤ r.slot.val
    · left
      by_cases hk : r.column.val = sel.role.column.val
      · obtain ⟨hrow, -⟩ := take_column_row cert sel hreg hsender hk h8
        simp only [selectedRows, C, if_pos hk]
        exact hrow
      · have hlt : r.column.val < sel.role.column.val := by omega
        have hev : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t = false := by
          cases ht : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t with
          | false => rfl
          | true => exact absurd (take_row_column cert sel hreg hsender h8 ht) hk
        simp only [selectedRows, C, if_neg hk]
        exact eventfree_station sel r hw hs hodd hlt hwp hev hcl
    · by_cases hb : r.trace.row.b = false
      · exact Or.inr ⟨hb, by omega⟩
      · left
        have hev : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t = false := by
          cases ht : namedTakeB r.trace.row.s r.trace.row.b r.trace.row.bp r.trace.row.t with
          | false => rfl
          | true =>
            obtain ⟨-, -, -, -, hb', -, -⟩ :=
                Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _ ht
            exact absurd hb' hb
        by_cases hk : r.column.val = sel.role.column.val
        · exfalso
          exact hb ((Tile.Construction.Select.Trace.read_eq_of hw hk).trans (take_read_zero sel))
        · have hlt : r.column.val < sel.role.column.val := by omega
          simp only [selectedRows, C, if_neg hk]
          exact eventfree_station sel r hw hs hodd hlt hwp hev hcl
  have hst : (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryMoves.placed sel.role.frame
      (Tile.Construction.Intake.DeliveryMoves.stationRaw sel.role.side sel.role.odd
          sel.role.word.bits.length
        r.column.val (selectedRows sel C)) := by
    have e : Tile.Construction.Intake.DeliveryMoves.stationRaw sel.role.side sel.role.odd
        r.word.bits.length
        r.column.val (selectedRows sel C) = Tile.Construction.Intake.DeliveryMoves.stationRaw
            sel.role.side
        sel.role.odd sel.role.word.bits.length r.column.val (selectedRows sel C) :=
      congrArg (fun L => Tile.Construction.Intake.DeliveryMoves.stationRaw sel.role.side
          sel.role.odd L
        r.column.val (selectedRows sel C)) hlenw
    rcases hcases with h | ⟨hb0, h8⟩
    · have hm := mem_placed_station r 0 (Nat.zero_le _)
      rw [List.drop_zero, h, hf, hs, hod, e] at hm
      exact hm
    · have hm := alias_mem r hodd (selectedRows sel C) hbr hstate hb0 h8
      rw [hf, hs, hod, e] at hm
      exact hm
  obtain ⟨a, ha, heq⟩ := List.mem_map.mp hst
  exact List.mem_map.mpr ⟨a, List.mem_append_left _
    (List.mem_flatMap.mpr ⟨C, List.mem_finRange C, ha⟩), heq⟩

theorem fullRow_mem_chain {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
    {m : Tile.Construction.Intake.DeliveryLinks.Move}
    (hm : m ∈ Tile.Construction.Intake.DeliveryMoves.placed sel.role.frame
        (fullRow (selectedRows sel) sel.exit)) :
    m ∈ chain sel bay := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  have h0 : (0 : Nat) < sel.root.content.n + 11 := by omega
  have h0' : (0 : Nat) < sel.root.content.n + 2 := by omega
  have hq' : (Position.translate (Tile.Construction.Select.Select.pos 0 (17 * ((0 : Nat) : Int))
        (7 * (((0 : Nat) - (sel.root.content.n + 2) : Nat) : Int))) q.1, q.2) ∈
      Tile.Construction.Select.TrunkConsistent.deliveryLevelMoves sel bay ⟨0, by omega⟩ := by
    simp only [Tile.Construction.Select.TrunkConsistent.deliveryLevelMoves, dif_pos h0,
      Tile.Construction.Select.TrunkConsistent.allLevelMoves,
          Tile.Construction.Select.TrunkConsistent.allRows, dif_pos h0',
      Tile.Construction.Select.TrunkConsistent.rowMoves]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  have ht : Position.translate (Tile.Construction.Select.Select.pos 0 (17 * ((0 : Nat) : Int))
      (7 * (((0 : Nat) - (sel.root.content.n + 2) : Nat) : Int))) q.1 = q.1 := by
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos]
  unfold chain Tile.Construction.Intake.DeliveryMoves.placed
  refine List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, hq'⟩, ?_⟩
  simp only [ht]

/-- **Every registered owner-`x` SELECT station is a move of the original row chain.** -/
theorem station_chain_mem_proof (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) :
    (r.position, r.tile) ∈ chain sel bay := by
  by_cases hpost : sel.role.column.val < r.column.val ∨
      (r.column.val = sel.role.column.val ∧ sel.role.slot.val < r.slot.val)
  · exact fullRow_mem_chain sel bay
      (Tile.Construction.Select.ContinuationConsistent.continuation_subset sel _
        (post_take_mem_continuation cert sel hreg hsender hpost))
  · have h8 := Tile.Construction.Take.Decode.take_slot sel.role sel.even sel.is_take
    exact fullRow_mem_chain sel bay (pre_take_station_mem cert sel hreg hsender (by omega))

end

end Tile.Construction.Select.StationSite



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.StationSite in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData CbpColumn) in
open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB) in
open Tile.Construction.Select.ContinuationConsistent (fullRow selectedRows) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x),
    (r.position, r.tile) ∈ chain sel bay :=
  @Tile.Construction.Select.StationSite.station_chain_mem_proof
end
