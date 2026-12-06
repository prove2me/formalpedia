-- Prove2me | solution 1 for Tile.Construction.Orientation.Closure.gateSelect_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T05:40:10.024886+00:00
-- url     : https://prove2.me/submissions/841c8575-930b-4c81-959e-ec476713503f

import Definitions.hex_e3.hex_0b.Def_Tile_Construction_Orientation_Launch_grp
import Theorems.hex_a2.hex_c8.Thm_Tile_Construction_Family_GateClosed_owning_cbp_fibre
import Definitions.hex_6e.hex_11.Def_Tile_Construction_Native_GateFibre4
import Theorems.hex_02.hex_e0.Thm_Tile_Construction_Passes_Fup_G4SpellInj_spellFam_injective
import Theorems.hex_65.hex_fb.Thm_Tile_Construction_Orientation_OrientationCertificate_selectHeader_case
import Theorems.hex_c9.hex_08.Thm_Tile_Construction_Orientation_OrientationCertificate_selectStation_case
import Theorems.hex_ef.hex_1a.Thm_Tile_Construction_Passes_Fup_CheckRun_fupCheck_true
import Theorems.hex_c5.hex_82.Thm_Tile_Construction_Family_FNs_fupNs_owner
import Theorems.hex_19.hex_71.Thm_Tile_Construction_Orientation_SelectKeyedLaunch_output_receiver
import Theorems.hex_b4.hex_f4.Thm_Tile_Construction_Return_KeyedFibre_star_fibre
import Definitions.hex_e9.hex_a9.Def_Tile_Construction_Select_Confine
import Theorems.hex_ee.hex_90.Thm_Tile_Construction_Family_CodebookPremisesProved_q6eCodebookBF
import Theorems.hex_57.hex_40.Thm_Tile_Construction_Labels_BFNamespaceCensus_bf_census
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_a3.hex_26.Thm_Tile_Construction_Passes_Cbp_FupFace_station_class_lt
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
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
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Tactic
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Char.Basic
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
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.Lemmas
import Mathlib.Computability.Primrec.List
import Init.Data.List.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.Zero
import Init.GetElem
import Std.Data.String.ToNat
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.List.Attach
import Init.Data.List.BasicAux
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.Util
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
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
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Classical
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Zip
import Init.Ext
import Mathlib
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Set.CoeSort
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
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
import Init.Data.String.Lemmas.StringOrder
import Mathlib.Data.Finset.Card
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Internal.Linear
import Init.Data.Vector.Basic
import Init.WFExtrinsicFix
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Star.Basic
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
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
import Lean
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
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Infix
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
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic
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
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.SplitIfs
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
import Batteries.Tactic.OpenPrivate
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- A property proved for arbitrary descriptor constructors holds at the
actual absolute lookup index. This gives exact preimage bounds when a
distinguished descriptor constructor exists only at its prescribed index. -/
theorem lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).get? i = some x) : P (lo + i) x := by
  induction t generalizing i with
  | leaf => simp [render, IndexTree.T.get?] at h
  | @node lo nl nr l v r hl hr =>
      simp only [render, IndexTree.T.get?, render_size] at h
      split_ifs at h with hlt heq
      · exact hl h
      · have hx : f (lo + nl) v = x := Option.some.inj h
        subst x
        simpa only [heq] using hf (lo + nl) v
      · have hp := hr h
        have hi : lo + nl + 1 + (i - nl - 1) = lo + i := by omega
        simpa only [hi] using hp

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

/-- Transfer a constructor property through the actual public array
representation, retaining the absolute ordinal of the lookup. -/
theorem array_lookup_property (f : (i : Nat) → D i → α)
    (P : Nat → α → Prop) (hf : ∀ i d, P i (f i d))
    {lo n : Nat} (t : LocatedTree D lo n) {i : Nat} {x : α}
    (h : (render f t).toList.toArray[i]? = some x) : P (lo + i) x := by
  rw [array_lookup_eq] at h
  exact lookup_property f P hf t h

end LocatedTree

end Tile.Checker



end

-- source: Tile.Checker.CBPDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.CBPDescriptor

/-- The CBP template namespace premise follows from the same constructors
that establish the store-class alternatives. -/
theorem Template.namespaced {odd : Bool} {i : Nat} (d : Template odd i) :
    ∃ rest, (Template.render i d).2.2 = "c43-r1-BF0:" ++ rest := by
  cases d with
  | nonStore ar km h body =>
      refine ⟨h.suffix ++ body, ?_⟩
      simp only [Template.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | store role => exact ⟨role.body, rfl⟩

/-- Namespace preservation also applies directly to the public arrays. -/
theorem template_array_namespaced {odd : Bool} {n : Nat}
    (t : LocatedTree (Template odd) 0 n) {i : Nat} {value : Nat × Bool × String}
    (h : (t.render Template.render).toList.toArray[i]? = some value) :
    ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest := by
  exact LocatedTree.array_lookup_property Template.render
    (fun _ value => ∃ rest, value.2.2 = "c43-r1-BF0:" ++ rest)
    (fun _ d => d.namespaced) t h

/-- Every private spelling is generated by one of the original allowed
namespace forms. This theorem does not traverse a generated private array. -/
theorem Private.namespaced (d : Private) :
    (∃ rest, d.render = "c43-r1-BF0:" ++ rest) ∨
    (∃ rest, d.render = "c43-r1-FUP0:" ++ rest) ∨
    d.render = lftText false ∨ d.render = lftText true := by
  cases d with
  | nonStore h body =>
      refine Or.inl ⟨h.suffix ++ body, ?_⟩
      simp only [Private.render, Head.text, String.append_assoc]
      exact String.append_assoc.symm
  | fup body => exact Or.inr (Or.inl ⟨body, rfl⟩)
  | lft odd => cases odd <;> simp [Private.render]

/-- A public private-array lookup has an actual descriptor preimage. The
consumer may eliminate its three constructors to recover both namespace and
non-store-head alternatives, without ASCII assumptions on its payload. -/
theorem private_array_descriptor {n : Nat}
    (t : LocatedTree (fun _ => Private) 0 n) {i : Nat} {value : String}
    (h : (t.render (fun _ d => d.render)).toList.toArray[i]? = some value) :
    ∃ d : Private, value = d.render := by
  exact LocatedTree.array_lookup_property (fun _ d => d.render)
    (fun _ value => ∃ d : Private, value = d.render)
    (fun _ d => ⟨d, rfl⟩) t h

end Tile.Checker.CBPDescriptor



end

-- source: Tile.Checker.Q6LabelDescriptor
section

set_option autoImplicit false

namespace Tile.Checker.Q6LabelDescriptor

/-- Prefix separation survives arbitrary text after the fixed head. -/
theorem separated_append {q h : List Char}
    (hq : ¬ q <+: h ∧ ¬ h <+: q) (tail : List Char) :
    ¬ q <+: h ++ tail ∧ ¬ h ++ tail <+: q := by
  constructor
  · intro hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append h tail) with h1 | h2
    · exact hq.1 h1
    · exact hq.2 h2
  · intro hp
    exact hq.2 ((List.prefix_append h tail).trans hp)

end Tile.Checker.Q6LabelDescriptor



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

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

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

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Source faces obey the grammar by endpoint provenance, without a stock scan. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | tailRest i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | lower ph i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | west i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace, Direction.opposite, AxisSign.opposite]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | head i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | tailFork | middleFork =>
    simp only [sourceFaces] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]

/-- All source-family faces satisfy the direct grammar. -/
theorem stringFamily_faceLabelsIn (side : Fin 4) :
    (stringFamily side).FaceLabelsIn (baseAllows side) := by
  intro i d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i.parity, i.key, p, sourceFaces_portFace i.role d p hp, hs⟩

end Tile.Construction.Family.SelectKeyedRoute



end

-- source: Tile.Construction.Frames.FrozenBgate
section

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenBgate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp zp)

theorem frameKey_launch (j : Fin 4) :
    frameKey j zp = some (Tile.Construction.Frames.Frozen.label j (bfLaunch j)) := by
  fin_cases j <;> decide +kernel

end Tile.Construction.Frames.FrozenBgate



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

-- source: Tile.Construction.Frames.FrozenBgateSides
section

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenBgateSides

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp zp)

theorem key_other (side outer : Fin 4) (d : Direction 3)
    (hd : d ≠ inputDir side outer) :
    key side outer d = Tile.Construction.Frames.FrozenBgate.frameKey (totalFrame side outer) d := by
  simp [key,hd]

theorem inputDir_ne_zp (side outer : Fin 4) : inputDir side outer ≠ zp := by
  fin_cases side <;> fin_cases outer <;> decide

theorem key_launch (side outer : Fin 4) :
    key side outer zp = some (Tile.Construction.Frames.Frozen.label
      (totalFrame side outer) (Tile.Construction.Frames.FrozenBgate.bfLaunch
          (totalFrame side outer))) := by
  rw [key_other side outer zp (Ne.symm (inputDir_ne_zp side outer))]
  exact Tile.Construction.Frames.FrozenBgate.frameKey_launch (totalFrame side outer)

end Tile.Construction.Frames.FrozenBgateSides



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

/-- A prefix admitting no start, followed by a string avoiding the first byte. -/
theorem noStartIn_append {p q pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoStartIn p pat) (hq : NoByte (pat.toByteArray[0]'h0) q) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_right (by omega)]
    intro he
    exact hq _ _ (by simpa using Option.some.inj he)

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- **Exactly one match.** If no match of `pat` starts in `A` or in `B`, then
`(A ++ (pat ++ B)).replace pat r = A ++ (r ++ B)`. -/
theorem replace_one (A pat B r : String) (hpat : pat ≠ "")
    (hA0 : 0 < A.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize)
    (hA : NoStartIn A pat) (hB : NoStartIn B pat) :
    (A ++ (pat ++ B)).replace pat r = A ++ (r ++ B) := by
  let s := (A ++ (pat ++ B)).toSlice
  have he : s.copy = A ++ (pat ++ B) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ B := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < A.utf8ByteSize
    exact hA0
  have hpost : finish < s.endPos := by
    change (A ++ pat).utf8ByteSize < (A ++ (pat ++ B)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ B).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (A ++ pat).toByteArray ++ B.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ B).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq hqe
    have hqi : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hqe' : q.offset.byteIdx < (A ++ pat).toByteArray.size + B.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ (pat ++ B)).utf8ByteSize := hqe
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s B _ hB _ q hqi hqe'
    intro i hi
    rw [key1, getElem?_pos ((A ++ pat).toByteArray ++ B.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos B.toByteArray i hi, ByteArray.getElem_append_right (by omega)]
    congr 2
    omega
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (A ++ (pat ++ B)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq]

/-- **No match.** -/
theorem replace_none (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoStartIn s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      apply noMatch_of_noStartIn pat hpat s.toSlice s 0 hn _ q (Nat.zero_le _)
        (by simp only [String.size_toByteArray]; omega)
      intro i hi
      rw [String.copy_toSlice, Nat.zero_add]
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- Kept prefix of a search (the kept-prefix part of the `Tile.Construction.Return.RetReplacePrefix`
argument). -/
theorem keep_from (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [output]⟩
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    exact ⟨r ++ output r xs, by simp [output, chunk]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨tail, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, slice_concat]

/-- A search with no match in `[pos, bound)` and a match `[bound, finish)` renders the slice
`[pos, bound)`, then the replacement, then the rendering of a valid search from `finish`. -/
theorem output_hit (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound finish : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q)
    (hm : IsLongestMatchAt pat bound finish) :
    ∃ ys, IsValidSearchFrom pat finish ys ∧
      output r xs = (s.slice pos bound hb).copy ++ (r ++ output r ys) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact False.elim ((Std.not_lt_of_ge finish.le_endPos) hm.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    have hbf : b = finish := hab.eq hm
    subst hbf
    refine ⟨xs, hv, ?_⟩
    simp [output, chunk]
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨ys, hys, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨ys, hys, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      exact False.elim (hnom bound hb hlt hm.matchesAt)

/-- **Hit, then prefix kept.** No match starts in `A`; `pat` follows; no match starts in `Q`.
The rendering is `A`, the replacement, then `Q` and an unknown remainder. -/
theorem replace_hit_keep (A pat Q T r : String) (hpat : pat ≠ "")
    (hA : NoStartIn A pat) (hQ : NoStartIn Q pat) :
    ∃ T', (A ++ (pat ++ (Q ++ T))).replace pat r = A ++ (r ++ (Q ++ T')) := by
  let s := (A ++ (pat ++ (Q ++ T))).toSlice
  have he : s.copy = A ++ (pat ++ (Q ++ T)) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ (Q ++ T) := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have he'' : s.copy = ((A ++ pat) ++ Q) ++ T := he'.trans (String.append_assoc ..).symm
  let bound2 := Slice.Pos.ofEqAppend he''
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hfb : finish ≤ bound2 := by
    change (A ++ pat).utf8ByteSize ≤ (A ++ pat ++ Q).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = ((A ++ pat) ++ Q).toByteArray ++ T.toByteArray := by
    rw [he'', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < bound2 → ¬ MatchesAt pat q := by
    intro q hq hq2
    have hlo : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hhi : q.offset.byteIdx < (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ pat ++ Q).utf8ByteSize := hq2
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s Q _ hQ _ q hlo hhi
    intro i hi
    have hsz : ((A ++ pat) ++ Q).toByteArray.size =
        (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      simp [String.toByteArray_append, ByteArray.size_append]
    rw [key1, getElem?_pos (((A ++ pat) ++ Q).toByteArray ++ T.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos Q.toByteArray i hi, ByteArray.getElem_append_left (by omega)]
    simp only [String.toByteArray_append]
    rw [ByteArray.getElem_append_right (by simp)]
    congr 2
    simp
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨ys, hys, hout⟩ := output_hit pat r hpat s s.startPos bound finish _ hv
    (Slice.Pos.startPos_le _) hno1 hm
  obtain ⟨T', hT'⟩ := keep_from pat r hpat s finish bound2 ys hys hfb hno2
  refine ⟨T', ?_⟩
  have hQ' : (s.slice finish bound2 hfb).copy = Q := by
    have hh := slice_concat s s.startPos finish bound2 (Slice.Pos.startPos_le _) hfb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he'').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq] at hh
    exact (String.append_right_inj (A ++ pat)).mp hh
  rw [replace_of_certificate _ pat r hpat _ hv, hout, hT', hQ', Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Return.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Return.DescriptorFacts

open Tile.Construction.Return.Source

/-- A separating fixed prefix remains separating after arbitrary payload. -/
theorem sep_append {s : String} (h : Sep s) (body : String) : Sep (s ++ body) := by
  have hs := Tile.Checker.Q6LabelDescriptor.separated_append
    (q := ("c43-r1-BF" : String).toList) (h := s.toList) ⟨h.2, h.1⟩ body.toList
  exact ⟨by simpa only [String.toList_append] using hs.2,
    by simpa only [String.toList_append] using hs.1⟩

/-- Native RET spellings are disjoint from BF by their fixed constructor head. -/
theorem spell_sep (label : SourceLabel) : Sep label.spell := by
  cases label with
  | prbClimb => decide
  | seedLink => decide
  | centre => decide
  | retWire body =>
      exact sep_append (s := "c43-r1-RET:") (by decide) ("ret[" ++ (body ++ "]"))

/-- Removing the RET driver prefix keeps a separating `c43-r1-ret[` head,
even when the unknown wire body contains more replacement matches. -/
theorem stripped_wire_sep (body : String) :
    Sep (Tile.Construction.Return.SourceDecomposition.stripDriver
        (SourceLabel.retWire body).spell) := by
  have hne : (SourceLabel.retWire body).spell ≠ "c43-r1-PRB:win-climb[in]" := by
    intro he
    have hp : ("c43-r1-RET:" : String).toList <+:
        (SourceLabel.retWire body).spell.toList := by
      change ("c43-r1-RET:" : String).toList <+:
        ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).toList
      rw [String.toList_append]
      exact List.prefix_append _ _
    rw [he] at hp
    exact (by decide : ¬ ("c43-r1-RET:" : String).toList <+:
      ("c43-r1-PRB:win-climb[in]" : String).toList) hp
  obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
    "" "c43-r1-RET:" "ret[" (body ++ "]") "c43-r1-"
    (by decide) (by decide) (by decide)
  simp only [String.empty_append] at ht
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg hne]
  change Sep (("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).replace
    "c43-r1-RET:" "c43-r1-")
  rw [ht]
  simpa only [String.append_assoc] using
    sep_append (s := "c43-r1-" ++ "ret[") (by decide) tail

/-- The original repaired-spelling predicate holds for every descriptor. -/
theorem stripped_sep (label : SourceLabel) :
    Sep (Tile.Construction.Return.SourceDecomposition.stripDriver label.spell) := by
  cases label with
  | prbClimb => decide
  | seedLink =>
      obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
        "" "c43-r1-RET:" "seed-link" "" "c43-r1-"
        (by decide) (by decide) (by decide)
      simp only [String.empty_append] at ht
      change Sep (("c43-r1-RET:" ++ ("seed-link" ++ "")).replace "c43-r1-RET:" "c43-r1-")
      rw [ht]
      simpa only [String.append_assoc] using
        sep_append (s := "c43-r1-" ++ "seed-link") (by decide) tail
  | centre =>
      obtain ⟨tail, ht⟩ := Tile.Construction.Select.StoreSpelling.replace_hit_keep
        "" "c43-r1-RET:" "R5-centre-port[]" "" "c43-r1-"
        (by decide) (by decide) (by decide)
      simp only [String.empty_append] at ht
      change Sep (("c43-r1-RET:" ++ ("R5-centre-port[]" ++ "")).replace "c43-r1-RET:" "c43-r1-")
      rw [ht]
      simpa only [String.append_assoc] using
        sep_append (s := "c43-r1-" ++ "R5-centre-port[]") (by decide) tail
  | retWire body => exact stripped_wire_sep body

/-- The complete old RET dictionary premise, with no finite dictionary scan. -/
theorem retCodebookBF :
    ∀ k : Fin 290, Sep (Tile.Construction.Return.RoleData.labelName k) ∧
      Sep (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) := by
  intro k
  exact ⟨spell_sep (Tile.Construction.Return.RoleData.decode k),
      stripped_sep (Tile.Construction.Return.RoleData.decode k)⟩

end Tile.Construction.Return.DescriptorFacts



end

-- source: Tile.Construction.Select.StoreSpellingGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

/-- Reading one entry out of a passed `allIdx` check. -/
theorem allIdx_get {α : Type} (f : Nat → α → Bool) :
    ∀ (n : Nat) (l : List α) (i : Nat) (x : α), allIdx f n l = true → l[i]? = some x →
      f (n + i) x = true
  | _, [], _, _, _, h => by simp at h
  | n, y :: ys, 0, x, hl, h => by
      simp only [allIdx, Bool.and_eq_true] at hl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simpa using hl.1
  | n, y :: ys, i + 1, x, hl, h => by
      simp only [allIdx, Bool.and_eq_true] at hl
      have := allIdx_get f (n + 1) ys i x hl.2 (by simpa using h)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Cbp.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Passes.Cbp

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

end Tile.Construction.Select.StoreSpelling

namespace Tile.Construction.Passes.Cbp.DescriptorFacts

open Tile.Construction.Family.SelectSpelling Tile.Checker.CBPDescriptor

/-- Both original quantified obligations follow from the shared descriptor
constructors and actual public-array lookups. -/
theorem cbpCodebookNamespaced : CBPCodebookNamespaced := by
  constructor
  · intro odd i value h
    cases odd
    · exact template_array_namespaced evenTemplatesDescTree h
    · exact template_array_namespaced oddTemplatesDescTree h
  · intro odd i value h
    have hd : ∃ descriptor : Private, value = descriptor.render := by
      cases odd
      · exact private_array_descriptor evenPrivateDescTree h
      · exact private_array_descriptor oddPrivateDescTree h
    obtain ⟨descriptor, rfl⟩ := hd
    exact descriptor.namespaced

end Tile.Construction.Passes.Cbp.DescriptorFacts



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

/-- A station name carries no `{`, `B` or `F` byte. -/
theorem stateText_noByte (s : StateName) :
    NoByte 123 s.text ∧ NoByte 66 s.text ∧ NoByte 70 s.text := by
  cases s with
  | q n =>
    exact ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
      NoByte.append (by decide) (noByte_toString 66 (by decide) n),
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)⟩
  | sel | al | pa | out => exact ⟨by decide, by decide, by decide⟩

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem noStartIn_append' {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoStartIn p pat) (hq : NoByte b q) :
    NoStartIn (p ++ q) pat :=
  noStartIn_append h0 hp (hb ▸ hq)

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide

theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide

theorem h0P0 : 0 < "{0}".toByteArray.size := by decide

theorem hbP0 : "{0}".toByteArray[0]'h0P0 = 123 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

theorem NoB.append {x y : String} (hx : NoB x) (hy : NoB y) : NoB (x ++ y) :=
  ⟨NoByte.append hx.1 hy.1, NoByte.append hx.2.1 hy.2.1, NoByte.append hx.2.2 hy.2.2⟩

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StockSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions)

theorem stationNames_size : stationNames.size = 2904 := by
  unfold stationNames
  rw [Array.size_map, stationStateNames_size]

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem stock_cbpFamily (De Do : Data) :
    (cbpFamily De Do).stock =
      De.stock.image (GlueLift.liftTile fun l => (false, l)) ∪
        Do.elbow.stock.image (GlueLift.liftTile fun l => (true, l)) := by
  simp only [cbpFamily, Tile.Construction.Family.Family.stock_union,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_ofFinset]

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Family.Select
section

set_option autoImplicit false

namespace Tile.Construction.Family.Select

open Tile.ATAM Tile.Construction.Select.Select

theorem cbp_data (d : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbp d = Tile.Construction.Passes.Cbp.Elbow.cbpFamily
        (evenData d) (oddData d) := by
  fin_cases d <;> rfl

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem stationName_noB (n : Nat) (h : n < stationNames.size) : NoB (stationNames[n]'h) := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_noByte _

theorem evenTemplates_5 :
    evenTemplates[5]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ",3]]]")) := by
  decide +kernel

/-- `nativeSpell_one` with station names. -/
theorem nativeSpell_one_station (odd : Bool) (c a : ℕ) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, false, t))
    (ha : a < stationNames.size) :
    nativeSpell? odd (c, [a]) = some (t.replace "{0}" (stationNames[a]'ha)) := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize stationNames = N at ha ⊢
  simp [Array.getElem?_eq_getElem ha]

/-- The side spelling of `c43-r1-BF0` + `P` + `y` (no `B`, `F` in `P`, `y`). -/
theorem side_exact (d : Fin 4) (P y : String) (hP : NoB P) (hy : NoB y)
    (hP0 : 0 < P.utf8ByteSize) :
    sideSpell d ("c43-r1-BF0" ++ (P ++ y)) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ y)) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" _ _ (by decide) (by decide) (pos_append_left _ hP0)
      (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF (hP.append hy).2.1)]
  apply replace_none _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) (hP.append hy).2.2

/-- The side spelling of an arity-one template `c43-r1-BF0` + `P` + `{0}` + `B` at `x`. -/
theorem spell_one_exact (d : Fin 4) (P B x : String) (hP : NoB P) (hB : NoB B) (hx : NoB x)
    (hP0 : 0 < P.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize) :
    sideSpell d ((("c43-r1-BF0" ++ P) ++ ("{0}" ++ B)).replace "{0}" x) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ (x ++ B))) := by
  rw [replace_one _ "{0}" B x (by decide) (pos_append_left _ (by decide)) hB0
    (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP.1))
    (noStartIn_of_noByte' 123 h0P0 hbP0 hB.1), String.append_assoc]
  exact side_exact d P (x ++ B) hP (hx.append hB) hP0

theorem P5_noB : NoB P5 := by decide

/-- **The even launch, spelled**, for a station index in range. -/
theorem launch_exact (k : Fin 4) (t : Nat) (ht : t < stationNames.size) :
    spell k (false, (5, [t])) =
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ (stationNames[t] ++ ",3]]]"))) := by
  unfold spell
  rw [nativeSpell_one_station false 5 t _ (by simpa using evenTemplates_5) ht,
    Option.getD_some]
  exact spell_one_exact k P5 ",3]]]" _ P5_noB (by decide) (stationName_noB t ht)
    (by decide) (by decide)

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.GateKinds
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Checker.FiniteSingletonTrace (directions)

theorem stationNames_three : stationNames[3]'(by rw [stationNames_size]; omega) = "H.sel" := by
  simp [stationNames, stationStateNames, StateName.text]

/-- The even gate launch, spelled. -/
theorem launch3_exact (k : Fin 4) :
    spell k (false, (5, [3])) =
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ ("H.sel" ++ ",3]]]"))) := by
  rw [launch_exact k 3 (by rw [stationNames_size]; omega), stationNames_three]

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem noOcc_of_noStartIn {p pat : String} (h : NoStartIn p pat) : NoOcc p pat := by
  intro q hq _
  obtain ⟨k, hk, -, hne⟩ := h q hq
  exact ⟨k, hk, hne⟩

/-- Two pieces admitting no start. -/
theorem noStartIn_append_both {p q pat : String} (hp : NoStartIn p pat) (hq : NoStartIn q pat) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- A piece admitting no start, then a piece with no occurrence. -/
theorem noOcc_append {p q pat : String} (hp : NoStartIn p pat) (hq : NoOcc q pat) :
    NoOcc (p ++ q) pat := by
  intro i hi hlen
  simp only [String.toByteArray_append, ByteArray.size_append] at hi hlen ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hne⟩ := hq (i - p.toByteArray.size) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hik : i - p.toByteArray.size + k < q.toByteArray.size := by omega
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- **No match** (weak form of `replace_none`). -/
theorem replace_none_occ (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoOcc s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq hm
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
      have hlen' : q.offset.byteIdx + pat.toByteArray.size ≤ s.toByteArray.size := by
        simpa using hlen
      obtain ⟨k, hk, hne⟩ := hn q.offset.byteIdx (by simpa using hq') hlen'
      have h2 : s.toSlice.copy.toByteArray[q.offset.byteIdx + k]? = pat.toByteArray[k]? := by
        rw [getElem?_pos s.toSlice.copy.toByteArray _ (by omega),
          getElem?_pos pat.toByteArray _ hk, hb k hk]
      rw [String.copy_toSlice] at h2
      exact hne h2
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- The side spelling of `c43-r1-BF0 ++ T`. -/
theorem side_tail (k : Fin 4) (T : String) (hT0 : 0 < T.utf8ByteSize) (hB : NoByte 66 T)
    (hF : NoOcc T "FUP0") :
    sideSpell k ("c43-r1-BF0" ++ T) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ T) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" T _ (by decide) (by decide) hT0 (by decide +kernel)
      (noStartIn_of_noByte' 66 h0BF hbBF hB)]
  apply replace_none_occ _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noOcc_append (prefix_noFUP k.val k.isLt) hF

theorem tbl_ok : injTbl.length = 288 ∧ evenTemplates.size = 288 ∧
    allIdx (fun i E => decide (evenTemplates[i]? = some (E.ar, E.km, E.tmpl))) 0 injTbl = true := by
  decide +kernel

theorem entries_ok : ∀ E ∈ injTbl, EntryOK E := by
  decide +kernel

theorem nameP_empty (km : Bool) : NameP km "" :=
  ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, by simp⟩

theorem tail_facts (E : TEntry) (hok : EntryOK E) (x y : String) (hx : NameP E.km x)
    (hy : NameP E.km y) :
    0 < (tailS E x y).utf8ByteSize ∧ NoByte 66 (tailS E x y) ∧ NoOcc (tailS E x y) "FUP0" := by
  obtain ⟨har, -, -, hP0, -, -, -, hP66, hmid66, hsuf66, hmid70, hsuf70, hocc, hstart, -, -,
    hkm⟩ := hok
  rcases h : E.ar with _ | _ | _ | n
  · simp only [tailS, h]
    exact ⟨hP0, hP66, hocc h⟩
  · simp only [tailS, h]
    refine ⟨pos_append_left _ hP0, hP66.append (hx.b66.append hsuf66), ?_⟩
    cases hk : E.km
    · exact noOcc_of_noStartIn (noStartIn_append' 70 h0FUP hbFUP (hstart (by omega))
        ((hx.b70 hk).append hsuf70))
    · rw [(hkm hk).2]
      exact noOcc_of_noStartIn (noStartIn_append_both (hstart (by omega)) (hx.fup hk))
  · simp only [tailS, h]
    have hk : E.km = false := by
      cases hk : E.km
      · rfl
      · have := (hkm hk).1; omega
    refine ⟨pos_append_left _ hP0,
      hP66.append (hx.b66.append (hmid66.append (hy.b66.append hsuf66))), ?_⟩
    exact noOcc_of_noStartIn (noStartIn_append' 70 h0FUP hbFUP (hstart (by omega))
      ((hx.b70 hk).append (hmid70.append ((hy.b70 hk).append hsuf70))))
  · omega

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP)

theorem rank1_unrank1 (r h : ℕ) : rank1 (unrank1 r h) h = r := by
  unfold rank1 unrank1
  split_ifs <;> omega

theorem rank2_unrank2 (r h1 h2 : ℕ) : rank2 (unrank2 r h1 h2) h1 h2 = r := by
  unfold rank2 unrank2 rank1 unrank1
  split_ifs <;> omega

theorem bit_decide (m : ℕ) (hm : m < 2) : bit (decide (m = 1)) = m := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> decide

theorem preBridge_eq (p : Parity) (b : Bool) :
    preBridge p b = nStore p + northTop b + nTerm p + (returnCount p b - 2) := rfl

theorem sizeP_eq (p : Parity) : sizeP p = routeOff p + 224 := by
  cases p <;> decide

/-- The sixteen blocks of `routeOf`. -/
theorem route_cases (r : ℕ) :
    r < 12 ∨ (12 ≤ r ∧ r < 41) ∨ (41 ≤ r ∧ r < 85) ∨ (85 ≤ r ∧ r < 129) ∨ (129 ≤ r ∧ r < 178) ∨
      (178 ≤ r ∧ r < 186) ∨ (186 ≤ r ∧ r < 194) ∨ (194 ≤ r ∧ r < 202) ∨ (202 ≤ r ∧ r < 210) ∨
      (210 ≤ r ∧ r < 218) ∨ r = 218 ∨ r = 219 ∨ r = 220 ∨ r = 221 ∨ r = 222 ∨ 223 ≤ r := by
  by_cases h0 : r < 12
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h1 : r < 41
  · exact Or.inl ⟨by omega, h1⟩
  refine Or.inr ?_
  by_cases h2 : r < 85
  · exact Or.inl ⟨by omega, h2⟩
  refine Or.inr ?_
  by_cases h3 : r < 129
  · exact Or.inl ⟨by omega, h3⟩
  refine Or.inr ?_
  by_cases h4 : r < 178
  · exact Or.inl ⟨by omega, h4⟩
  refine Or.inr ?_
  by_cases h5 : r < 186
  · exact Or.inl ⟨by omega, h5⟩
  refine Or.inr ?_
  by_cases h6 : r < 194
  · exact Or.inl ⟨by omega, h6⟩
  refine Or.inr ?_
  by_cases h7 : r < 202
  · exact Or.inl ⟨by omega, h7⟩
  refine Or.inr ?_
  by_cases h8 : r < 210
  · exact Or.inl ⟨by omega, h8⟩
  refine Or.inr ?_
  by_cases h9 : r < 218
  · exact Or.inl ⟨by omega, h9⟩
  refine Or.inr ?_
  by_cases h10 : r = 218
  · exact Or.inl h10
  refine Or.inr ?_
  by_cases h11 : r = 219
  · exact Or.inl h11
  refine Or.inr ?_
  by_cases h12 : r = 220
  · exact Or.inl h12
  refine Or.inr ?_
  by_cases h13 : r = 221
  · exact Or.inl h13
  refine Or.inr ?_
  by_cases h14 : r = 222
  · exact Or.inl h14
  refine Or.inr ?_
  omega

theorem routeOf_tail (r : ℕ) (h : r < 12) : routeOf r = .tailEdge r := by
  rw [routeOf, if_pos h]

theorem routeOf_west (r : ℕ) (h1 : 12 ≤ r) (h2 : r < 41) : routeOf r = .westEdge (r - 12) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_pos h2]

theorem routeOf_lowerT (r : ℕ) (h1 : 41 ≤ r) (h2 : r < 85) : routeOf r = .lowerEdge true
  (unrank2 (r - 41) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_pos h2]

theorem routeOf_lowerF (r : ℕ) (h1 : 85 ≤ r) (h2 : r < 129) : routeOf r = .lowerEdge false
  (unrank2 (r - 85) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_pos h2]

theorem routeOf_head (r : ℕ) (h1 : 129 ≤ r) (h2 : r < 178) : routeOf r = .headEdge (unrank1 (r -
  129) 11) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_pos h2]

theorem routeOf_shLT10 (r : ℕ) (h1 : 178 ≤ r) (h2 : r < 186) : routeOf r = .shear (.lowerEdge
  true 10) (r - 178) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_pos h2]

theorem routeOf_shLT35 (r : ℕ) (h1 : 186 ≤ r) (h2 : r < 194) : routeOf r = .shear (.lowerEdge
  true 35) (r - 186) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega), if_pos h2]

theorem routeOf_shLF10 (r : ℕ) (h1 : 194 ≤ r) (h2 : r < 202) : routeOf r = .shear (.lowerEdge
  false 10) (r - 194) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_pos h2]

theorem routeOf_shLF35 (r : ℕ) (h1 : 202 ≤ r) (h2 : r < 210) : routeOf r = .shear (.lowerEdge
  false 35) (r - 202) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_pos h2]

theorem routeOf_shH (r : ℕ) (h1 : 210 ≤ r) (h2 : r < 218) : routeOf r = .shear (.headEdge 11) (r
  - 210) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega), if_pos h2]

theorem routeOf_218 (r : ℕ) (h : r = 218) : routeOf r = .lowerStart true := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_pos h]

theorem routeOf_219 (r : ℕ) (h : r = 219) : routeOf r = .lowerStart false := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_pos h]

theorem routeOf_220 (r : ℕ) (h : r = 220) : routeOf r = .tailFork := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega), if_pos h]

theorem routeOf_221 (r : ℕ) (h : r = 221) : routeOf r = .upperStart := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_pos h]

theorem routeOf_222 (r : ℕ) (h : r = 222) : routeOf r = .westArrive := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_pos h]

theorem routeOf_westIn (r : ℕ) (h : 223 ≤ r) : routeOf r = .westIn := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_neg (show ¬ r = 222
      by omega)]

theorem fix_idx (p : Parity) : ∀ k, k < 15 → rdrIdx p (fixOf k) = lo0 p + k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | _ + 15, h => absurd h (by omega)

theorem rdr_idx_of (p : Parity) (r : ℕ) (hr : r < rdrSize p) : rdrIdx p (rdrOf p r) = r := by
  have hs : rdrSize p = lo0 p + 15 + 62 := rfl
  unfold rdrOf
  split_ifs with h1 h2
  · cases p
    · rfl
    · change 3 * r / 3 = r
      omega
  · rw [fix_idx p _ h2]
    omega
  · change lo0 p + 15 + (r - lo0 p - 15) % 62 = r
    omega

theorem store_idx_of (p : Parity) (r : ℕ) (hr : r < nStore p) : storeIdx p (storeOf p r) = r := by
  cases p
  · have h : r < 2 := hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide
  · have h : r < 3 := hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> decide

theorem term_idx_of (p : Parity) (b : Bool) (k : ℕ) (hk : k < nTerm p) :
    prvIdx p b (termOf p k) = nStore p + northTop b + k := by
  cases p
  · have hk' : k < 4 := hk
    change prvIdx .even b (if k < 2 then LL.evenJog (fin2 k) else LL.evenDrop (fin2 (k - 2))) = _
    split_ifs with h
    · change nStore .even + northTop b + k % 2 = _
      omega
    · change nStore .even + northTop b + 2 + (k - 2) % 2 = _
      omega
  · rfl

theorem prv_idx_of (p : Parity) (b : Bool) (r : ℕ) (hr : r < prvSize p b) :
    prvIdx p b (prvOf p b r) = r := by
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  unfold prvOf
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact store_idx_of p r h1
  · change nStore p + rank1 (unrank1 (r - nStore p) (northShear b)) (northShear b) = r
    rw [rank1_unrank1]
    omega
  · rw [term_idx_of p b _ h3]
    omega
  · change nStore p + northTop b + nTerm p + rank2 (unrank2 (r - nStore p - northTop b - nTerm p)
      (returnBridgeHole p b) (returnShearHole p b)) (returnBridgeHole p b) (returnShearHole p b) = r
    rw [rank2_unrank2]
    omega
  · change preBridge p b + 2 * ((r - preBridge p b) / 2 % 2) + bit (decide ((r - preBridge p b)
    % 2 = 1)) = r
    rw [bit_decide ((r - preBridge p b) % 2) (Nat.mod_lt _ (by decide))]
    omega
  · change preBridge p b + 4 + (r - preBridge p b - 4) = r
    omega
  · change preBridge p b + 12 + (r - preBridge p b - 12) = r
    omega

theorem route_idx_of (r : ℕ) (hr : r < 224) : routeIdx (routeOf r) = r := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    rfl
  · rw [routeOf_west r h1 h2]
    change 12 + (r - 12) = r
    omega
  · rw [routeOf_lowerT r h1 h2]
    change 41 + rank2 (unrank2 (r - 41) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_lowerF r h1 h2]
    change 85 + rank2 (unrank2 (r - 85) 10 35) 10 35 = r
    rw [rank2_unrank2]
    omega
  · rw [routeOf_head r h1 h2]
    change 129 + rank1 (unrank1 (r - 129) 11) 11 = r
    rw [rank1_unrank1]
    omega
  · rw [routeOf_shLT10 r h1 h2]
    change 178 + (r - 178) = r
    omega
  · rw [routeOf_shLT35 r h1 h2]
    change 186 + (r - 186) = r
    omega
  · rw [routeOf_shLF10 r h1 h2]
    change 194 + (r - 194) = r
    omega
  · rw [routeOf_shLF35 r h1 h2]
    change 202 + (r - 202) = r
    omega
  · rw [routeOf_shH r h1 h2]
    change 210 + (r - 210) = r
    omega
  · rw [routeOf_218 r h]
    change 218 = r
    omega
  · rw [routeOf_219 r h]
    change 219 = r
    omega
  · rw [routeOf_220 r h]
    change 220 = r
    omega
  · rw [routeOf_221 r h]
    change 221 = r
    omega
  · rw [routeOf_222 r h]
    change 222 = r
    omega
  · rw [routeOf_westIn r h]
    change 223 = r
    omega

theorem enc0_decP (p : Parity) (r : ℕ) (hr : r < sizeP p) : enc0 (decP p r) = baseP p + r := by
  have e1 : prvOff p false = rdrSize p := rfl
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  have hs := sizeP_eq p
  unfold decP
  split_ifs with h1 h2 h3
  · change baseP p + rdrIdx p (rdrOf p r) = baseP p + r
    rw [rdr_idx_of p r h1]
  · change baseP p + (prvOff p false + prvIdx p false (prvOf p false (r - prvOff p false))) =
    baseP p + r
    rw [prv_idx_of p false (r - prvOff p false) (by omega)]
    omega
  · change baseP p + (prvOff p true + prvIdx p true (prvOf p true (r - prvOff p true))) = baseP
      p + r
    rw [prv_idx_of p true (r - prvOff p true) (by omega)]
    omega
  · change baseP p + (routeOff p + routeIdx (routeOf (r - routeOff p))) = baseP p + r
    rw [route_idx_of (r - routeOff p) (by omega)]
    omega

/-- **Every code below `876` encodes back to itself.** -/
theorem enc0_dec0 (n : ℕ) (hn : n < 876) : enc0 (dec0 n) = n := by
  unfold dec0
  split_ifs with h
  · rw [enc0_decP .even n h]
    change 0 + n = n
    omega
  · rw [enc0_decP .odd (n - 433) (by change n - 433 < 443; omega)]
    change 433 + (n - 433) = n
    omega

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Spell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Spell

open Tile.Construction.Passes.Lift.Lift1J (Parity LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab)

open Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Fup.G4SpellInj (Fam toLab tailT spellFam spellFam_injective)

open Tile.Construction.Passes.Fan.SpellInj (Apart)

theorem enc_dec (c : ℕ) (hc : c < 7888) : enc (dec c) = c := by
  unfold dec
  split_ifs
  · show 876 * (c / 876) + enc0 (dec0 (c % 876)) = c
    rw [enc0_dec0 _ (Nat.mod_lt _ (by decide))]
    omega
  · show 7884 + parityBit .even = c
    simp only [parityBit]
    omega
  · show 7884 + parityBit .odd = c
    simp only [parityBit]
    omega
  · show 7886 + parityBit .even = c
    simp only [parityBit]
    omega
  · show 7886 + parityBit .odd = c
    simp only [parityBit]
    omega

theorem fixOf_fam (j : Fin 9) (p : Parity) (k : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.rdr p idS (fixOf k))) := by
  unfold fixOf
  split <;> ((
                first
                    | exact ⟨.lo _ _ _, rfl⟩
                    | exact ⟨.ln _ _ _, rfl⟩
                    | exact ⟨.bi _ _, rfl⟩
                    | exact ⟨.cp _ _, rfl⟩
                    | exact ⟨.branch _ _ _, rfl⟩
                    | exact ⟨.q _ _ _, rfl⟩
                    | exact ⟨.d _ _ _, rfl⟩
                    | exact ⟨.sa _ _ _, rfl⟩
                    | exact ⟨.gIn _ _, rfl⟩
                    | exact ⟨.gEdge _ _ _, rfl⟩
                    | exact ⟨.gFork _ _, rfl⟩
                    | exact ⟨.reset _ _, rfl⟩
                    | exact ⟨.store _ _ _ _, rfl⟩
                    | exact ⟨.np _ _ _ _, rfl⟩
                    | exact ⟨.jog _ _ _ _, rfl⟩
                    | exact ⟨.drop _ _ _ _, rfl⟩
                    | exact ⟨.rep _ _ _ _, rfl⟩
                    | exact ⟨.ret _ _ _ _, rfl⟩
                    | exact ⟨.bridge _ _ _ _ _, rfl⟩
                    | exact ⟨.shNp _ _ _ _ _, rfl⟩
                    | exact ⟨.shRet _ _ _ _ _, rfl⟩
                    | exact ⟨.tEdge _ _ _, rfl⟩
                    | exact ⟨.tFork _ _, rfl⟩
                    | exact ⟨.lStart _ _ _, rfl⟩
                    | exact ⟨.lEdge _ _ _ _, rfl⟩
                    | exact ⟨.wIn _ _, rfl⟩
                    | exact ⟨.wEdge _ _ _, rfl⟩
                    | exact ⟨.wArr _ _, rfl⟩
                    | exact ⟨.uStart _ _, rfl⟩
                    | exact ⟨.hEdge _ _ _, rfl⟩
                    | exact ⟨.shLow _ _ _ _ _, rfl⟩
                    | exact ⟨.shHead _ _ _ _, rfl⟩
                    | exact ⟨.fanLn _, rfl⟩))

theorem rdrOf_fam (j : Fin 9) (p : Parity) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.rdr p idS (rdrOf p r))) := by
  unfold rdrOf
  split_ifs
  all_goals first
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))
    | exact fixOf_fam j p _

theorem prvOf_fam (j : Fin 9) (p : Parity) (b : Bool) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inl (.prv p idS b (prvOf p b r))) := by
  unfold prvOf
  split_ifs
  all_goals first
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))
    | (cases p <;> dsimp only [termOf] <;> (try split_ifs) <;> ((
                                                                   first
                                                                       | exact ⟨.lo _ _ _, rfl⟩
                                                                       | exact ⟨.ln _ _ _, rfl⟩
                                                                       | exact ⟨.bi _ _, rfl⟩
                                                                       | exact ⟨.cp _ _, rfl⟩
                                                                       | exact ⟨.branch _ _ _, rfl⟩
                                                                       | exact ⟨.q _ _ _, rfl⟩
                                                                       | exact ⟨.d _ _ _, rfl⟩
                                                                       | exact ⟨.sa _ _ _, rfl⟩
                                                                       | exact ⟨.gIn _ _, rfl⟩
                                                                       | exact ⟨.gEdge _ _ _, rfl⟩
                                                                       | exact ⟨.gFork _ _, rfl⟩
                                                                       | exact ⟨.reset _ _, rfl⟩
                                                                       | exact ⟨.store _ _ _ _, rfl⟩
                                                                       | exact ⟨.np _ _ _ _, rfl⟩
                                                                       | exact ⟨.jog _ _ _ _, rfl⟩
                                                                       | exact ⟨.drop _ _ _ _, rfl⟩
                                                                       | exact ⟨.rep _ _ _ _, rfl⟩
                                                                       | exact ⟨.ret _ _ _ _, rfl⟩
                                                                       | exact ⟨.bridge _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shNp _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shRet _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.tEdge _ _ _, rfl⟩
                                                                       | exact ⟨.tFork _ _, rfl⟩
                                                                       | exact ⟨.lStart _ _ _, rfl⟩
                                                                       | exact ⟨.lEdge _ _ _ _, rfl⟩
                                                                       | exact ⟨.wIn _ _, rfl⟩
                                                                       | exact ⟨.wEdge _ _ _, rfl⟩
                                                                       | exact ⟨.wArr _ _, rfl⟩
                                                                       | exact ⟨.uStart _ _, rfl⟩
                                                                       | exact ⟨.hEdge _ _ _, rfl⟩
                                                                       | exact ⟨.shLow _ _ _ _ _, rfl⟩
                                                                       | exact ⟨.shHead _ _ _ _, rfl⟩
                                                                       | exact ⟨.fanLn _, rfl⟩)))

theorem routeOf_fam (j : Fin 9) (p : Parity) (r : ℕ) :
    ∃ f, toLab f = .pass j (.inr (p, .D, routeOf r)) := by
  rcases route_cases r with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h | h | h | h
  · rw [routeOf_tail r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_west r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_lowerT r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_lowerF r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_head r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLT10 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLT35 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLF10 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shLF35 r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_shH r h1 h2]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_218 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_219 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_220 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_221 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_222 r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))
  · rw [routeOf_westIn r h]
    ((
        first
            | exact ⟨.lo _ _ _, rfl⟩
            | exact ⟨.ln _ _ _, rfl⟩
            | exact ⟨.bi _ _, rfl⟩
            | exact ⟨.cp _ _, rfl⟩
            | exact ⟨.branch _ _ _, rfl⟩
            | exact ⟨.q _ _ _, rfl⟩
            | exact ⟨.d _ _ _, rfl⟩
            | exact ⟨.sa _ _ _, rfl⟩
            | exact ⟨.gIn _ _, rfl⟩
            | exact ⟨.gEdge _ _ _, rfl⟩
            | exact ⟨.gFork _ _, rfl⟩
            | exact ⟨.reset _ _, rfl⟩
            | exact ⟨.store _ _ _ _, rfl⟩
            | exact ⟨.np _ _ _ _, rfl⟩
            | exact ⟨.jog _ _ _ _, rfl⟩
            | exact ⟨.drop _ _ _ _, rfl⟩
            | exact ⟨.rep _ _ _ _, rfl⟩
            | exact ⟨.ret _ _ _ _, rfl⟩
            | exact ⟨.bridge _ _ _ _ _, rfl⟩
            | exact ⟨.shNp _ _ _ _ _, rfl⟩
            | exact ⟨.shRet _ _ _ _ _, rfl⟩
            | exact ⟨.tEdge _ _ _, rfl⟩
            | exact ⟨.tFork _ _, rfl⟩
            | exact ⟨.lStart _ _ _, rfl⟩
            | exact ⟨.lEdge _ _ _ _, rfl⟩
            | exact ⟨.wIn _ _, rfl⟩
            | exact ⟨.wEdge _ _ _, rfl⟩
            | exact ⟨.wArr _ _, rfl⟩
            | exact ⟨.uStart _ _, rfl⟩
            | exact ⟨.hEdge _ _ _, rfl⟩
            | exact ⟨.shLow _ _ _ _ _, rfl⟩
            | exact ⟨.shHead _ _ _ _, rfl⟩
            | exact ⟨.fanLn _, rfl⟩))

theorem decP_fam (j : Fin 9) (p : Parity) (r : ℕ) : ∃ f, toLab f = .pass j (decP p r) := by
  unfold decP
  split_ifs
  all_goals first
    | exact rdrOf_fam j p _
    | exact prvOf_fam j p _ _
    | exact routeOf_fam j p _

theorem dec0_fam (j : Fin 9) (n : ℕ) : ∃ f, toLab f = .pass j (dec0 n) := by
  unfold dec0
  split_ifs
  all_goals exact decP_fam j _ _

/-- **Every code but FAN's two launch codes decodes to a family member.** -/
theorem dec_fam (c : ℕ) (hc : c < 7888) (h1 : c ≠ 7884) (h2 : c ≠ 7885) : ∃ f, toLab f = dec c := by
  unfold dec
  split_ifs
  all_goals first
    | exact dec0_fam _ _
    | (exfalso; omega)
    | ((
          first
              | exact ⟨.lo _ _ _, rfl⟩
              | exact ⟨.ln _ _ _, rfl⟩
              | exact ⟨.bi _ _, rfl⟩
              | exact ⟨.cp _ _, rfl⟩
              | exact ⟨.branch _ _ _, rfl⟩
              | exact ⟨.q _ _ _, rfl⟩
              | exact ⟨.d _ _ _, rfl⟩
              | exact ⟨.sa _ _ _, rfl⟩
              | exact ⟨.gIn _ _, rfl⟩
              | exact ⟨.gEdge _ _ _, rfl⟩
              | exact ⟨.gFork _ _, rfl⟩
              | exact ⟨.reset _ _, rfl⟩
              | exact ⟨.store _ _ _ _, rfl⟩
              | exact ⟨.np _ _ _ _, rfl⟩
              | exact ⟨.jog _ _ _ _, rfl⟩
              | exact ⟨.drop _ _ _ _, rfl⟩
              | exact ⟨.rep _ _ _ _, rfl⟩
              | exact ⟨.ret _ _ _ _, rfl⟩
              | exact ⟨.bridge _ _ _ _ _, rfl⟩
              | exact ⟨.shNp _ _ _ _ _, rfl⟩
              | exact ⟨.shRet _ _ _ _ _, rfl⟩
              | exact ⟨.tEdge _ _ _, rfl⟩
              | exact ⟨.tFork _ _, rfl⟩
              | exact ⟨.lStart _ _ _, rfl⟩
              | exact ⟨.lEdge _ _ _ _, rfl⟩
              | exact ⟨.wIn _ _, rfl⟩
              | exact ⟨.wEdge _ _ _, rfl⟩
              | exact ⟨.wArr _ _, rfl⟩
              | exact ⟨.uStart _ _, rfl⟩
              | exact ⟨.hEdge _ _ _, rfl⟩
              | exact ⟨.shLow _ _ _ _ _, rfl⟩
              | exact ⟨.shHead _ _ _ _, rfl⟩
              | exact ⟨.fanLn _, rfl⟩))

/-- **`tailG` is injective on the FUP codes** (G4-d through the decoder). -/
theorem tailG_inj (a b : Fin 7888) (ha1 : a.val ≠ 7884) (ha2 : a.val ≠ 7885) (hb1 : b.val ≠ 7884)
    (hb2 : b.val ≠ 7885) (h : tailG a = tailG b) : a = b := by
  obtain ⟨f, hf⟩ := dec_fam a.val a.isLt ha1 ha2
  obtain ⟨g, hg⟩ := dec_fam b.val b.isLt hb1 hb2
  unfold tailG at h
  rw [← hf, ← hg] at h
  have hfg : f = g := @spellFam_injective f g h
  subst hfg
  have hd : dec a.val = dec b.val := hf.symm.trans hg
  have he := congrArg enc hd
  rw [enc_dec _ a.isLt, enc_dec _ b.isLt] at he
  exact Fin.ext he

end Tile.Construction.Passes.Fup.G4Spell



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalog
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Tile.Construction.Family.Inventory.mem_fibre, mem_seamStock_iff I hold,
      Tile.Construction.Family.Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Passes.Fup.Check
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Check

open Tile.ATAM Tile.Geometry

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows Label decodePort xm xp ym yp zm zp)

theorem mem_dirs : ∀ d : Direction 3, d ∈ dirs := by decide

theorem dirOf_idx : ∀ d : Direction 3, dirOf (idx d) = some d := by decide

theorem toPhysical_code (r : TileRow) (d : Direction 3) :
    r.toPhysical d = decodePort (code r d) := by
  simp only [TileRow.toPhysical, Tile.Construction.Passes.Fup.PieceGenerated.mk, code]
  split_ifs <;> rfl

theorem decodePort_some {n : Nat} {l : Label} (h : decodePort n = some l) : n = l.val + 1 := by
  cases n with
  | zero => cases h
  | succ n =>
    by_cases hn : n < 7888
    · simp only [decodePort, dif_pos hn, Option.some.injEq] at h
      subst h
      rfl
    · simp only [decodePort, dif_neg hn] at h
      cases h

theorem rowsOK_nth : ∀ (m : Nat) (rs : List TileRow) (n : Nat), rowsOK m rs n = true →
    ∀ k, k < m → rowOK (nth rs k blank) (n / 8 ^ k % 8) = true
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | _ + 1, [], _, h, _, _ => by simp [rowsOK] at h
  | m + 1, r :: rs, n, h, k, hk => by
    simp only [rowsOK, Bool.and_eq_true] at h
    cases k with
    | zero => simpa [nth] using h.1
    | succ k =>
      have := rowsOK_nth m rs (n / 8) h.2 k (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this
      simpa [nth] using this

/-- **(C1) at a row**: every row `k < 7884` has an input face, and every other nonblank face sets
its own bit in the mask of its label. -/
theorem out_mask (hc : fupCheck = true) (k : Nat) (hk : k < 7884) :
    ∃ p, predOf k = some p ∧ ∀ (d : Direction 3) (l : Label), rowTile k d = some l → d ≠ p →
      bit (maskOf l.val) (idx d) = true := by
  simp only [fupCheck, Bool.and_eq_true] at hc
  obtain ⟨hrows, -⟩ := hc
  have hr := rowsOK_nth 7884 tileRows predNat hrows k hk
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  obtain ⟨hp6, hfaces⟩ := hr
  have hsome : ∃ p, dirOf ((predNat / 8 ^ k % 8)) = some p := by
    generalize (predNat / 8 ^ k % 8) = n at hp6 ⊢
    match n, hp6 with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
    | 2, _ => exact ⟨_, rfl⟩
    | 3, _ => exact ⟨_, rfl⟩
    | 4, _ => exact ⟨_, rfl⟩
    | 5, _ => exact ⟨_, rfl⟩
    | n + 6, h => exact absurd h (by omega)
  obtain ⟨p, hp⟩ := hsome
  refine ⟨p, hp, ?_⟩
  intro d l hl hdp
  have hf := hfaces d (mem_dirs d)
  unfold rowTile at hl
  rw [toPhysical_code] at hl
  have hcode := decodePort_some hl
  have hip : idx d ≠ (predNat / 8 ^ k % 8) := by
    intro h
    apply hdp
    have := dirOf_idx d
    rw [h, hp] at this
    exact (Option.some.inj this).symm
  simp only [faceOK, hcode, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with (h0 | h1) | h2
  · omega
  · exact absurd h1 hip
  · simpa using h2

/-- **(C2)**: no mask has two opposite bits. -/
theorem pair_free (hc : fupCheck = true) (c : Nat) (hc' : c < 7888) (g : Nat) (hg : g < 6) :
    ¬ (bit (maskOf c) g = true ∧ bit (maskOf c) (oppIdx g) = true) := by
  simp only [fupCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have h := hc.2 c hc'
  simp only [pairFree, List.all_eq_true, List.mem_range] at h
  have h' := h g hg
  rintro ⟨h1, h2⟩
  rw [h1, h2] at h'
  exact absurd h' (by decide)

end Tile.Construction.Passes.Fup.Check



end

-- source: Tile.Construction.Passes.Fup.Restrict
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Restrict

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated (tileRows tileSet stockCount TileRow)

theorem fupFamily_eq : fupFamily = Tile.Construction.Family.Family.ofFinset fupRestricted := by
  unfold fupFamily
  rfl

end Tile.Construction.Passes.Fup.Restrict



end

-- source: Tile.Construction.Passes.Fup.String
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.String

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.G4Spell (tailG tailG_inj)

theorem fup_fan_ne (x y : String) :
    "c43-r1-FUP" ++ x ≠ "c43-r1-FAN" ++ y := by
  intro h
  have hchar := congrArg (fun s : String => s.toList[8]?) h
  simp [String.toList_append] at hchar

theorem fup_ne_fanEven (side : Fin 4) (x : String) :
    fupPrefix side ++ x ≠ fanEven side := by
  intro h
  exact fup_fan_ne (sideText side ++ ":" ++ x)
    (sideText side ++ ":north[north17[base,lo[e,e:kFAN" ++ sideText side ++ ".14,3]]]")
    (by simpa [fanEven, fanPrefix, fupPrefix, String.append_assoc] using h)

theorem fup_ne_fanOdd (side : Fin 4) (x : String) :
    fupPrefix side ++ x ≠ fanOdd side := by
  intro h
  exact fup_fan_ne (sideText side ++ ":" ++ x)
    (sideText side ++ ":north[north17[base,lo[o,o:kFAN" ++ sideText side ++ ".14,3]]]")
    (by simpa [fanOdd, fanPrefix, fupPrefix, String.append_assoc] using h)

theorem fanEven_ne_fanOdd (side : Fin 4) : fanEven side ≠ fanOdd side := by
  fin_cases side <;> decide

theorem labelName_injective (side : Fin 4) : Function.Injective (labelName side) := by
  intro i j h
  by_cases hie : i.val = 7884
  · by_cases hje : j.val = 7884
    · exact Fin.ext (hie.trans hje.symm)
    · by_cases hjo : j.val = 7885
      · have hf : fanEven side = fanOdd side := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf)
      · have hf : fanEven side = fupPrefix side ++ tailG j := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim (fup_ne_fanEven side (tailG j) hf.symm)
  · by_cases hio : i.val = 7885
    · by_cases hje : j.val = 7884
      · have hf : fanOdd side = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf.symm)
      · by_cases hjo : j.val = 7885
        · exact Fin.ext (hio.trans hjo.symm)
        · have hf : fanOdd side = fupPrefix side ++ tailG j := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailG j) hf.symm)
    · by_cases hje : j.val = 7884
      · have hf : fupPrefix side ++ tailG i = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim (fup_ne_fanEven side (tailG i) hf)
      · by_cases hjo : j.val = 7885
        · have hf : fupPrefix side ++ tailG i = fanOdd side := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailG i) hf)
        · have hf : tailG i = tailG j :=
            (String.append_right_inj (fupPrefix side)).mp
              (by simpa [labelName, hie, hio, hje, hjo] using h)
          exact tailG_inj i j hie hio hje hjo hf

end Tile.Construction.Passes.Fup.String



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalogProduction
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Labels.LabelOwnershipCBP
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipCBP

open Tile.ATAM Tile.Geometry

theorem station_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stationStringFamily side).FaceLabelsIn
        (stationAllows side) := by
  intro i e s h
  change ((Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e).map
    (Tile.Construction.Family.SelectSpelling.spell side) = some s at h
  obtain ⟨l, hl, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, l, hl, hs⟩

theorem native_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.stringFamily side).FaceLabelsIn (nativeAllows side) := by
  intro i e s h
  cases i with
  | inl i => exact Or.inl (station_sound side i e s h)
  | inr i =>
    exact Or.inr
      (Tile.Construction.Family.SelectKeyedRoute.stringFamily_faceLabelsIn side i e s h)

theorem frame_sound (side : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side) := by
  intro i e l h
  change ((Tile.Construction.Family.Select.stringFamily side).gen i
    ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side).val)).symm e)).map
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨s, native_sound side i _ s hs, hl⟩

theorem installed_sound (side : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).FaceLabelsIn
      (allows side) := by
  change (Tile.Construction.Family.Select.physicalFamily side).FaceLabelsIn (allows side)
  exact frame_sound side

end Tile.Construction.Labels.LabelOwnershipCBP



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

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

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

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem query_namespace (q : Query) :
    (querySpell q).toList[7]? = some 'r' ∨
      (querySpell q).toList[7]? = some 'e' := by
  cases q with
  | reset μ p t =>
    apply Or.inl
    dsimp only [querySpell,Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
    repeat (apply char_append)
    decide
  | tail μ p k =>
    apply Or.inl
    dsimp only [querySpell,Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat (apply char_append)
    decide
  | excursion μ p ph b f z n =>
    apply Or.inr
    dsimp only [querySpell,Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat (apply char_append)
    decide

theorem gate_namespace (μ : Mode) (p : Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

theorem separated_namespace (s : String) (c : Char)
    (hs : s.toList[7]? = some c)
    (hr : c ≠ 'r') (he : c ≠ 'e') (hn : c ≠ 'n') : Separated s := by
  constructor
  · intro q j k h
    have hsource := frame_char s k 7 c hs
    have hquery := query_namespace q
    rw [framedQuery,render_eq_frame] at h
    rcases hquery with hq | hq
    · have hq' := frame_char _ j 7 'r' hq
      rw [h,hsource] at hq'
      exact hr (Option.some.inj hq')
    · have hq' := frame_char _ j 7 'e' hq
      rw [h,hsource] at hq'
      exact he (Option.some.inj hq')
  · intro μ p j k h
    rw [render_eq_frame] at h
    have hq := frame_char _ j 7 'n' (gate_namespace μ p)
    rw [h,frame_char s k 7 c hs] at hq
    exact hn (Option.some.inj hq)

theorem bgate_launch (k : Fin 4) : Separated (Tile.Construction.Frames.FrozenBgate.bfLaunch k) := by
  apply separated_namespace _ 'B' _ (by decide) (by decide) (by decide)
  simp [Tile.Construction.Frames.FrozenBgate.bfLaunch,String.toList_append]

end Tile.Construction.Passes.Delay.DepositCatalogForeign



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

/-- Filling a `{0}`/`{1}` placeholder keeps the `c43-r1-BF0:` stem. -/
theorem cbp_fill_pre (x arg needle : String) (hn : needle = "{0}" ∨ needle = "{1}")
    (hx : Pre "c43-r1-BF0:" x) : Pre "c43-r1-BF0:" (x.replace needle arg) := by
  obtain ⟨tail, rfl⟩ := hx
  rcases hn with rfl | rfl
  · exact replace_keep _ tail _ arg (by decide) (by decide)
  · exact replace_keep _ tail _ arg (by decide) (by decide)

/-- Under the codebook certificate, every side-zero spelling the station
parser returns is in a CBP-native class. -/
theorem cbp_native_class (hcb : CBPCodebookNamespaced) (odd : Bool)
    (l : Tile.Construction.Select.Select.Label) (x : String)
    (h : nativeSpell? odd l = some x) : CBPNative x := by
  cases htpl : (if odd then oddTemplates else evenTemplates)[l.1]? with
  | none =>
    simp only [nativeSpell?, htpl] at h
    split at h
    · exact hcb.2 odd _ x h
    · contradiction
  | some t =>
    obtain ⟨arity, keyMode, template⟩ := t
    have ht := hcb.1 odd l.1 (arity, keyMode, template) htpl
    simp only [nativeSpell?, htpl] at h
    generalize (if keyMode then keyNames else stationNames) = names at h
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h
      subst x
      exact Or.inl ht
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hx
      subst x
      exact Or.inl (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
    · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
      simp only [Option.pure_def, Option.some.injEq] at hy
      subst x
      exact Or.inl (cbp_fill_pre _ arg' "{1}" (Or.inr rfl)
        (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht))
    · contradiction

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Select.SkipRows (NoByte)

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft cbp_native_class replace_keep replace_hit NoStartIn)

theorem BStem.lit {ℓ : String} (h : BSep ℓ) : BStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem BStem.append {ℓ : String} (h : BStem ℓ) (x : String) : BStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem BStem.not_BFNs {ℓ : String} (h : BStem ℓ) : ¬ BFNs ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro hb
  rcases List.prefix_or_prefix_of_prefix hb (prefix_append_str p rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

theorem DigitBF.inj {k k' : Fin 4} {ℓ : String} (h : DigitBF k ℓ) (h' : DigitBF k' ℓ) :
    k = k' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  have h1 : (bfStem ++ toString k.val).toList <+: ℓ.toList := by
    rw [hr]; exact prefix_append_str _ _
  have h2 : (bfStem ++ toString k'.val).toList <+: ℓ.toList := by
    rw [hr']; exact prefix_append_str _ _
  have hlen : (bfStem ++ toString k.val).toList.length ≤
      (bfStem ++ toString k'.val).toList.length := by
    fin_cases k <;> fin_cases k' <;> decide
  have := List.prefix_of_prefix_length_le h1 h2 hlen
  revert this
  fin_cases k <;> fin_cases k' <;> decide

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

theorem noStart_BFk_FUP0 (k : Fin 4) : NoStartIn (bfStem ++ toString k.val) "FUP0" := by
  fin_cases k <;> decide

theorem lit_two_replace_b (L p1 r1 p2 r2 : String) (hp1 : p1 ≠ "") (hp2 : p2 ≠ "")
    (h1 : NoStartIn L p1) (h2 : NoStartIn L p2) (hL : BSep L) :
    BStem ((L.replace p1 r1).replace p2 r2) := by
  rw [show L = L ++ "" from String.append_empty.symm]
  obtain ⟨t1, e1⟩ := replace_keep L "" p1 r1 hp1 h1
  rw [e1]
  obtain ⟨t2, e2⟩ := replace_keep L t1 p2 r2 hp2 h2
  rw [e2]
  exact ⟨L, t2, hL, rfl⟩

theorem sideSpell_class (k : Fin 4) (x : String) (hx : CBPNative x) :
    DigitBF k (sideSpell k x) ∨ BStem (sideSpell k x) := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · left
    have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString k.val ++ t1) =
        (bfStem ++ toString k.val) ++ t1 := by
      simp only [bfStem, ← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep (bfStem ++ toString k.val) t1 "FUP0"
      ("FUP" ++ toString k.val) (by decide) (noStart_BFk_FUP0 k)
    rw [h2]
    exact ⟨t2, rfl⟩
  · right
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString k.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString k.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString k.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString k.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact ⟨_, _, by decide, rfl⟩
  all_goals
    right
    exact lit_two_replace_b _ _ _ _ _ (by decide) (by decide) (by unfold cbpLft; decide)
      (by unfold cbpLft; decide) (by unfold cbpLft; decide)

theorem invalid_class (k : Fin 4) (n : Nat) :
    BStem (sideSpell k ("~CBP-invalid:" ++ toString n)) := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString k.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString k.val)
    (by decide) (by decide)
  rw [h2]
  exact ⟨_, _, by decide, rfl⟩

/-- **Station spellings of side `k`** are in the side-`k` namespace or separated from it
(given the codebook certificate `CBPCodebookNamespaced`). -/
theorem spell_class (hcb : CBPCodebookNamespaced) (k : Fin 4) (l : Bool × Label) :
    DigitBF k (spell k l) ∨ BStem (spell k l) := by
  unfold spell
  cases h : nativeSpell? l.1 l.2 with
  | none => exact Or.inr (invalid_class k l.2.1)
  | some x => exact sideSpell_class k x (cbp_native_class hcb l.1 l.2 x h)

/-- **Keyed-route spellings of side `k`** are in the side-`k` namespace or separated. -/
theorem route_class (k : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    DigitBF k (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) ∨
      BStem (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p) := by
  cases p
  case launch =>
    simp only [Tile.Construction.Family.SelectKeyedRoute.spell,
      Tile.Construction.Family.SelectKeyedRoute.launchSpell]
    cases key
    case align =>
      left; exact ⟨_, by simp only [bfStem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc]; rfl⟩
    case pace =>
      left; exact ⟨_, by simp only [bfStem, Tile.Construction.Seed.RootedNative.str_toString,
        String.append_assoc]; rfl⟩
    case fup =>
      right
      simp only [Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc]
      rw [← String.append_assoc (s₁ := "c43-r1-") (s₂ := "FUP"),
        show ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" by decide]
      exact BStem.append (BStem.lit (by decide)) _
    case bterm =>
      right
      simp only [Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc,
          String.empty_append]
      rw [← String.append_assoc (s₁ := "c43-r1-") (s₂ := "north[north17[base,lo["),
        show ("c43-r1-" : String) ++ "north[north17[base,lo[" = "c43-r1-north[north17[base,lo["
          by decide]
      exact BStem.append (BStem.lit (by decide)) _
  all_goals
    left
    exact ⟨_, by simp only [Tile.Construction.Family.SelectKeyedRoute.spell, bfStem,
      Tile.Construction.Seed.RootedNative.str_toString, String.append_assoc]; rfl⟩

end CBPGrammar

/-- **Every face label of the installed CBP family of side `k`** is in the side-`k`
namespace or separated from `c43-r1-BF` (frames only append). -/
theorem cbp_face_class (hcb : CBPCodebookNamespaced) (k : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).FaceLabelsIn
      (fun _ ℓ => DigitBF k ℓ ∨ BStem ℓ) := by
  intro i e l h
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound k i e l h
  have hcls : DigitBF k s ∨ BStem s := by
    rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
    · exact spell_class hcb k g
    · exact route_class k parity key p
  unfold Tile.Construction.Frames.Frozen.label
  rcases hcls with h1 | h1
  · exact Or.inl (h1.append _)
  · exact Or.inr (h1.append _)

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

theorem liftTile_comp {A B C : Type} (g : B → C) (h : A → B) (s : PhysicalTile 3 A) :
    GlueLift.liftTile g (GlueLift.liftTile h s) = GlueLift.liftTile (g ∘ h) s := by
  funext d; simp [GlueLift.liftTile, Option.map_map]

/-- The pinned renderer of an even tile is the installed even-leaf image. -/
theorem render_eq (k : Fin 4) (s : PTile) :
    renderSelect k false s = Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (GlueLift.liftTile (spell k) (GlueLift.liftTile (fun l => (false, l)) s)) := by
  rw [liftTile_comp]; rfl

/-- Rendered even tiles of the side-`k` data are installed. -/
theorem render_mem (k : Fin 4) (De Do : Data) (hcbp : Tile.Construction.Passes.Cbp.Elbow.cbp k =
    Tile.Construction.Passes.Cbp.Elbow.cbpFamily De Do)
    (s : PTile) (hs : s ∈ De.stock) :
    renderSelect k false s ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.cbp k)).stock := by
  change _ ∈ (Tile.Construction.Family.Select.physicalFamily k).stock
  rw [Tile.Construction.Family.Select.stock_physicalFamily, render_eq]
  apply Finset.mem_image_of_mem
  rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift, hcbp,
      Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
  exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem σk_opp (d : Direction 3) : (σk k d).opposite = σk k d.opposite :=
  (Geometry.QuarterTurn.rotateDirection_opposite _ d).symm

theorem render_face (s : PTile) (d : Direction 3) :
    renderSelect k false s (σk k d) =
      (s d).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) := by
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp [GlueLift.liftTile, Option.map_map, Function.comp_def]

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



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

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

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

-- source: Tile.Construction.Return.CdResidue
section

open Tile.Construction.Return.RetNativeJ (rotD)

set_option autoImplicit false

namespace Tile.Construction.Return.CdResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Return.CdCoherence

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Passes.Choice (Entry)

open Tile.ATAM.R5Service (Macro)

section Native

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem launch_fibre_repair_eq (frame s : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
        Tile.Construction.Labels.CDprime.zm
        (some (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Frames.FrozenBgateSides.totalFrame s frame)
          (Tile.Construction.Frames.FrozenBgate.bfLaunch
            (Tile.Construction.Frames.FrozenBgateSides.totalFrame s frame)))) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre
        Tile.Construction.Labels.CDprime.zm
        (some (Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Frames.FrozenBgateSides.totalFrame s frame)
          (Tile.Construction.Frames.FrozenBgate.bfLaunch
            (Tile.Construction.Frames.FrozenBgateSides.totalFrame s frame)))) := by
  apply Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
  · intro j q hj
    fin_cases j <;> cases q <;> fin_cases frame <;> fin_cases s
    all_goals first | exact absurd rfl hj | decide +kernel
  · intro j q hj
    fin_cases j <;> cases q <;> fin_cases frame <;> fin_cases s
    all_goals first | exact absurd rfl hj | decide +kernel

end Native

end Tile.Construction.Return.CdResidue



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

theorem star_singleton_retained (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String)
    (hold : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g = {t})
        (hsurvive : t ∉ E)
    (hnew : newFibre e g = ∅) : starInventory.fibre e g = {t} := by
  rw [star_fibre,hold,hnew,Finset.union_empty]
  ext u
  simp only [Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    subst u
    exact ⟨rfl,hsurvive⟩

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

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

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Select.StaticProved
section

set_option autoImplicit false

namespace Tile.Construction.Select.StaticProved

open Tile.Construction.Select.Select (Data Row)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

section GateKinds

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Slot PTile)

open Tile.Construction.Select.Confine (selPortE Fam ED rtile)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp render_eq liftTile_comp)

open Tile.Construction.Native.SelectClassifier (renderSelect)

/-- The even gate port is the framed spelling of the even launch `(5, [3])`. -/
theorem selPortE_eq (d : Fin 4) :
    selPortE d = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex (sideIdx d))
      (Tile.Construction.Family.SelectSpelling.spell (sideIdx d) (false, (5, [3]))) := by
  rw [Tile.Construction.Select.StoreSpelling.launch3_exact]
  unfold selPortE Tile.Construction.Frames.Frozen.label
  match d with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel

end GateKinds

section PathSep

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Slot Sel evalSel)

open Tile.Construction.Select.Confine (ED NoOddKeyed)

open Tile.Construction.Select.ShapeFacts (boundary)

end PathSep

end Tile.Construction.Select.StaticProved



end

-- source: Tile.Construction.Family.CodebookPremisesProved
section

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem cbpCodebookNamespaced : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Passes.Cbp.DescriptorFacts.cbpCodebookNamespaced

theorem retCodebookBF : Tile.Construction.Labels.BFNamespaceCensus.RetCodebookBF :=
  Tile.Construction.Return.DescriptorFacts.retCodebookBF

end Tile.Construction.Family.CodebookPremisesProved



end

-- source: Tile.Construction.Family.GateClosed
section

set_option autoImplicit false

namespace Tile.Construction.Family.GateClosed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The side-gate query has exactly the BF side digit of the intended SELECT. -/
theorem gate_digit (s : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.DigitBF (gateIndex s) (gateLabel s) := by
  refine ⟨":north[north17[base,lo[e,e:kH.sel,3]]]" ++
    Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Frames.FrozenBgateSides.totalFrame s
        2), ?_⟩
  fin_cases s <;> decide +kernel

theorem gate_bf (s : Fin 4) :
    Tile.Construction.Labels.BFNamespaceCensus.BFNs (gateLabel s) := by
  change Tile.Construction.Labels.SelExhaustion.BFNs (gateLabel s)
  exact (gate_digit s).BFNs

/-- A foreign H.sel port can only be on +z. A foreign H.out port
    is a different literal, even if its side digit and frame agree. -/
theorem no_foreign_gate (s : Fin 4) :
    ¬ Tile.Construction.Labels.BFNamespaceCensus.ForeignBF Tile.Construction.Labels.CDprime.zm
        (gateLabel s) := by
  rintro ⟨d, frame, tail, htail, hlabel, hdir⟩
  simp only [Tile.Construction.Labels.BFNamespaceCensus.bfTails, List.mem_cons,
    List.not_mem_nil, or_false] at htail
  rcases htail with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show Tile.Construction.Labels.CDprime.zm ≠ Tile.Checker.TreeStock.zp from by decide)
      (hdir (by decide))
  · exact (show Tile.Construction.Labels.CDprime.zm ≠ Tile.Checker.TreeStock.zp from by decide)
      (hdir (by decide))
  all_goals
    fin_cases s <;> fin_cases d <;> fin_cases frame <;>
      exact absurd hlabel (by decide +kernel)

/-- A proved BF namespace census excludes the gate query on -z. -/
theorem empty_of_census (s : Fin 4) (F : Family String)
    (h : Tile.Construction.Labels.BFNamespaceCensus.BFCensus F) :
    F.fibre Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro t ht he
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact no_foreign_gate s
    (h i Tile.Construction.Labels.CDprime.zm (gateLabel s) he (gate_bf s))

/-- Every non-CBP family is excluded, including the generated Q6E,
    RET and RET_SIDE families. The BF census performs the exhaustive
    case split over all 21 semantic family constructors. -/
theorem non_cbp_fibre_empty (s : Fin 4) (f : Tile.Construction.Labels.Inventory.Fam)
    (hf : ∀ k : Fin 4, f ≠ .cbp k) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre
      Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) = ∅ := by
  exact empty_of_census s _
    (Tile.Construction.Labels.BFNamespaceCensus.bf_census
      Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF
      Tile.Construction.Family.CodebookPremisesProved.retCodebookBF f hf)

/-- A CBP family with a different side digit is excluded by
    the proved CBP codebook namespace grammar. -/
theorem other_cbp_fibre_empty (s k : Fin 4) (hk : k ≠ gateIndex s) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).fibre
      Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro t ht he
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hclass :=
    Tile.Construction.Labels.SelExhaustion.cbp_face_class
      Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced
      k i Tile.Construction.Labels.CDprime.zm (gateLabel s) he
  rcases hclass with hd | hs
  · exact hk (Tile.Construction.Labels.SelExhaustion.DigitBF.inj hd (gate_digit s))
  · exact hs.not_BFNs (gate_digit s).BFNs

/-- Exhaustive hrest: all 100 non-owning semantic family entries
    have empty gate fibre, with no unproved codebook premise. -/
theorem other_family_fibre_empty (s : Fin 4) (f : Tile.Construction.Labels.Inventory.Fam)
    (hf : f ≠ .cbp (gateIndex s)) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre
      Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) = ∅ := by
  by_cases hcb : ∃ k : Fin 4, f = .cbp k
  · obtain ⟨k, rfl⟩ := hcb
    apply other_cbp_fibre_empty s k
    intro hk
    exact hf (congrArg Tile.Construction.Labels.Inventory.Fam.cbp hk)
  · exact non_cbp_fibre_empty s f (by
      intro k hk
      exact hcb ⟨k, hk⟩)

theorem source_header_mem (k : Fin 4) :
    (Tile.Construction.Family.FamNativeSelected2.evenTable k).base.data.luTile
      (Tile.Construction.Family.FamNativeSelected2.evenTable k).selS ∈
      (Tile.Construction.Family.Select.evenData k).stock := by
  have h := (Tile.Construction.Family.FamNativeSelected2.evenTable k).base.wf.luTile_mem
    (Tile.Construction.Family.FamNativeSelected2.evenTable k).selS.val
    (Tile.Construction.Family.FamNativeSelected2.evenTable k).selS.isLt
  fin_cases k <;> exact h

/-- The four INSTALLED even SELECT tables use source state 3,
    not the unrelated legacy B2 state 305. -/
theorem four_source_launch_faces (k : Fin 4) :
    ((Tile.Construction.Family.FamNativeSelected2.evenTable k).base.data.luTile
      (Tile.Construction.Family.FamNativeSelected2.evenTable k).selS)
      Tile.Construction.Select.Select.zm = some (5, [3]) := by
  fin_cases k <;> rfl

theorem render_header_face (k : Fin 4) :
    Tile.Construction.Native.SelectClassifier.renderSelect k false
      ((Tile.Construction.Family.FamNativeSelected2.evenTable k).base.data.luTile
        (Tile.Construction.Family.FamNativeSelected2.evenTable k).selS)
        Tile.Construction.Labels.CDprime.zm =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          k)
        (Tile.Construction.Family.SelectSpelling.spell k (false, (5, [3])))) := by
  unfold Tile.Construction.Native.SelectClassifier.renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  have hz :
      (FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            k).val)).symm
        Tile.Construction.Labels.CDprime.zm = Tile.Construction.Select.Select.zm := by
    fin_cases k <;> rfl
  rw [hz, GlueLift.liftTile_apply, four_source_launch_faces k]
  rfl

/-- The actual side gate and the SELECT confinement query agree. -/
theorem label_eq_selPort (s : Fin 4) :
    gateLabel s = Tile.Construction.Select.Confine.selPortE ((2 : Fin 4) + s) := by
  fin_cases s <;> decide +kernel

theorem header_face (s : Fin 4) :
    gateHeader s Tile.Construction.Labels.CDprime.zm = some (gateLabel s) := by
  unfold gateHeader
  rw [render_header_face (gateIndex s)]
  -- The imported equality uses the expanded sideIdx; align that
  -- notation with the local gateIndex without a brittle rewrite.
  have hspell :
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          (gateIndex s))
        (Tile.Construction.Family.SelectSpelling.spell (gateIndex s) (false, (5, [3]))) =
      Tile.Construction.Select.Confine.selPortE ((2 : Fin 4) + s) := by
    simpa only [gateIndex] using
      (Tile.Construction.Select.StaticProved.selPortE_eq ((2 : Fin 4) + s)).symm
  exact congrArg some (hspell.trans (label_eq_selPort s).symm)

theorem header_cbp_stock (s : Fin 4) :
    gateHeader s ∈ (Tile.Construction.Family.Select.physicalFamily (gateIndex s)).stock := by
  have h := Tile.Construction.Labels.SelExhaustion.render_mem
    (gateIndex s) (Tile.Construction.Family.Select.evenData (gateIndex s))
    (Tile.Construction.Family.Select.oddData (gateIndex s))
    (Tile.Construction.Family.Select.cbp_data (gateIndex s))
    ((Tile.Construction.Family.FamNativeSelected2.evenTable (gateIndex s)).base.data.luTile
      (Tile.Construction.Family.FamNativeSelected2.evenTable (gateIndex s)).selS)
    (source_header_mem (gateIndex s))
  exact h

theorem header_inventory_stock (s : Fin 4) :
    gateHeader s ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.cbp (gateIndex s), ?_⟩
  change gateHeader s ∈ (Tile.Construction.Family.Select.physicalFamily (gateIndex s)).stock
  exact header_cbp_stock s

/-- The original gate singleton equation, every one of the four
    installed sides, from explicit owning and nonowning families. -/
theorem gateLaunchSide_all (s : Fin 4) :
    Tile.Construction.Native.GateFibre4.GateLaunchSide s := by
  unfold Tile.Construction.Native.GateFibre4.GateLaunchSide
  change Tile.Construction.Labels.Inventory.r5Inventory.fibre Tile.Construction.Labels.CDprime.zm
    (some (gateLabel s)) = {gateHeader s}
  apply Finset.ext
  intro t
  constructor
  · intro ht
    obtain ⟨hstock, hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp ht
    obtain ⟨f, hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hstock
    have hmem : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre
        Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf, hface⟩
    by_cases hown : f = .cbp (gateIndex s)
    · subst f
      change t ∈ (Tile.Construction.Family.Select.physicalFamily (gateIndex s)).fibre
        Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) at hmem
      rw [owning_cbp_fibre s] at hmem
      exact hmem
    · rw [other_family_fibre_empty s f hown] at hmem
      exact (Finset.notMem_empty t hmem).elim
  · intro ht
    have heq : t = gateHeader s := Finset.mem_singleton.mp ht
    subst t
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨header_inventory_stock s, header_face s⟩

/-- The P5 seam repair preserves each of these four launch fibres. -/
theorem repaired_gate_fibre (s : Fin 4) :
    Tile.Construction.Platform.TileNumbering.installedInventory.fibre
        Tile.Construction.Labels.CDprime.zm
      (some (gateLabel s)) = {gateHeader s} := by
  calc
    _ = Tile.Construction.Labels.Inventory.r5Inventory.fibre Tile.Construction.Labels.CDprime.zm
          (some (gateLabel s)) :=
      Tile.Construction.Return.CdResidue.launch_fibre_repair_eq 2 s
    _ = {gateHeader s} := gateLaunchSide_all s

end Tile.Construction.Family.GateClosed



end

-- source: Tile.Construction.Orientation.SelectHeadSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeadSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.Fibres

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- Four literal-entry projections, followed by the already certified template
lookup and the structural side-replacement theorem. -/
theorem output_spell (k c : Fin 4) :
    Tile.Construction.Family.SelectSpelling.spell k (false, (c.val, [])) =
      "c43-r1-" ++ ("BF" ++ toString k.val) ++ ":edge" ++
        ("[tail,e,0]#" ++ outputKey c) := by
  let tail : String := ":edge" ++ ("[tail,e,0]#" ++ outputKey c)
  let entry : Tile.Construction.Select.SpellInj.TEntry := ⟨0, false, outputChars c, [], []⟩
  have hentry : Tile.Construction.Select.SpellInj.injTbl[c.val]? = some entry := by
    fin_cases c <;> rfl
  have hok := Tile.Construction.Select.SpellInj.entries_ok entry (List.mem_of_getElem? hentry)
  have hf := Tile.Construction.Select.SpellInj.tail_facts entry hok "" ""
    (Tile.Construction.Select.SpellInj.nameP_empty _) (Tile.Construction.Select.SpellInj.nameP_empty
        _)
  have htail : Tile.Construction.Select.SpellInj.tailS entry "" "" = tail := by
    change String.ofList (outputChars c) = tail
    apply String.toList_injective
    simp only [String.toList_ofList, tail, String.toList_append]
    fin_cases c <;> simp [outputChars, outputKey]
  have ht : Tile.Construction.Family.SelectSpelling.evenTemplates[c.val]? =
      some (0, false, "c43-r1-BF0" ++ tail) := by
    have ht' : Tile.Construction.Family.SelectSpelling.evenTemplates[c.val]? =
        some (entry.ar, entry.km, entry.tmpl) := by
      simpa only [Nat.zero_add, decide_eq_true_eq] using
        (Tile.Construction.Select.StoreSpelling.allIdx_get _ 0
            Tile.Construction.Select.SpellInj.injTbl c.val entry
          Tile.Construction.Select.SpellInj.tbl_ok.2.2 hentry)
    change Tile.Construction.Family.SelectSpelling.evenTemplates[c.val]? =
      some (0, false, "c43-r1-BF0" ++ Tile.Construction.Select.SpellInj.tailS entry "" "") at ht'
    rwa [htail] at ht'
  have hn : Tile.Construction.Family.SelectSpelling.nativeSpell? false (c.val, []) =
      some ("c43-r1-BF0" ++ tail) := by
    have ht' : (if false = true then Tile.Construction.Family.SelectSpelling.oddTemplates
        else Tile.Construction.Family.SelectSpelling.evenTemplates)[c.val]? =
          some (0, false, "c43-r1-BF0" ++ tail) := ht
    unfold Tile.Construction.Family.SelectSpelling.nativeSpell?
    generalize (if false = true then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates) = T at ht' ⊢
    generalize (if false = true then Tile.Construction.Family.SelectSpelling.oddPrivate
      else Tile.Construction.Family.SelectSpelling.evenPrivate) = P
    dsimp only
    rw [ht'] <;> rfl
  change Tile.Construction.Family.SelectSpelling.sideSpell k
    ((Tile.Construction.Family.SelectSpelling.nativeSpell? false (c.val, [])).getD _) = _
  rw [hn, Option.getD_some]
  have hs := Tile.Construction.Select.SpellInj.side_tail k _ hf.1 hf.2.1 hf.2.2
  rw [htail] at hs
  simpa only [tail, String.append_assoc] using hs

end Tile.Construction.Orientation.SelectHeadSeparation



end

-- source: Tile.Construction.Orientation.SelectKeyedTail
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Orientation.SelectKeyedFibre

open Tile.Construction.Labels.SelExhaustion (σk σk_opp σk_symm)

namespace KR

end KR

/-- The source role receiving tailEdge zero from below is exactly tailRest
zero. The impossible producing alternative points upward. -/
theorem tail_zero_role (r : KR.Role)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces r
      Tile.Construction.Select.Select.zm = some (.tailEdge 0)) :
    r = .tailRest 0 := by
  have hs := Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r)
      Tile.Construction.Select.Select.zm (.tailEdge 0) h
  rcases hs with ⟨hr, _⟩ | he
  · change Tile.Construction.Passes.Out.BtermLiftJ.RT.role r =
      Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.tailRest 0) at hr
    exact Tile.Construction.Passes.Out.BtermLiftJ.RT.role.inj hr
  · change Tile.Construction.Select.Select.zm = Tile.Construction.Select.Select.zp at he
    have hsign := congrArg Direction.sign he
    cases hsign

end Tile.Construction.Orientation.SelectKeyedTail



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

-- source: Tile.Construction.Orientation.Gates
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Gates

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

theorem rotation_zp (turn : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        zp = zp := by
  generalize Tile.Construction.Native.QT.rhoPow turn.val = q
  cases q <;> rfl

theorem source_support (turn : Fin 4) (e : Direction 3)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey turn e ≠ none) : e = yp ∨ e = zp := by
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Frames.FrozenBgate.sourceKey,
        Tile.Construction.Family.FamiliesSmall.mk,xm,xp,ym,yp,zm,zp]

theorem support (turn : Fin 4) (e : Direction 3)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey turn e ≠ none) : e = input turn ∨ e =
        zp := by
  have hsource : Tile.Construction.Frames.FrozenBgate.sourceKey turn
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          turn.val)).symm e) ≠ none :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none
        (Tile.Construction.Frames.Frozen.label turn) _).mp h
  rcases source_support turn _ hsource with hi | ho
  · exact Or.inl (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) hi
      simpa only [Equiv.apply_symm_apply,input] using he)
  · exact Or.inr (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) ho
      simpa only [Equiv.apply_symm_apply,rotation_zp] using he)

/-- The full input fibre is left unrestricted; the sole non-input contact
is the precise upward SELECT launch query to be resolved by the CBP package. -/
theorem positive_contact (turn : Fin 4) (tile : PhysicalTile 3 String)
    (e : Direction 3)
    (hstock : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.FrozenBgate.frameKey turn) tile e) :
    (e = input turn ∧ ∃ label : String,
      Tile.Construction.Frames.FrozenBgate.frameKey turn (input turn) = some label ∧
      tile (input turn).opposite = some label) ∨
    (e = zp ∧ tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some
          (Tile.Construction.Frames.Frozen.label turn (Tile.Construction.Frames.FrozenBgate.bfLaunch
          turn)))) := by
  obtain ⟨label,hsource,hother⟩ := positive_faces _ _ _ hpositive
  have hnonblank : Tile.Construction.Frames.FrozenBgate.frameKey turn e ≠ none := by
    rw [hsource]
    exact Option.some_ne_none label
  rcases support turn e hnonblank with hi | ho
  · exact Or.inl ⟨hi,label,by simpa only [hi] using hsource,
      by simpa only [hi] using hother⟩
  · subst e
    have heq : label = Tile.Construction.Frames.Frozen.label turn
        (Tile.Construction.Frames.FrozenBgate.bfLaunch turn) :=
      Option.some.inj (hsource.symm.trans (Tile.Construction.Frames.FrozenBgate.frameKey_launch
          turn))
    refine Or.inr ⟨rfl,?_⟩
    have hopposite : (zp : Direction 3).opposite = zm := rfl
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr
        ⟨hstock,by simpa only [heq,hopposite] using hother⟩

end Tile.Construction.Orientation.Gates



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

theorem side_support (side turn : Fin 4) (e : Direction 3)
    (h : Tile.Construction.Frames.FrozenBgateSides.key side turn e ≠ none) :
    e = Tile.Construction.Frames.FrozenBgateSides.inputDir side turn ∨ e = zp := by
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side turn
  · exact Or.inl he
  · rw [Tile.Construction.Frames.FrozenBgateSides.key_other side turn e he] at h
    exact Tile.Construction.Orientation.Gates.support
      (Tile.Construction.Frames.FrozenBgateSides.totalFrame side turn) e h

end Tile.Construction.Orientation.Retention



end

-- source: Tile.Construction.Orientation.GateContacts
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.GateContacts

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

theorem totalFrame_eq_add (side outer : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer = side + outer := rfl

/-- Parameterized change of origin for the existing four-side theorem. -/
theorem shifted_frame (turn : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.totalFrame (turn + 2) 2 = turn := by
  have htwo : (2 : Fin 4) + 2 = 0 := rfl
  rw [totalFrame_eq_add, add_assoc, htwo, add_zero]

theorem shifted_turn (turn : Fin 4) : (2 : Fin 4) + (turn + 2) = turn := by
  calc
    (2 : Fin 4) + (turn + 2) = turn + ((2 : Fin 4) + 2) := by ac_rfl
    _ = turn := by
      rw [show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

/-- Closed owning-source theorem; no global stock computation is introduced. -/
theorem owning_fibre (turn : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily (Tile.Construction.Seed.MacroSeedLane.sideIdx
        turn)).fibre zm
      (some (launchLabel turn)) = {header turn} := by
  have h := Tile.Construction.Family.GateClosed.owning_cbp_fibre (turn + 2)
  -- Keep the complete dependent header projection behind a single function.
  change (Tile.Construction.Family.Select.physicalFamily
      (Tile.Construction.Seed.MacroSeedLane.sideIdx ((2 : Fin 4) + (turn + 2)))).fibre zm
    (some (launchLabel (Tile.Construction.Frames.FrozenBgateSides.totalFrame (turn + 2) 2))) =
      {header ((2 : Fin 4) + (turn + 2))} at h
  rw [shifted_frame turn, shifted_turn turn] at h
  exact h

theorem U5_fibre (turn : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre zm
      (some (launchLabel turn)) = {header turn} := by
  have h := Tile.Construction.Family.GateClosed.repaired_gate_fibre (turn + 2)
  change Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre zm
    (some (launchLabel (Tile.Construction.Frames.FrozenBgateSides.totalFrame (turn + 2) 2))) =
      {header ((2 : Fin 4) + (turn + 2))} at h
  rw [shifted_frame turn, shifted_turn turn] at h
  exact h

theorem header_owning (turn : Fin 4) :
    header turn ∈
      (Tile.Construction.Family.Select.physicalFamily (Tile.Construction.Seed.MacroSeedLane.sideIdx
          turn)).stock := by
  have hm : header turn ∈
      (Tile.Construction.Family.Select.physicalFamily (Tile.Construction.Seed.MacroSeedLane.sideIdx
          turn)).fibre zm
        (some (launchLabel turn)) := by
    rw [owning_fibre]
    exact Finset.mem_singleton_self _
  exact (Tile.Construction.Family.Family.mem_fibre.mp hm).1

/-- Source-family exclusion, not a family-disjointness assumption. -/
theorem header_not_E (turn : Fin 4) : header turn ∉ E := by
  intro hE
  obtain ⟨e, mode, parity, phase, bit, first, final, index, frame, hface⟩ :=
    Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ hE
  have hm : header turn ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.cbp (Tile.Construction.Seed.MacroSeedLane.sideIdx turn))).fibre e
      (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
        (.excursion mode parity phase bit first final index) frame)) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨header_owning turn, hface⟩
  have hempty :=
    (Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign
      (.cbp (Tile.Construction.Seed.MacroSeedLane.sideIdx turn)) trivial).1
      (.excursion mode parity phase bit first final index) frame e
  rw [hempty] at hm
  exact Finset.notMem_empty _ hm

theorem launch_first (turn : Fin 4) :
    (launchLabel turn).toList[0]? = some 'c' := by
  apply Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char
  unfold Tile.Construction.Frames.FrozenBgate.bfLaunch
  repeat (apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append)
  rfl

theorem fresh_ne_launch (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (frame turn : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a frame ≠
        launchLabel turn := by
  intro heq
  have hchar := congrArg (fun text : String => text.toList[0]?) heq
  rw [freshRendered_first, launch_first] at hchar
  have hnat := congrArg Char.toNat (Option.some.inj hchar)
  cases hnat

theorem reset_ne_launch (a : Params) (frame turn : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
      (.resetStart a.1 a.2.1 (.live (key a))) frame ≠ launchLabel turn := by
  rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset]
  exact (Tile.Construction.Passes.Delay.DepositCatalogForeign.bgate_launch turn).1
    (.reset a.1 a.2.1 (.live (key a))) frame turn

/-- The two actual final handoffs are a tail query or a normalized TRAVEL
launch. Their source labels are disjoint from the BF SELECT launch. -/
theorem final_ne_launch (a : Params) (frame turn : Fin 4)
    (d : Direction 3) (label : Tile.Construction.Passes.Delay.Core.Label)
    (hfinal : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
      some (d, label)) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered label frame ≠
        launchLabel turn := by
  obtain ⟨phase, bit, first, final, hkey⟩ := key_deposit a
  rw [hkey] at hfinal
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
    have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
    dsimp only [Prod.snd] at hlabel
    rw [← hlabel, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    exact (Tile.Construction.Passes.Delay.DepositCatalogForeign.bgate_launch turn).1
      (.tail a.1 a.2.1 (.deposit phase bit first false)) frame turn
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
    have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
    dsimp only [Prod.snd] at hlabel
    rw [← hlabel, Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    exact (Tile.Construction.Passes.Delay.DepositCatalogForeign.bgate_launch turn).2
      a.1 (uniformLaunch a.2.1 phase) ((1 : Fin 4) + frame) turn

/-- Stronger than the required -z exclusion: no new deposit face has this
BF label, at any source frame or query frame. -/
theorem newTile_ne_launch (a : Params) (frame turn : Fin 4)
    (i : Fin (newPoints a).length) (e : Direction 3) :
    newTile a frame i e ≠ some (launchLabel turn) := by
  intro hface
  rcases newTile_boundary_or_fresh a frame i e (launchLabel turn) hface with
    ⟨_, _, hreset⟩ | ⟨n, hfresh⟩ | ⟨d, label, hfinal, _, hboundary⟩
  · exact reset_ne_launch a frame turn hreset.symm
  · exact fresh_ne_launch (fields a n) frame turn hfresh.symm
  · exact final_ne_launch a frame turn d label hfinal hboundary.symm

theorem new_fibre_empty (turn : Fin 4) (e : Direction 3) :
    newFibre e (some (launchLabel turn)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro tile htile
  obtain ⟨hN, hface⟩ := (mem_newFibre _ _ tile).mp htile
  obtain ⟨a, frame, i, rfl⟩ := (mem_N_iff tile).mp hN
  exact newTile_ne_launch a frame turn i e hface

/-- The exact repaired full-stock launch fibre is unconditional. -/
theorem star_fibre (turn : Fin 4) :
    starInventory.fibre zm (some (launchLabel turn)) = {header turn} :=
  Tile.Construction.Passes.Delay.DepositRepairFibres.star_singleton_retained zm _ _
    (U5_fibre turn) (header_not_E turn) (new_fibre_empty turn zm)

/-- Every positive contact of the actual plain gate is its input or the
unique installed even SELECT child. The receiver ranges over the full U*. -/
theorem bgate_positive_contact (turn : Fin 4) (tile : PhysicalTile 3 String)
    (e : Direction 3) (hstock : tile ∈ starInventory.stock)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.FrozenBgate.frameKey turn) tile e) :
    (e = Tile.Construction.Orientation.Gates.input turn ∧ ∃ label : String,
      Tile.Construction.Frames.FrozenBgate.frameKey turn
          (Tile.Construction.Orientation.Gates.input turn) = some label ∧
      tile (Tile.Construction.Orientation.Gates.input turn).opposite = some label) ∨
    (tile = (childRole turn).val ∧ e.opposite = childPred turn) := by
  rcases Tile.Construction.Orientation.Gates.positive_contact turn tile e hstock hpositive with
    hinput | ⟨he, hfibre⟩
  · exact Or.inl hinput
  · change tile ∈ starInventory.fibre zm (some (launchLabel turn)) at hfibre
    rw [star_fibre] at hfibre
    exact Or.inr ⟨Finset.mem_singleton.mp hfibre, by rw [he] <;> rfl⟩

/-- The side gate's input label keeps the outer frame. Its child is indexed
by the source-defined total physical frame, never by the outer frame alone. -/
theorem bgate_side_positive_contact (side outer : Fin 4)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (hstock : tile ∈ starInventory.stock)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.FrozenBgateSides.key side outer) tile e) :
    (e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer ∧ ∃ label : String,
      Tile.Construction.Frames.FrozenBgateSides.key side outer
          (Tile.Construction.Frames.FrozenBgateSides.inputDir side outer) =
        some label ∧
      tile (Tile.Construction.Frames.FrozenBgateSides.inputDir side outer).opposite = some label) ∨
    (tile = (childRole (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer)).val ∧
      e.opposite = childPred (Tile.Construction.Frames.FrozenBgateSides.totalFrame side
          outer)) := by
  obtain ⟨label, hsource, hother⟩ := positive_faces _ _ _ hpositive
  have hnonblank : Tile.Construction.Frames.FrozenBgateSides.key side outer e ≠ none := by
    rw [hsource]
    exact Option.some_ne_none label
  rcases Tile.Construction.Orientation.Retention.side_support side outer e hnonblank with hi | ho
  · exact Or.inl ⟨hi, label, by simpa only [hi] using hsource,
      by simpa only [hi] using hother⟩
  · subst e
    have heq : label = launchLabel (Tile.Construction.Frames.FrozenBgateSides.totalFrame side
        outer) :=
      Option.some.inj
        (hsource.symm.trans (Tile.Construction.Frames.FrozenBgateSides.key_launch side outer))
    have hopposite : (zp : Direction 3).opposite = zm := rfl
    have hfibre : tile ∈ starInventory.fibre zm
        (some (launchLabel (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer))) :=
      Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hstock, by
          simpa only [heq, hopposite] using hother⟩
    rw [star_fibre] at hfibre
    exact Or.inr ⟨Finset.mem_singleton.mp hfibre, rfl⟩

end Tile.Construction.Orientation.GateContacts



end

-- source: Tile.Construction.Passes.Cbp.FupFace
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FupFace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.FNs (HU)

open Tile.Construction.Seed.RootedNative (Pre cbp_fill_pre replace_hit replace_keep)

/-- The template branch of `Tile.Construction.Seed.RootedNative.cbp_native_class`: a code with an
existing template spells in the `c43-r1-BF0:` namespace. -/
theorem template_pre (odd : Bool) (l : Label)
    (hlt : l.1 < (if odd then oddTemplates else evenTemplates).size) (x : String)
    (h : nativeSpell? odd l = some x) : Pre "c43-r1-BF0:" x := by
  have htpl : (if odd then oddTemplates else evenTemplates)[l.1]? =
      some ((if odd then oddTemplates else evenTemplates)[l.1]'hlt) :=
    Array.getElem?_eq_getElem hlt
  generalize (if odd then oddTemplates else evenTemplates)[l.1]'hlt = t at htpl
  obtain ⟨arity, keyMode, template⟩ := t
  have ht := Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced.1 odd l.1
      (arity, keyMode, template) htpl
  simp only [nativeSpell?, htpl] at h
  generalize (if keyMode then keyNames else stationNames) = names at h
  split at h
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst x
    exact ht
  · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at hx
    subst x
    exact cbp_fill_pre template arg "{0}" (Or.inl rfl) ht
  · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
    simp only [Option.pure_def, Option.some.injEq] at hy
    subst x
    exact cbp_fill_pre _ arg' "{1}" (Or.inr rfl) (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
  · contradiction

theorem sideSpell_bf (d : Fin 4) (t : String) :
    ∃ r, sideSpell d ("c43-r1-BF0:" ++ t) = "c43-r1-B" ++ r := by
  unfold sideSpell
  have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
    simp only [← String.append_assoc]; rfl
  rw [h0]
  obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
      "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
    simp only [← String.append_assoc]; rfl
  rw [h1']
  exact replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
    ("FUP" ++ toString d.val) (by decide) (by decide)

theorem sideSpell_invalid (d : Fin 4) (n : Nat) :
    ∃ r, sideSpell d ("~CBP-invalid:" ++ toString n) = "~CBP-invalid:" ++ r := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  exact replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val) (by decide) (by decide)

/-- **A station label of CBP is not in the FUP namespace**, in any frame. -/
theorem station_not_hu (d : Fin 4) (i : (Tile.Construction.Passes.Cbp.Elbow.cbp d).Index)
    (e : Direction 3)
    (l : Bool × Label) (h : (Tile.Construction.Passes.Cbp.Elbow.cbp d).gen i e = some l)
        (j : Fin 4) :
    ¬ HeadIn HU (Tile.Construction.Frames.Frozen.label j (spell d l)) := by
  have hlt := station_class_lt d i e l h
  unfold spell Tile.Construction.Frames.Frozen.label
  cases hs : nativeSpell? l.1 l.2 with
  | none =>
    obtain ⟨r, hr⟩ := sideSpell_invalid d l.2.1
    simp only [Option.getD_none]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)
  | some x =>
    obtain ⟨t, rfl⟩ := template_pre l.1 l.2 hlt x hs
    obtain ⟨r, hr⟩ := sideSpell_bf d t
    simp only [Option.getD_some]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)

/-- A quarter turn about the `z` axis fixes `+z`. -/
theorem symm_zp : ∀ (j : Fin 4) (e : Direction 3),
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e = zp → e = zp := by
  decide

/-- **A route label of CBP in the FUP namespace is the `fup` launch on `+z`.** -/
theorem route_hu (side : Fin 4) (e : Direction 3) (s : String)
    (h : Tile.Construction.Family.SelectKeyedRoute.baseAllows side e s) (j : Fin 4)
    (hL : HeadIn HU (Tile.Construction.Frames.Frozen.label j s)) :
    e = zp ∧ ∃ parity, s = Tile.Construction.Family.SelectKeyedRoute.launchSpell side
        parity .fup := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  obtain ⟨parity, key, p, hpf, hl⟩ := h
  by_cases hp : p = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst hp
    have he : e = zp := hpf
    refine ⟨he, parity, ?_⟩
    cases key with
    | fup => exact hl.symm
    | align =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.al,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
    | pace =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.pa,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
    | bterm =>
      exfalso
      have hl' : s = "c43-r1-north[north17[base,lo[" ++
          (Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kLFT1.H,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp [String.append_assoc, htoString]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
  · exfalso
    have hl' : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
              [String.append_assoc, htoString]
    rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
    exact not_headIn_of_sep (by decide) hL

/-- **A CBP tile presents a FUP-namespace label only on `+z`, and only as the framed `kFUP.1`
route launch of its own side.** -/
theorem cbp_hu (side : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Inv.family (.cbp side)).stock) (e : Direction 3) (L : String)
    (h : t e = some L) (hL : HeadIn HU L) :
    e = zp ∧ ∃ parity, L = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨s, hs, rfl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e L h
  rcases hs with ⟨i', l, hl, rfl⟩ | hs
  · exact (station_not_hu side i' _ l hl _ hL).elim
  · obtain ⟨he, parity, rfl⟩ := route_hu side _ s hs _ hL
    exact ⟨symm_zp _ e he, parity, rfl⟩

end Tile.Construction.Passes.Cbp.FupFace



end

-- source: Tile.Construction.Passes.Fup.Contact
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Contact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Fup.Check

open Tile.Construction.Family.FNs (HU HA)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows tileSet)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Passes.Fup.PieceGenerated.tileRows

theorem fupTile_apply (s : Fin 4) (k : Nat) (e : Direction 3) :
    fupTile s k e = ((rowTile k ((R s).symm e)).map (Tile.Construction.Passes.Fup.String.labelName
        s)).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
          s)) := by
  simp only [fupTile, R, Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply]

theorem R_symm_zm : ∀ s : Fin 4, (R s).symm ⟨2, .negative⟩ = ⟨2, .negative⟩ := by decide

theorem nth_eq {α : Type} : ∀ (l : List α) (k : Nat) (a : α) (h : k < l.length),
    nth l k a = l[k]
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, a, h => nth_eq xs k a (by simpa using h)

/-- **Every tile of the installed FUP family of side `s` is `fupTile s k` for a row `k < 7884`.** -/
theorem mem_fup_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fup s)).stock) : ∃ k, k < 7884 ∧ u = fupTile s k := by
  change u ∈ (Tile.Construction.Passes.Fup.String.family s).stock at hu
  rw [Tile.Construction.Passes.Fup.String.family, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Passes.Fup.String.sourceFamily, Tile.Construction.Family.Family.stock_map,
    Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
        Tile.Construction.Family.Family.stock_ofFinset] at hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hset, hex⟩ := Finset.mem_sdiff.mp ht0
  have hset' : t0 ∈ (tileRows.map TileRow.toPhysical).toFinset := hset
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hset')
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hr
  have hlen : tileRows.length = 7886 := Tile.Construction.Passes.Fup.PieceGenerated.tileRows_length
  have hk7 : k < 7884 := by
    by_contra hge
    apply hex
    change r.toPhysical ∈ ((tileRows.drop 7884).map TileRow.toPhysical).toFinset
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, ?_, rfl⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7884 ≤ k)
    refine List.mem_iff_getElem.mpr ⟨m, by rw [List.length_drop, hlen]; omega, ?_⟩
    rw [List.getElem_drop]
    exact hkr
  refine ⟨k, hk7, ?_⟩
  unfold fupTile rowTile
  rw [nth_eq tileRows k blank hk, hkr]

theorem sideText_pos : ∀ s : Fin 4, 0 < (Tile.Construction.Passes.Fup.String.sideText
    s).toList.length := by decide

theorem sideText_head_inj : ∀ s s' : Fin 4,
    (Tile.Construction.Passes.Fup.String.sideText s).toList[0]? =
        (Tile.Construction.Passes.Fup.String.sideText s').toList[0]? → s = s' := by
  decide

/-- Every FUP label is a ten-character head, the side digit, and a tail. -/
theorem labelName_split (s : Fin 4) (c : Fin 7888) :
    ∃ H r, Tile.Construction.Passes.Fup.String.labelName s c = H ++
        (Tile.Construction.Passes.Fup.String.sideText s ++ r) ∧
      (H = "c43-r1-FUP" ∨ H = "c43-r1-FAN") := by
  unfold Tile.Construction.Passes.Fup.String.labelName Tile.Construction.Passes.Fup.String.fanEven
      Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    Tile.Construction.Passes.Fup.String.fupPrefix
  split_ifs
  · exact ⟨"c43-r1-FAN", ":" ++ ("north[north17[base,lo[e,e:kFAN" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]")), by
          simp only [String.append_assoc], Or.inr rfl⟩
  · exact ⟨"c43-r1-FAN", ":" ++ ("north[north17[base,lo[o,o:kFAN" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ".14,3]]]")), by
          simp only [String.append_assoc], Or.inr rfl⟩
  · exact ⟨"c43-r1-FUP", ":" ++ Tile.Construction.Passes.Fup.G4Spell.tailG c, by
      simp only [String.append_assoc],
      Or.inl rfl⟩

/-- Position 10 of a framed FUP label is the side digit. -/
theorem char10 (H r x : String) (hH : H.toList.length = 10) (s : Fin 4) :
    (H ++ (Tile.Construction.Passes.Fup.String.sideText s ++ r) ++ x).toList[10]? =
        (Tile.Construction.Passes.Fup.String.sideText s).toList[0]? := by
  simp only [String.toList_append, List.append_assoc]
  rw [List.getElem?_append_right (by omega), hH, Nat.sub_self,
    List.getElem?_append_left (sideText_pos s)]

theorem head_len {H : String} (h : H = "c43-r1-FUP" ∨ H = "c43-r1-FAN") : H.toList.length = 10 := by
  rcases h with rfl | rfl <;> decide

/-- **Framed FUP labels determine side and label.** -/
theorem fupLabel_inj (s s' : Fin 4) (c c' : Fin 7888)
    (h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame s')
        (Tile.Construction.Passes.Fup.String.labelName s' c') =
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame s)
          (Tile.Construction.Passes.Fup.String.labelName s c)) :
    s' = s ∧ c' = c := by
  obtain ⟨H, r, hHr, hH⟩ := labelName_split s c
  obtain ⟨H', r', hHr', hH'⟩ := labelName_split s' c'
  have hs : s' = s := by
    have h10 := congrArg (fun x : String => x.toList[10]?) h
    simp only [Tile.Construction.Frames.Frozen.label, hHr, hHr'] at h10
    rw [char10 _ _ _ (head_len hH'), char10 _ _ _ (head_len hH)] at h10
    exact sideText_head_inj _ _ h10
  subst hs
  exact ⟨rfl, Tile.Construction.Passes.Fup.String.labelName_injective s'
      (Tile.Construction.Frames.Frozen.label_injective _ h)⟩

theorem labelName_hu (s : Fin 4) (c : Fin 7888) (hc : ¬ (c.val = 7884 ∨ c.val = 7885))
    (j : Fin 4) : HeadIn HU (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Fup.String.labelName s c)) := by
  have hl : Tile.Construction.Passes.Fup.String.labelName s c = "c43-r1-FUP" ++
      (Tile.Construction.Passes.Fup.String.sideText s ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG c) := by
    unfold Tile.Construction.Passes.Fup.String.labelName
        Tile.Construction.Passes.Fup.String.fupPrefix
    rw [if_neg (fun h => hc (Or.inl h)), if_neg (fun h => hc (Or.inr h))]
    simp only [String.append_assoc]
  refine ⟨"c43-r1-FUP", List.Mem.head _, ?_⟩
  rw [Tile.Construction.Frames.Frozen.label, hl, String.append_assoc, String.toList_append]
  exact List.prefix_append _ _

/-- The two CBP `kFUP.1` launches are the FUP labels `434` (even route) and `3` (odd). -/
theorem launch_eq : ∀ side : Fin 4,
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .fup =
        Tile.Construction.Passes.Fup.String.labelName side ⟨434, by decide⟩ ∧
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side true .fup =
        Tile.Construction.Passes.Fup.String.labelName side ⟨3, by decide⟩ := by
  decide

theorem cbpFrame_eq : ∀ s : Fin 4, Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex s =
    Tile.Construction.Passes.Fup.String.outerFrame s := by
  decide

/-- The masks of the two `kFUP.1` labels have the `+z` bit. -/
theorem mask_4578 : bit (maskOf 3) 5 = true := by decide +kernel

theorem mask_4613 : bit (maskOf 434) 5 = true := by decide +kernel

theorem oppIdx_4 : oppIdx 4 = 5 := by decide

attribute [local irreducible] E N starInventory

end Tile.Construction.Passes.Fup.Contact



end

-- source: Tile.Construction.Passes.Cbp.FupLaunch
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FupLaunch

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Fup.Check

open Tile.Construction.Passes.Fup.Contact

open Tile.Construction.Family.FNs (HU)

open Tile.Construction.Passes.Delay.DepositRepairStock

/-- The two faces of the source cell `head 50`. -/
theorem head50_faces : ∀ d : Direction 3,
    Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50) d =
      if d = zm then some (.headEdge 49) else if d = zp then some .launch else none := by
  decide

theorem σ_symm_zp : ∀ side : Fin 4, (σ side).symm zp = zp := by decide

theorem σ_symm_eq_zm : ∀ (side : Fin 4) (e : Direction 3), (σ side).symm e = zm → e = zm := by
  decide

theorem σ_symm_eq_zp : ∀ (side : Fin 4) (e : Direction 3), (σ side).symm e = zp → e = zp := by
  decide

theorem launchTile_apply (side : Fin 4) (parity : Bool) (e : Direction 3) :
    launchTile side parity e =
      ((Tile.Construction.Family.SelectKeyedRoute.sourceFaces (.head 50) ((σ side).symm e)).map
        (Tile.Construction.Family.SelectKeyedRoute.spell side parity .fup)).map
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)) := rfl

theorem R_zm : ∀ s : Fin 4, R s zm = zm := by decide

/-- The launch face carries the framed `kFUP.1` launch spelling. -/
theorem launchTile_zp (side : Fin 4) (parity : Bool) :
    launchTile side parity zp = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup)) := by
  rw [launchTile_apply, σ_symm_zp, head50_faces, if_neg (show zp ≠ zm by decide), if_pos rfl]
  rfl

theorem launchSpell_eq (side : Fin 4) (parity : Bool) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup =
      Tile.Construction.Passes.Fup.String.labelName side (launchCode parity) := by
  cases parity
  · exact (launch_eq side).1
  · exact (launch_eq side).2

theorem launchCode_mask (parity : Bool) : bit (maskOf (launchCode parity).val) 5 = true := by
  cases parity
  · exact mask_4613
  · exact mask_4578

theorem launchCode_not_fan (parity : Bool) :
    ¬ ((launchCode parity).val = 7884 ∨ (launchCode parity).val = 7885) := by
  cases parity <;> decide

attribute [local irreducible] E N starInventory

/-- **Whole-U* contact of the CBP `kFUP.1` launch tile.**  A positive bond of
`launchTile side parity` with a U* tile across `e` is its input face `-z`, or the partner is
the FUP row `fupTile side k'` (`k' < 7884`) whose assigned input face is `-z`. -/
theorem launch_positive_contact (side : Fin 4) (parity : Bool)
    (tile : PhysicalTile 3 String) (e : Direction 3) (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (launchTile side parity) tile e) :
    (e = zm ∧ ∃ label : String, launchTile side parity zm = some label ∧
        tile zm.opposite = some label) ∨
      (∃ k', k' < 7884 ∧ predOf k' = some zm ∧ tile = fupTile side k' ∧
        e.opposite = R side zm) := by
  obtain ⟨label, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  have hX' := hX
  rw [launchTile_apply, head50_faces] at hX'
  by_cases hzm : (σ side).symm e = zm
  · have he := σ_symm_eq_zm side e hzm
    subst he
    exact Or.inl ⟨rfl, label, hX, hT⟩
  rw [if_neg hzm] at hX'
  by_cases hzp : (σ side).symm e = zp
  swap
  · rw [if_neg hzp] at hX'
    exact absurd hX' (by simp)
  have he := σ_symm_eq_zp side e hzp
  subst he
  rw [launchTile_zp] at hX
  have hL := (Option.some.inj hX).symm
  subst hL
  have hz : zp.opposite = zm := rfl
  rw [hz] at hT
  have hfr := cbpFrame_eq side
  have hHU : HeadIn HU (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .fup)) := by
    rw [launchSpell_eq]
    exact labelName_hu side _ (launchCode_not_fan parity) _
  rcases Tile.Construction.Family.FNs.fupNs_owner tile ht _ _ hT hHU with ⟨s', hs'⟩ | ⟨s', hs'⟩
  · obtain ⟨k', hk', rfl⟩ := mem_fup_stock s' tile hs'
    rw [fupTile_apply, R_symm_zm] at hT
    obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp hT
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [launchSpell_eq, hfr] at hxl
    obtain ⟨hs, hcc⟩ := fupLabel_inj side s' (launchCode parity) c' hxl
    subst hs
    subst hcc
    refine Or.inr ⟨k', hk', ?_, rfl, ?_⟩
    · obtain ⟨p, hp, hmask⟩ := out_mask Tile.Construction.Passes.Fup.CheckRun.fupCheck_true k' hk'
      by_cases hpz : zm = p
      · rw [hp, hpz]
      · exfalso
        have hb := hmask zm (launchCode parity) hc' hpz
        have hpf := pair_free Tile.Construction.Passes.Fup.CheckRun.fupCheck_true
            (launchCode parity).val
          (launchCode parity).isLt 4 (by decide)
        rw [oppIdx_4] at hpf
        exact hpf ⟨hb, launchCode_mask parity⟩
    · exact (R_zm _).symm
  · exfalso
    obtain ⟨hz', -⟩ := Tile.Construction.Passes.Cbp.FupFace.cbp_hu s' tile hs' _ _ hT hHU
    exact absurd hz' (by decide)

end Tile.Construction.Passes.Cbp.FupLaunch



end

-- source: Tile.Construction.Orientation.SelectExtras
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectExtras

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Orientation.Projection Tile.Construction.Orientation.SelectHeader

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

theorem source_output (key : Key) : sourceHead key zp = some (keyCode key, []) := rfl

theorem source_support (key : Key) (e : Direction 3)
    (hne : sourceHead key e ≠ none) : e = ym ∨ e = zp := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [sourceHead, Tile.Construction.Select.Select.mk, xm, xp, ym, yp, zm, zp]

theorem output_face (k : Fin 4) (key : Key) :
    tile k key (output k) = some (outputLabel k key) := by
  rw [tile, output, render_face, source_output] <;> rfl

theorem support (k : Fin 4) (key : Key) (e : Direction 3)
    (hne : tile k key e ≠ none) : e = pred k ∨ e = output k := by
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  let d := perm.symm e
  have he : σk k d = e := by
    change perm (perm.symm e) = e
    exact Equiv.apply_symm_apply _ _
  have hs : sourceHead key d ≠ none := by
    intro hblank
    apply hne
    rw [← he, tile, render_face, hblank] <;> rfl
  rcases source_support key d hs with hi | ho
  · exact Or.inl (he.symm.trans (congrArg (σk k) hi))
  · exact Or.inr (he.symm.trans (congrArg (σk k) ho))

end Tile.Construction.Orientation.SelectExtras



end

-- source: Tile.Construction.Orientation.SelectKeyedClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedClassifier

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Label PTile)

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp render_eq liftTile_comp DigitBF cbp_face_class)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The query is the actual source face after the installed CBP frame. -/
theorem rendered_face (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e = some p) :
    renderKeyed k idx (σk k e) = some (queryLabel k idx.parity idx.key p) := by
  rw [renderKeyed, Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  change ((Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e).map
    (Tile.Construction.Family.SelectKeyedRoute.spell k idx.parity idx.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) = _
  rw [h] <;> rfl

end Tile.Construction.Orientation.SelectKeyedClassifier



end

-- source: Tile.Construction.Orientation.SelectKeyedOrientation
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedOrientation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

open Tile.Construction.Passes.Out.BtermLiftJ (RT recvR inDir face_spec)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort recv_inputPort pred)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp)

/-- The native input recovers any Port whose designated receiver is a Role.
The launch constructor instead receives at the LU stand-in. Each path index
stays symbolic; simplification only cancels its successor/predecessor. -/
theorem inputPort_of_recvR (p : Port) (r : Role)
    (h : recvR p = RT.role r) : inputPort r = p := by
  cases p
  case launch => cases h
  all_goals
    have hr := RT.role.inj h
    subst r
    simp [inputPort, incoming]

/-- Every actual source face is its designated input, or points outward
relative to the receiving direction of that same semantic Port. -/
theorem source_face_orientation (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) :
    (p = inputPort r ∧ d = inDir (inputPort r)) ∨
      d = (inDir p).opposite := by
  rcases face_spec (RT.role r) d p h with ⟨hr, hd⟩ | hd
  · have hp := inputPort_of_recvR p r hr.symm
    exact Or.inl ⟨hp.symm, hd.trans (congrArg inDir hp.symm)⟩
  · exact Or.inr hd

/-- A non-input source face is an output of its semantic Port. -/
theorem source_outgoing (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p)
    (hne : d ≠ inDir (inputPort r)) : d = (inDir p).opposite := by
  rcases source_face_orientation r d p h with ⟨_, hd⟩ | hd
  · exact False.elim (hne hd)
  · exact hd

/-- A native Role facing a producing face with the identical Port is its
designated receiver and has that face as its native predecessor. -/
theorem matched_port_receiver (r : Role) (d : Direction 3) (p : Port)
    (hout : d = (inDir p).opposite)
    (hrecv : sourceFaces r d.opposite = some p) :
    recvR p = RT.role r ∧ inputPort r = p ∧
      inDir (inputPort r) = d.opposite := by
  rcases face_spec (RT.role r) d.opposite p hrecv with ⟨hr, hd⟩ | hd
  · have hp := inputPort_of_recvR p r hr.symm
    refine ⟨hr.symm, hp, ?_⟩
    rw [hp]
    exact hd.symm
  · rw [hout, Direction.opposite_opposite] at hd
    exact False.elim (Direction.opposite_ne_self (inDir p) hd.symm)

/-- Source-to-source specialization. The receiving Role is provided by its
actual matching face, without a receiver-existence or closure premise. -/
theorem matched_source_receiver (sender receiver : Role)
    (d : Direction 3) (p : Port)
    (hsend : sourceFaces sender d = some p)
    (hne : d ≠ inDir (inputPort sender))
    (hrecv : sourceFaces receiver d.opposite = some p) :
    recvR p = RT.role receiver ∧ inputPort receiver = p ∧
      inDir (inputPort receiver) = d.opposite :=
  matched_port_receiver receiver d p (source_outgoing sender d p hsend hne) hrecv

/-- The same native predecessor after the installed CBP direction frame.
The two semantic faces still explicitly carry the identical Port; no string
equality is silently converted to Port equality. -/
theorem matched_source_pred (k : Fin 4) (sender receiver : Index)
    (d : Direction 3) (p : Port)
    (hsend : sourceFaces sender.role d = some p)
    (hne : d ≠ inDir (inputPort sender.role))
    (hrecv : sourceFaces receiver.role d.opposite = some p) :
    pred k receiver = (σk k d).opposite := by
  have hi := (matched_source_receiver sender.role receiver.role d p hsend hne hrecv).2.2
  rw [pred, hi, σk_opp]

end Tile.Construction.Orientation.SelectKeyedOrientation



end

-- source: Tile.Construction.Orientation.SelectHeadBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeadBoundary

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Orientation.SelectExtras Tile.Construction.Orientation.SelectKeyedFibre

open Tile.Construction.Orientation.SelectKeyedTail

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The four semantic head outputs are precisely their even keyed tail-zero
spellings. Only the four fixed template constructors and frame parameter are
projected, not the station or physical stock. -/
theorem output_spelling (k : Fin 4) (key : Key) :
    Tile.Construction.Family.SelectSpelling.spell k (false, (keyCode key, [])) =
      Tile.Construction.Family.SelectKeyedRoute.spell k false key (.tailEdge 0) := by
  change Tile.Construction.Family.SelectSpelling.spell k (false, ((keyClass key).val, [])) = _
  rw [Tile.Construction.Orientation.SelectHeadSeparation.output_spell k (keyClass key)]
  cases key <;> fin_cases k <;> rfl

theorem output_label (k : Fin 4) (key : Key) :
    outputLabel k key = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (Tile.Construction.Family.SelectKeyedRoute.spell k false key (.tailEdge 0)) := by
  exact congrArg (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) (output_spelling k key)

end Tile.Construction.Orientation.SelectHeadBoundary



end

-- source: Tile.Construction.Orientation.SelectKeyedContact
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort pred)

open Tile.Construction.Orientation.SelectKeyedOrientation

open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows

/-- Invert an actual framed keyed face, retaining both the source port and
its exact physical spelling. This is Option elimination, not a codebook law. -/
theorem rendered_face_some (k : Fin 4) (idx : Index) (d : Direction 3)
    (label : String) (h : renderKeyed k idx (σk k d) = some label) :
    ∃ p : Port, sourceFaces idx.role d = some p ∧
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (spell k idx.parity idx.key p) = label := by
  rw [renderKeyed, Tile.Construction.Frames.Frozen.tile_apply, σk_symm] at h
  change ((sourceFaces idx.role d).map (spell k idx.parity idx.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) =
        some label at h
  obtain ⟨s, hs, hlabel⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨p, hp, hlabel⟩

/-- The deleted tail-zero producer is not silently reintroduced: every
occurrence of its port in an actual keyed role is that role's input. -/
theorem outgoing_ne_tail_zero (sender : Role) (d : Direction 3) (p : Port)
    (hface : sourceFaces sender d = some p)
    (hne : d ≠ inDir (inputPort sender)) : p ≠ .tailEdge 0 := by
  intro hp
  subst p
  have hg := sourceFaces_portFace sender d (.tailEdge 0) hface
  change d = (tailStep 0).opposite at hg
  have ho := source_outgoing sender d (.tailEdge 0) hface hne
  change d = ((tailStep 0).opposite).opposite at ho
  rw [Direction.opposite_opposite] at ho
  exact Direction.opposite_ne_self (tailStep 0) (hg.symm.trans ho)

end Tile.Construction.Orientation.SelectKeyedContact



end

-- source: Tile.Construction.Orientation.SelectKeyedLaunch
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedLaunch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedClassifier (queryLabel rendered_face)

open Tile.Construction.Orientation.SelectOccurrence (EvenOccurrence)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp DigitBF bfStem)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The terminal endpoint of the source head polyline, not a path-index scan. -/
theorem last_source_faces :
    sourceFaces (.head 50) = serial (zm, .headEdge 49) (zp, .launch) := rfl

theorem output_face (k : Fin 4) (c : LaunchKey) :
    tile k c (output k) = some (query k c) :=
  rendered_face k (index c) zp .launch (by rfl)

/-- Actual two-face support, pulled back through the installed CBP frame. -/
theorem noninput_face (k : Fin 4) (c : LaunchKey) (e : Direction 3)
    (label : String) (hface : tile k c e = some label)
    (hne : e ≠ input k) : e = output k := by
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  let d : Direction 3 := perm.symm e
  have he : σk k d = e := by
    change perm (perm.symm e) = e
    exact Equiv.apply_symm_apply _ _
  have hf : renderKeyed k (index c) (σk k d) = some label := by
    rw [he]
    exact hface
  obtain ⟨p, hp, _⟩ :=
    Tile.Construction.Orientation.SelectKeyedContact.rendered_face_some k (index c) d label hf
  change sourceFaces (.head 50) d = some p at hp
  rw [last_source_faces] at hp
  rcases serial_elim (zm, .headEdge 49) (zp, .launch) d p hp with
    ⟨hd, _⟩ | ⟨hd, _⟩
  · exact False.elim (hne (he.symm.trans (congrArg (σk k) hd)))
  · exact he.symm.trans (congrArg (σk k) hd)

/-- Whole-U* contact law for the actual odd ALIGN/PACE terminal-head
subfamily, over every positive face and every physical receiver alias. -/
theorem positive_contact (k : Fin 4) (c : LaunchKey)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (e : Direction 3)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tile k c) u e) :
    e = input k ∨ ∃ o : EvenOccurrence k, u = o.tile ∧ e.opposite = o.pred := by
  by_cases hin : e = input k
  · exact Or.inl hin
  · right
    obtain ⟨label, hsource, hreceiver⟩ :=
      Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpositive
    have hout := noninput_face k c e label hsource hin
    subst e
    have hl : label = query k c :=
      Option.some.inj (hsource.symm.trans (output_face k c))
    exact output_receiver k c u hu (by simpa only [hl] using hreceiver)

end Tile.Construction.Orientation.SelectKeyedLaunch



end

-- source: Tile.Construction.Orientation.GateSelect
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.GateSelect

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Select.Select (Slot Label)

open Tile.Construction.Labels.SelExhaustion (tab σk σk_opp σk_symm)

open Tile.Construction.Family.SelectKeyedRoute (Index Role Port Key sourceFaces incoming outgoing serial_elim xp xm yp ym zp zm)

open Tile.Construction.Orientation.SelectOccurrence (EvenOccurrence Occurrence)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort)

open Tile.Construction.Return.KeyedFibre (keyedLabel)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem sigma_inv (k : Fin 4) (d : Direction 3) :
    (Tile.Construction.Return.KeyedFibre.σ k).symm (σk k d) = d := by
  change (Tile.Construction.Return.KeyedFibre.σ k).symm
      ((Tile.Construction.Return.KeyedFibre.σ k) d) = d
  exact Equiv.symm_apply_apply _ _

theorem extra_receiver (k : Fin 4) (key : Key)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hm : u (Tile.Construction.Orientation.SelectExtras.output k).opposite =
      some (Tile.Construction.Orientation.SelectExtras.outputLabel k key)) :
    u = renderKeyed k ⟨false, key, .tailRest 0⟩ := by
  have hf : u (σk k zm) = some (keyedLabel k false key (.tailEdge 0)) := by
    have houtput : (Tile.Construction.Orientation.SelectExtras.output k).opposite = σk k zm := by
      rw [Tile.Construction.Orientation.SelectExtras.output, σk_opp]
      rfl
    rw [houtput,Tile.Construction.Orientation.SelectHeadBoundary.output_label] at hm
    exact hm
  have h := Tile.Construction.Return.KeyedFibre.star_fibre k false key (.tailEdge 0)
    (by intro h; cases h) u hu (σk k zm) hf
  simp only [Tile.Construction.Return.KeyedFibre.Concl, sigma_inv] at h
  rcases h with ⟨r, hr, ht⟩ | ⟨_, hbad⟩
  · have he : r = .tailRest 0 :=
      Tile.Construction.Orientation.SelectKeyedTail.tail_zero_role r hr
    subst r
    exact ht
  · cases hbad

theorem tail_zero_pred (k : Fin 4) (key : Key) :
    Tile.Construction.Orientation.SelectKeyedRoles.pred k ⟨false, key, .tailRest 0⟩ =
      (Tile.Construction.Orientation.SelectExtras.output k).opposite := by
  change σk k zm = (σk k zp).opposite
  exact (σk_opp k zp).symm

theorem gate_case (turn : Fin 4) : Case (.gate (.gate turn)) := by
  intro u e hu hp
  rcases Tile.Construction.Orientation.GateContacts.bgate_positive_contact turn u e hu hp with
    h | ⟨ht, hd⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨.header turn, ht.symm, hd⟩

theorem side_case (side outer : Fin 4) : Case (.gate (.side side outer)) := by
  intro u e hu hp
  rcases Tile.Construction.Orientation.GateContacts.bgate_side_positive_contact side outer u e hu hp
      with
    h | ⟨ht, hd⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨.header (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer),
      ht.symm, hd⟩

theorem extra_case (k : Fin 4) (key : Key) : Case (.extra k key) := by
  intro u e hu hp
  obtain ⟨label, hs, hr⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  change Tile.Construction.Orientation.SelectExtras.tile k key e = some label at hs
  have hn : Tile.Construction.Orientation.SelectExtras.tile k key e ≠ none := by
    rw [hs]
    exact Option.some_ne_none label
  rcases Tile.Construction.Orientation.SelectExtras.support k key e hn with hi | ho
  · exact Or.inl hi
  · subst e
    have hl : label = Tile.Construction.Orientation.SelectExtras.outputLabel k key :=
      Option.some.inj (hs.symm.trans (Tile.Construction.Orientation.SelectExtras.output_face k key))
    have ht := extra_receiver k key u hu (by simpa only [hl] using hr)
    exact Or.inr ⟨.keyed k key (.tailRest 0), ht.symm, (tail_zero_pred k key).symm⟩

end

end Tile.Construction.Orientation.GateSelect



end

-- source: Tile.Construction.Orientation.KeyedChildren
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.KeyedChildren

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Key Port Role Index sourceFaces)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedRoles (inputPort pred)

open Tile.Construction.Labels.SelExhaustion (σk σk_opp)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Orientation.Keyed (Src tileRaw input)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Only the last head cell carries the consumer launch. -/
theorem launch_role {r : Role} {d : Direction 3} (h : sourceFaces r d = some .launch) :
    r = .head 50 := by
  cases r with
  | tailFork =>
      simp only [sourceFaces] at h
      split_ifs at h <;> cases h
  | middleFork =>
      simp only [sourceFaces] at h
      split_ifs at h <;> cases h
  | tailRest i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp <;> cases hp
  | lower ph i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [Tile.Construction.Family.SelectKeyedRoute.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp <;> cases hp
  | west i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [Tile.Construction.Family.SelectKeyedRoute.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp <;> cases hp
  | head i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [Tile.Construction.Family.SelectKeyedRoute.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp with hi <;> (try cases hp)
        obtain ⟨iv, hiv⟩ := i
        simp only at hi
        have h50 : iv = 50 := by omega
        subst h50
        rfl

theorem σk_zm : ∀ k : Fin 4, σk k ⟨2, .negative⟩ = ⟨2, .negative⟩ := by decide

/-- **The keyed-return contact law, every side, parity, key and role.** -/
theorem keyed_case (k : Fin 4) (idx : Index) : Case (.keyed k idx) := by
  intro u e hu hpos
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (renderKeyed k idx) u e at hpos
  obtain ⟨L, hs, hr⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  obtain ⟨d, rfl⟩ : ∃ d, σk k d = e := ⟨perm.symm e, Equiv.apply_symm_apply perm e⟩
  obtain ⟨p, hp, hpl⟩ :=
    Tile.Construction.Orientation.SelectKeyedContact.rendered_face_some k idx d L hs
  by_cases hin : d = inDir (inputPort idx.role)
  · exact Or.inl (by rw [hin]; rfl)
  subst hpl
  by_cases hl : p = .launch
  · subst hl
    obtain ⟨parity, key, role⟩ := idx
    have hrole : role = .head 50 := launch_role hp
    subst hrole
    cases key with
    | fup =>
        rcases Tile.Construction.Passes.Cbp.FupLaunch.launch_positive_contact k parity u (σk k d) hu
            hpos with
          ⟨hz, -⟩ | ⟨k', hk', hpred, rfl, hop⟩
        · exact Or.inl (hz.trans (σk_zm k).symm)
        · refine Or.inr (Or.inr (Or.inl ⟨.fup k k' hk' _ hpred hu ?_, rfl, hop⟩))
          rw [← hop, hr]
          rfl
    | bterm => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, parity, .bterm, Or.inl rfl, hr⟩)))
    | align =>
        cases parity with
        | false =>
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, false, .align, Or.inr ⟨rfl, Or.inl rfl⟩, hr⟩)))
        | true =>
            rcases Tile.Construction.Orientation.SelectKeyedLaunch.positive_contact k .align u hu _
                hpos with
              h | ⟨o, ho, hd⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, o, ho, hd⟩)))
    | pace =>
        cases parity with
        | false =>
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, false, .pace, Or.inr ⟨rfl, Or.inr rfl⟩, hr⟩)))
        | true =>
            rcases Tile.Construction.Orientation.SelectKeyedLaunch.positive_contact k .pace u hu _
                hpos with
              h | ⟨o, ho, hd⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, o, ho, hd⟩)))
  · have hr' : u (σk k d.opposite) =
        some (Tile.Construction.Return.KeyedFibre.keyedLabel k idx.parity idx.key p) := by
      rw [← σk_opp]; exact hr
    rcases Tile.Construction.Return.KeyedFibre.star_fibre k idx.parity idx.key p hl u hu _ hr' with
      ⟨r, hrf, rfl⟩ | ⟨rfl, -⟩
    · have hq : (Tile.Construction.Return.KeyedFibre.σ k).symm (σk k d.opposite) = d.opposite :=
        Equiv.symm_apply_apply _ _
      rw [hq] at hrf
      have hpred := Tile.Construction.Orientation.SelectKeyedOrientation.matched_source_pred k idx
        ⟨idx.parity, idx.key, r⟩ d p hp hin hrf
      exact Or.inr (Or.inl ⟨.keyed k ⟨idx.parity, idx.key, r⟩, rfl, hpred.symm⟩)
    · exact absurd rfl
        (Tile.Construction.Orientation.SelectKeyedContact.outgoing_ne_tail_zero idx.role d _ hp hin)

/-- **Every source of the block satisfies its case.** -/
theorem case : ∀ s : Src, Case s
  | .keyed k idx => keyed_case k idx

end Tile.Construction.Orientation.KeyedChildren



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

/-- Embed a closed gate/SELECT clause without changing its actual source or child. -/
theorem of_gateSelect {s : Tile.Construction.Orientation.GateSelect.Src}
    (h : Tile.Construction.Orientation.GateSelect.Case s) : SumCase (.gateSelect s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨child,ht,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.gateSelect child,ht,hi⟩

theorem gate_case (turn : Fin 4) : SumCase (.gateSelect (.gate (.gate turn))) :=
  of_gateSelect (Tile.Construction.Orientation.GateSelect.gate_case turn)

theorem sideGate_case (side outer : Fin 4) :
    SumCase (.gateSelect (.gate (.side side outer))) :=
  of_gateSelect (Tile.Construction.Orientation.GateSelect.side_case side outer)

theorem selectExtra_case (k : Fin 4) (key : Tile.Construction.Family.SelectKeyedRoute.Key) :
    SumCase (.gateSelect (.extra k key)) :=
  of_gateSelect (Tile.Construction.Orientation.GateSelect.extra_case k key)

/-- All parity/key sources retain only the actual unresolved launch alternative;
FUP and even-occurrence children already lie inside the sum. -/
theorem keyed_contact (s : Tile.Construction.Orientation.Keyed.Src)
    (u : PhysicalTile 3 String) (e : Direction 3) (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (.keyed s)) u e) :
    e = input (.keyed s) ∨
      (∃ child : Src, tileRaw child = u ∧ e.opposite = input child) ∨
      Tile.Construction.Orientation.KeyedChildren.LaunchChild u e := by
  rcases Tile.Construction.Orientation.KeyedChildren.case s u e hu hpos with
    h | ⟨child,ht,hi⟩ | ⟨child,ht,hi⟩ | ⟨k,o,ht,hi⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨.keyed child,ht,hi⟩)
  · exact Or.inr (Or.inl ⟨.fup child,ht,hi⟩)
  · exact Or.inr (Or.inl ⟨.gateSelect (.station k o),ht.symm,hi⟩)
  · exact Or.inr (Or.inr h)

end Tile.Construction.Orientation.OrientationCertificate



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

theorem lift {s : Tile.Construction.Orientation.OrientationCertificate.Src}
    (h : Tile.Construction.Orientation.OrientationCertificate.SumCase s) : SumCase (.base s) := by
  intro u e hu hpos
  rcases h u e hu hpos with h | ⟨s', ht, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨.base s', ht, hi⟩

theorem keyed_case (hL : LaunchOpen) (s : Tile.Construction.Orientation.Keyed.Src) :
    SumCase (.base (.keyed s)) := by
  intro u e hu hpos
  by_cases he : e = Tile.Construction.Orientation.OrientationCertificate.input (.keyed s)
  · exact Or.inl he
  rcases Tile.Construction.Orientation.OrientationCertificate.keyed_contact s u e hu hpos with
    h | ⟨s', ht, hi⟩ | hLc
  · exact absurd h he
  · exact Or.inr ⟨.base s', ht, hi⟩
  · exact Or.inr (hL s u e hu hpos he hLc)

/-- The even-keyed carrier inside `.gateSelect` is the corresponding parity-false keyed source. -/
theorem gateSelectKeyed_case (hL : LaunchOpen) (k : Fin 4)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
        (r : Tile.Construction.Family.SelectKeyedRoute.Role) :
    SumCase (.base (.gateSelect (.keyed k key r))) := by
  intro u e hu hpos
  exact keyed_case hL (.keyed k ⟨false, key, r⟩) u e hu hpos

theorem gateSelect_case_proof (hL : LaunchOpen) :
    ∀ s : Tile.Construction.Orientation.GateSelect.Src, SumCase (.base (.gateSelect s))
  | .gate (.gate turn) => lift (Tile.Construction.Orientation.OrientationCertificate.gate_case turn)
  | .gate (.side side outer) =>
      lift (Tile.Construction.Orientation.OrientationCertificate.sideGate_case side outer)
  | .header turn => lift (Tile.Construction.Orientation.OrientationCertificate.selectHeader_case
      turn)
  | .station k o => lift (Tile.Construction.Orientation.OrientationCertificate.selectStation_case k
      o)
  | .extra k key => lift (Tile.Construction.Orientation.OrientationCertificate.selectExtra_case k
      key)
  | .keyed k key r => gateSelectKeyed_case hL k key r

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
    ∀ (hL : LaunchOpen),
    ∀ s : Tile.Construction.Orientation.GateSelect.Src, SumCase (.base (.gateSelect s)) :=
  @Tile.Construction.Orientation.Closure.gateSelect_case_proof
end
