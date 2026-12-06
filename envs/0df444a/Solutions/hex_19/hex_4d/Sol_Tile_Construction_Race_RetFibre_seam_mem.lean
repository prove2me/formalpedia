-- Prove2me | solution 1 for Tile.Construction.Race.RetFibre.seam_mem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T18:38:45.850427+00:00
-- url     : https://prove2.me/submissions/32ce4953-a66f-46b6-81a9-e4fb87335c6c

import Definitions.hex_80.hex_a8.Def_Tile_Construction_Return_RetRows
import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Definitions.hex_5e.hex_89.Def_Tile_Construction_Race_RetFibre
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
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
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum.Result
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.SizeOf
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.PNat.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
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
import Init.Ext
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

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

-- source: Tile.Checker.RowBuckets
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

theorem codeBucketFrom_nil (c k : Nat) : codeBucketFrom c k [] = [] := rfl

theorem codeBucketFrom_cons (c k a : Nat) (as : List Nat) :
    codeBucketFrom c k (a :: as) =
      if a = c then k :: codeBucketFrom c (k + 1) as else codeBucketFrom c (k + 1) as := rfl

/-- Membership in a bucket: position `i` holds `c`. -/
theorem mem_codeBucketFrom (c : Nat) : ∀ (l : List Nat) (k i : Nat),
    i ∈ codeBucketFrom c k l ↔ k ≤ i ∧ l[i - k]? = some c
  | [], k, i => by
    rw [codeBucketFrom_nil]
    constructor
    · intro h
      simp at h
    · rintro ⟨_, h⟩
      simp at h
  | a :: as, k, i => by
    have ih := mem_codeBucketFrom c as (k + 1) i
    have key : (k ≤ i ∧ (a :: as)[i - k]? = some c) ↔
        ((i = k ∧ a = c) ∨ (k + 1 ≤ i ∧ as[i - (k + 1)]? = some c)) := by
      constructor
      · rintro ⟨hki, h⟩
        rcases Nat.lt_or_ge k i with hlt | hge
        · right
          refine ⟨hlt, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ] at h
          exact h
        · left
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero] at h
          exact ⟨by omega, Option.some.inj h⟩
      · rintro (⟨hik, hac⟩ | ⟨hlt, h⟩)
        · refine ⟨by omega, ?_⟩
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero, hac]
        · refine ⟨by omega, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact h
    rw [key, codeBucketFrom_cons]
    by_cases hac : a = c
    · rw [if_pos hac, List.mem_cons, ih]
      constructor
      · rintro (hik | h)
        · exact Or.inl ⟨hik, hac⟩
        · exact Or.inr h
      · rintro (⟨hik, _⟩ | h)
        · exact Or.inl hik
        · exact Or.inr h
    · rw [if_neg hac, ih]
      constructor
      · intro h
        exact Or.inr h
      · rintro (⟨_, h⟩ | h)
        · exact absurd h hac
        · exact h

theorem indexBucket_bucketsOf (codes : Array Nat) {n c : Nat} (hc : c < n) :
    indexBucket (bucketsOf codes n) c = (codeBucketFrom c 0 codes.toList).toArray := by
  unfold indexBucket bucketsOf
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hc]
  rfl

theorem indexBucket_bucketsOf_of_le (codes : Array Nat) {n c : Nat} (hc : n ≤ c) :
    indexBucket (bucketsOf codes n) c = #[] := by
  unfold indexBucket bucketsOf
  have hlen : ((List.range n).map fun c => (codeBucketFrom c 0 codes.toList).toArray).length ≤
      c := by
    rw [List.length_map, List.length_range]
    exact hc
  rw [List.getElem?_toArray, List.getElem?_eq_none hlen]
  rfl

/-- **Membership in a computed bucket.** -/
theorem mem_bucketsOf (codes : Array Nat) (n c i : Nat) :
    i ∈ indexBucket (bucketsOf codes n) c ↔ c < n ∧ codes[i]? = some c := by
  rcases Nat.lt_or_ge c n with hc | hc
  · have hm : i ∈ (codeBucketFrom c 0 codes.toList).toArray ↔
        i ∈ codeBucketFrom c 0 codes.toList := by simp
    rw [indexBucket_bucketsOf codes hc, hm, mem_codeBucketFrom, Nat.sub_zero,
      Array.getElem?_toList]
    constructor
    · intro h
      exact ⟨hc, h.2⟩
    · intro h
      exact ⟨Nat.zero_le i, h.2⟩
  · rw [indexBucket_bucketsOf_of_le codes hc]
    constructor
    · intro h
      simp at h
    · rintro ⟨h, _⟩
      omega

/-- **The computed buckets partition the rows by code** (the conclusion of
`rowBucketSortCheckB_sound`, with no certificate). -/
theorem bucketsOf_sound (count n : Nat) (codes : Array Nat) (hsize : codes.size = count)
    (hbound : ∀ i, i < count → (codes[i]?).getD 0 < n) :
    (∀ code i, i ∈ indexBucket (bucketsOf codes n) code →
      i < count ∧ (codes[i]?).getD 0 = code) ∧
    (∀ i, i < count → i ∈ indexBucket (bucketsOf codes n) ((codes[i]?).getD 0)) := by
  constructor
  · intro code i hi
    obtain ⟨_, h⟩ := (mem_bucketsOf codes n code i).1 hi
    obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp h
    refine ⟨?_, ?_⟩
    · rw [← hsize]
      exact hlt
    · simp only [h, Option.getD_some]
  · intro i hi
    refine (mem_bucketsOf codes n _ i).2 ⟨hbound i hi, ?_⟩
    have hlt : i < codes.size := by
      rw [hsize]
      exact hi
    simp only [Array.getElem?_eq_getElem hlt, Option.getD_some]

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **The receiver fibre of the computed buckets is the port graph of the stock**
(`mem_rowBucketFiber_iff_of_sort` without the sort certificate). -/
theorem mem_rowBucketFiber_bucketsOf
    (stock : Finset (PhysicalTile (d := d) (Label := Label)))
    (decode : Nat → PhysicalTile (d := d) (Label := Label))
    (encode : GluePort Label → Nat) (hencode : Function.Injective encode)
    (direction : Direction d) (count n : Nat) (codes : Array Nat)
    (hstock : ∀ tile, tile ∈ stock ↔ ∃ i, i < count ∧ decode i = tile)
    (hsize : codes.size = count)
    (hcodes : ∀ i, i < count → (codes[i]?).getD 0 = encode (decode i direction))
    (hbound : ∀ port, encode port < n)
    (port : GluePort Label) (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ rowBucketFiber decode encode (bucketsOf codes n) port ↔
      tile ∈ stock ∧ tile direction = port := by
  have hparts := bucketsOf_sound count n codes hsize (fun i hi => by
    rw [hcodes i hi]
    exact hbound _)
  simp only [rowBucketFiber, List.mem_toFinset, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hb := hparts.1 (encode port) i hi
    refine ⟨(hstock _).2 ⟨i, hb.1, rfl⟩, ?_⟩
    exact hencode ((hcodes i hb.1).symm.trans hb.2)
  · rintro ⟨htile, hport⟩
    obtain ⟨i, hi, rfl⟩ := (hstock tile).1 htile
    refine ⟨i, ?_, rfl⟩
    have hc : (codes[i]?).getD 0 = encode port := by rw [hcodes i hi, hport]
    simpa only [hc] using hparts.2 i hi

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem faceCode_injective : Function.Injective faceCode := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact False.elim (Nat.noConfusion hab)
  | some x =>
    cases b with
    | none => exact False.elim (Nat.noConfusion hab)
    | some y =>
      apply congrArg some
      exact Fin.ext (Nat.add_right_cancel hab)

theorem tileSet_inventory_iff (tile : PhysicalTile) :
    tile ∈ tileSet ↔ ∃ i, i < stockCount ∧ inventoryTileAt i = tile := by
  constructor
  · intro h
    have h' : tile ∈ (tileRows.map TileRow.toPhysical).toFinset := h
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hrow
    refine ⟨i, by rwa [tileRows_length] at hi, ?_⟩
    rw [inventoryTileAt_eq_get i hi, hieq]
  · rintro ⟨i, hi, rfl⟩
    exact inventoryTileAt_mem i hi

theorem expectedCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    ((expectedCodes direction)[i]?).getD 0 = faceCode (inventoryTileAt i direction) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold expectedCodes
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

theorem expectedCodes_size (direction : Direction 3) :
    (expectedCodes direction).size = stockCount := by
  simp [expectedCodes, tileRows_length]

/-- Port codes are below the bucket count. -/
theorem faceCode_lt (port : GluePort Label) : faceCode port < labelCount + 1 := by
  cases port with
  | none => exact Nat.zero_lt_succ _
  | some label => exact Nat.succ_lt_succ label.isLt

/-- **The computed receiver fibre is the port graph of the stock** (no certificate). -/
theorem directionEntries_of_buckets (direction : Direction 3) :
    indexedDirectionEntries direction
        (rowBucketFiber inventoryTileAt faceCode (directionRows direction)) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_bucketsOf tileSet inventoryTileAt faceCode
    faceCode_injective direction stockCount (labelCount + 1) (expectedCodes direction)
    tileSet_inventory_iff (expectedCodes_size direction)
    (fun i hi => expectedCodes_get direction i hi) faceCode_lt
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

theorem portDirectionEntries_eq (direction : Direction 3) :
    indexedDirectionEntries direction (fun port => portFiber (direction, port)) =
      expectedDirectionEntries direction := by
  have hf : (fun port => portFiber (direction, port)) =
      rowBucketFiber inventoryTileAt faceCode (directionRows direction) := by
    funext port
    rfl
  rw [hf]
  exact directionEntries_of_buckets direction

theorem mem_indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) (port : GluePort Label) (tile : PhysicalTile) :
    ((direction, port), tile) ∈ indexedDirectionEntries direction fiber ↔ tile ∈ fiber port := by
  unfold indexedDirectionEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨port', -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    rw [← (Prod.mk.inj h1).2]
    exact ht'
  · intro ht
    exact ⟨port, Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_expectedDirectionEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ expectedDirectionEntries direction ↔
      tile ∈ tileSet ∧ tile direction = port := by
  unfold expectedDirectionEntries
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t', ht', heq⟩
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    exact ⟨ht', (Prod.mk.inj h1).2⟩
  · rintro ⟨ht, hp⟩
    exact ⟨tile, ht, by rw [hp]⟩

theorem portIndex_lookup (key : PortKey 3 Label) :
    portIndex.lookup key = portFiber key := by
  unfold PortIndex.lookup
  exact if_pos (show key ∈ portIndex.keys from Finset.mem_univ key)

theorem receivers_eq (S : System 3 Label) (hphysics : S.glue = physics)
    (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = indexedIncoming S portIndex tile out := by
  unfold receivers indexedIncoming
  rcases h : tile out with _ | label
  · rfl
  · have hpos : 0 < S.glue.strength label := by rw [hphysics]; exact Nat.one_pos
    show portFiber (out.opposite, some label) =
      if 0 < S.glue.strength label then portIndex.lookup (out.opposite, some label) else ∅
    rw [if_pos hpos, portIndex_lookup]

theorem receivers_indices (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = ((receiverIndices tile out).toList.map inventoryTileAt).toFinset := by
  unfold receivers receiverIndices
  rcases h : tile out with _ | label
  · simp
  · rfl

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_injective : Function.Injective cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cellPos_zero, cellPos_one, cellPos_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem cellPos_nbr (c : Cell) (d : Direction 3) : nbr (cellPos c) d = cellPos (cellNbr c d) := by
  rcases d with ⟨axis, sign⟩
  funext i
  fin_cases axis <;> fin_cases i <;>
    simp [nbr, Position.translate_apply, Direction.step, Pi.single_apply, cellNbr, cellStep,
      cellPos, pos] <;> ring

theorem mem_cellPos_toFinset (occupied : List Cell) (c : Cell) :
    cellPos c ∈ (occupied.map cellPos).toFinset ↔ c ∈ occupied := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', heq⟩
    rwa [← cellPos_injective heq]
  · intro h
    exact ⟨c, h, rfl⟩

/-- **Soundness of the kernel route check**: it is the whole-stock receiver
certificate `RouteOK` of the decoded route with the decoded blockers. -/
theorem rawRouteCheck_sound (S : System 3 Label) (hphysics : S.glue = physics)
    (route : List Entry) (occupied : List Cell)
    (h : rawRouteCheck occupied route = true) :
    RouteOK S portIndex (occupied.map cellPos).toFinset (route.map decodeEntry) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
    cases rest with
    | nil => trivial
    | cons next rest =>
      simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hstep, hfree⟩, hrecv⟩, hall⟩, hrest⟩ := h
      simp only [List.map_cons, RouteOK]
      refine ⟨⟨cellDir current.cell next.cell, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show nbr (cellPos current.cell) _ = cellPos next.cell
        rw [cellPos_nbr, hstep]
      · show cellPos next.cell ∉ (occupied.map cellPos).toFinset
        rw [mem_cellPos_toFinset]
        exact hfree
      · show indexedIncoming S portIndex (inventoryTileAt current.row) _ =
          {inventoryTileAt next.row}
        rw [← receivers_eq S hphysics, receivers_indices, hrecv]
        simp
      · intro d hd
        have hh := List.all_eq_true.mp hall d (mem_directions d)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
        rcases hh with (hh | hh) | hh
        · exact absurd hh hd
        · left
          show nbr (cellPos current.cell) d ∈ _
          rw [cellPos_nbr, mem_cellPos_toFinset]
          exact hh
        · right
          show indexedIncoming S portIndex (inventoryTileAt current.row) d = ∅
          rw [← receivers_eq S hphysics, receivers_indices, hh]
          simp
      · have hnext := ih (current.cell :: occupied) hrest
        simp only [List.map_cons, List.toFinset_cons] at hnext
        exact hnext

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

open Tile.Geometry.Segments (polyline)

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- The stock rows of the installed RET_START are `startRows`. -/
theorem startT_rows : startT.map Entry.row = startRows := templates_rule.2.1

theorem ainFork_cells : ainFork.map Entry.cell = polyline ainCorners := templates_rule.2.2.1

theorem acontT_cells : acontT.map Entry.cell = polyline acontCorners := templates_rule.2.2.2.1

theorem astopT_cells : astopT.map Entry.cell = polyline astopCorners :=
  templates_rule.2.2.2.2.1

theorem binFork_cells : binFork.map Entry.cell = polyline binCorners :=
  templates_rule.2.2.2.2.2.1

theorem bcontT_cells : bcontT.map Entry.cell = polyline bcontCorners :=
  templates_rule.2.2.2.2.2.2.1

theorem bstopT_cells : bstopT.map Entry.cell = polyline bstopCorners :=
  templates_rule.2.2.2.2.2.2.2.1

theorem length_of_cells {L : List Entry} {R : List Cell} (h : L.map Entry.cell = R) :
    L.length = R.length := by
  rw [← h, List.length_map]

/-- RET_START has 92 cells. -/
theorem length_startT : startT.length = 92 := by
  have h : startRows.length = 92 := by decide +kernel
  rw [← h, ← startT_rows, List.length_map]

/-- The lengths of the other six templates, read off their rules. -/
theorem template_lengths :
    ainFork.length = 10 ∧ acontT.length = 40 ∧ astopT.length = 13 ∧ binFork.length = 20 ∧
      bcontT.length = 33 ∧ bstopT.length = 29 := by
  have h : (polyline ainCorners).length = 10 ∧ (polyline acontCorners).length = 40 ∧
      (polyline astopCorners).length = 13 ∧ (polyline binCorners).length = 20 ∧
      (polyline bcontCorners).length = 33 ∧ (polyline bstopCorners).length = 29 := by
    decide +kernel
  rw [length_of_cells ainFork_cells, length_of_cells acontT_cells, length_of_cells astopT_cells,
    length_of_cells binFork_cells, length_of_cells bcontT_cells, length_of_cells bstopT_cells]
  exact h

theorem chk_start (final : Bool) :
    rawRouteCheck [claimCell, aReader final] (startT ++ ainFork ++ [aExit final]) = true := by
  cases final <;> decide +kernel

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Race.Race55SourcePorts
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem a_distinct (k : Fin 55) : aIn k ≠ aOut k := by
  unfold aIn aOut
  split <;> split <;> simp_all [xm, xp, ym, yp]
  all_goals split <;> simp_all [xm, xp, ym, yp]

theorem s_distinct (k : Fin 92) : sIn k ≠ sOut k := by
  unfold sIn sOut
  split <;> split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]

theorem a_distinct_rev (k : Fin 55) : aOut k ≠ aIn k := Ne.symm (a_distinct k)

theorem s_distinct_rev (k : Fin 92) : sOut k ≠ sIn k := Ne.symm (s_distinct k)

theorem serial_some (di do_ : Direction 3) (li lo g : BaseLabel)
    (d : Direction 3) (h : di ≠ do_) :
    serial di do_ li lo d = some g ↔ (d = di ∧ g = li) ∨ (d = do_ ∧ g = lo) := by
  by_cases hi : d = di
  · subst d; simp [serial, h, eq_comm]
  · simp [serial, hi, eq_comm]

/-- Exact equivalence, including absence of invented exposed ports. The proof
splits geometric bends rather than enumerating route positions. -/
theorem nativeTile_some_iff (r : Role) (d : Direction 3) (g : BaseLabel) :
    nativeTile r d = some g ↔ Port r d g := by
  constructor
  · intro h
    cases r with
    | fork p =>
      simp only [nativeTile] at h
      split at h
      · obtain rfl := Option.some.inj h; subst d; exact .forkGuide p
      · split at h
        · obtain rfl := Option.some.inj h; subst d; exact .forkReset p
        · split at h
          · obtain rfl := Option.some.inj h; subst d; exact .forkLaunch p
          · contradiction
    | apex p k =>
      rcases (serial_some _ _ _ _ _ _ (a_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .apexIn p k
      · exact .apexOut p k
    | start k =>
      rcases (serial_some _ _ _ _ _ _ (s_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .startIn k
      · exact .startOut k
    | claim =>
      rcases (serial_some _ _ _ _ _ _ (by simp [ym,zp])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .claimIn
      · exact .claimOut
    | ain0 =>
      rcases (serial_some _ _ _ _ _ _ (by simp [xp,xm])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .ainIn
      · exact .ainOut
  · intro h
    cases h <;> simp [nativeTile, serial, a_distinct_rev, s_distinct_rev, xm, xp, ym, yp, zp]

end Tile.Construction.Race.Race55Source



end

-- source: Tile.Construction.Race.ApexEdgeFibre
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Tile.Construction.Race.ApexEdgeSep

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

/-- A character absent from both prefixes separates them. -/
theorem sep_inj {c : Char} :
    ∀ {l₁ l₂ r₁ r₂ : List Char}, c ∉ l₁ → c ∉ l₂ → l₁ ++ c :: r₁ = l₂ ++ c :: r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], b :: l₂, _, _, _, h₂, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h₂
  | a :: l₁, [], _, _, h₁, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h₁
  | a :: l₁, b :: l₂, r₁, r₂, h₁, h₂, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      obtain ⟨h3, h4⟩ := sep_inj (fun hm => h₁ (List.mem_cons_of_mem _ hm))
        (fun hm => h₂ (List.mem_cons_of_mem _ hm)) hrest
      exact ⟨by rw [hab, h3], h4⟩

/-- `']'` is not a decimal digit of any number. -/
theorem rbrack_not_mem (k : ℕ) : ']' ∉ Nat.toDigits 10 k := by
  intro h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  exact absurd this (by decide)

/-- Decimal digit lists determine the number. -/
theorem toDigits_inj {k k' : ℕ} (h : Nat.toDigits 10 k = Nat.toDigits 10 k') : k = k' := by
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
  simpa only [Nat.ofDigitChars_ten_toDigits] using this

/-- **The bracket separator, list form.** -/
theorem repr_bracket_inj {k k' : ℕ} {r r' : List Char}
    (h : (toString k).toList ++ ']' :: r = (toString k').toList ++ ']' :: r') :
    k = k' ∧ r = r' := by
  have e : ∀ n : ℕ, (toString n).toList = Nat.toDigits 10 n := fun n => Nat.toList_repr
  rw [e, e] at h
  obtain ⟨h1, h2⟩ := sep_inj (rbrack_not_mem k) (rbrack_not_mem k') h
  exact ⟨toDigits_inj h1, h2⟩

/-- **The bracket separator, string form**: `a ++ toString k ++ "]" ++ r = a ++ toString k' ++
"]" ++ r'` gives `k = k'` and `r = r'`. -/
theorem repr_bracket_inj_string {a r r' : String} {k k' : ℕ}
    (h : a ++ (toString k ++ ("]" ++ r)) = a ++ (toString k' ++ ("]" ++ r'))) :
    k = k' ∧ r = r' := by
  rw [String.append_right_inj] at h
  have hl := congrArg String.toList h
  simp only [String.toList_append] at hl
  have hb : ("]" : String).toList = [']'] := rfl
  rw [hb, List.singleton_append, List.singleton_append] at hl
  obtain ⟨h1, h2⟩ := repr_bracket_inj hl
  exact ⟨h1, String.toList_inj.mp h2⟩

end Tile.Construction.Race.ApexEdgeSep

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative

open Tile.Construction.Family.FamNativeCentre.Z10BEdgeProof (Head)

section Stem

variable {L : String} (hL : ∃ tail, L = edgeStem ++ tail)

include hL

end Stem

section Q6E

variable {L : String} (hL : ∃ tail, L = edgeStem ++ tail)

include hL

end Q6E

section Race

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Race.Race55Source (aIn aOut aInLabel aOutLabel nativeTile parityName)

theorem rlab_eq (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args = "c43-r1-" ++ fam ++ "[" ++
        (String.intercalate "," args ++ "]") := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- The base spelling of a bridge edge, after the stem. -/
theorem baseSpell_apexEdge (p : Bool) (k : Fin 54) :
    Tile.Construction.Race.Race55Source.baseSpell (.apexEdge p k) =
      edgeStem ++ (parityName p ++ ("," ++ (toString k.val ++ "]"))) := by
  simp only [Tile.Construction.Race.Race55Source.baseSpell, rlab_eq, String.intercalate_cons_cons,
    String.intercalate_singleton, edgeStem]
  simp only [String.append_assoc]
  rfl

end Race

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Race.Labels
section

set_option autoImplicit false

namespace Tile.Construction.Race.Labels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Race.Race55Source (Role BaseLabel nativeTile)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem baseSpell_startEdge (k : Fin 91) :
    Race55Source.baseSpell (.startEdge k) =
      "c43-r1-ret[('start',)," ++ (toString k.val ++ "]") := by
  simp only [Race55Source.baseSpell, Tile.Construction.Labels.SourceSpell.chain,
      Tile.Construction.Family.FamNativeCentre.rlab_eq,
    String.intercalate_cons_cons, String.intercalate_singleton,
        Tile.Construction.Labels.SourceSpell.ChainFamily.tupleText]
  simp only [String.append_assoc]
  rfl

theorem baseSpell_centre : Race55Source.baseSpell .centre = "c43-r1-R5-centre-port[]" := by
  decide

theorem baseSpell_climb : Race55Source.baseSpell .climb = "c43-r1-win-climb[in]" := (rfl)

theorem baseSpell_aEntry : Race55Source.baseSpell .aEntry = "c43-r1-ret[A,entry]" := by
  decide

theorem baseSpell_ainEdge0 : Race55Source.baseSpell .ainEdge0 = "c43-r1-ret[('Ain',),0]" := (rfl)

end Tile.Construction.Race.Labels



end

-- source: Tile.Construction.Race.Spell
section

set_option autoImplicit false

namespace Tile.Construction.Race.Spell

open Tile.Construction.Race.Race55Source (BaseLabel parityName)

open Tile.Construction.Race.Labels

/-- A prefix of the first factor survives appending. -/
theorem take_of_eq_append {g P rest : String} (h : g = P ++ rest) (n : Nat)
    (hn : n ≤ P.toList.length) : g.toList.take n = P.toList.take n := by
  rw [h, String.toList_append, List.take_append_of_le_length hn]

/-- Two strings with differing literal prefixes differ. -/
theorem ne_of_take {a b P Q ra rb : String} (ha : a = P ++ ra) (hb : b = Q ++ rb) (n : Nat)
    (h1 : n ≤ P.toList.length) (h2 : n ≤ Q.toList.length)
    (hd : P.toList.take n ≠ Q.toList.take n) : a ≠ b := by
  intro hab
  apply hd
  rw [← take_of_eq_append ha n h1, ← take_of_eq_append hb n h2, hab]

theorem take11 (b : BaseLabel) :
    (Race55Source.baseSpell b).toList.take 11 = (cls11 b).toList := by
  cases b with
  | guideFork p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "guide-fork" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | resetTerminal p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "reset-start" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | launchNorth p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "north" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | apexEdge p k =>
    rw [take_of_eq_append (Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge p k) 11
        (by decide)]
    simp only [cls11]; decide
  | centre => rw [baseSpell_centre]; decide
  | climb => rw [baseSpell_climb]; decide
  | startEdge k =>
    rw [take_of_eq_append (baseSpell_startEdge k) 11 (by decide)]
    simp only [cls11]; decide
  | aEntry => rw [baseSpell_aEntry]; decide
  | ainEdge0 => rw [baseSpell_ainEdge0]; decide

/-- Equal spellings have equal constructor heads. -/
theorem cls11_eq {b b' : BaseLabel}
    (h : Race55Source.baseSpell b' = Race55Source.baseSpell b) : cls11 b' = cls11 b := by
  have h11 := congrArg (fun x : String => x.toList.take 11) h
  simp only [take11] at h11
  exact String.toList_injective h11

theorem parity_inj {p p' : Bool} {x x' : String}
    (h : parityName p' ++ x' = parityName p ++ x) : p' = p := by
  cases p' <;> cases p
  · rfl
  · exfalso
    have := congrArg (fun x : String => x.toList.head?) h
    simp [parityName] at this
  · exfalso
    have := congrArg (fun x : String => x.toList.head?) h
    simp [parityName] at this
  · rfl

theorem apexEdge_inj {p p' : Bool} {k k' : Fin 54}
    (h : Race55Source.baseSpell (.apexEdge p' k') = Race55Source.baseSpell (.apexEdge p k)) :
    p' = p ∧ k' = k := by
  rw [Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge,
      Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge,
    String.append_right_inj] at h
  have hp := parity_inj h
  subst hp
  rw [String.append_right_inj, String.append_right_inj] at h
  have h' : ("" : String) ++ (toString k'.val ++ ("]" ++ "")) =
      "" ++ (toString k.val ++ ("]" ++ "")) := by
    simpa only [String.empty_append, String.append_empty] using h
  exact ⟨rfl, Fin.ext (Tile.Construction.Race.ApexEdgeSep.repr_bracket_inj_string h').1⟩

theorem startEdge_inj {k k' : Fin 91}
    (h : Race55Source.baseSpell (.startEdge k') = Race55Source.baseSpell (.startEdge k)) :
    k' = k := by
  rw [baseSpell_startEdge, baseSpell_startEdge, String.append_right_inj] at h
  have h' : ("" : String) ++ (toString k'.val ++ ("]" ++ "")) =
      "" ++ (toString k.val ++ ("]" ++ "")) := by
    simpa only [String.empty_append, String.append_empty] using h
  exact Fin.ext (Tile.Construction.Race.ApexEdgeSep.repr_bracket_inj_string h').1

theorem startEdge_ne_aEntry (k : Fin 91) :
    Race55Source.baseSpell (.startEdge k) ≠ Race55Source.baseSpell .aEntry :=
  ne_of_take (Q := "c43-r1-ret[A,entry]") (rb := "") (baseSpell_startEdge k)
    (by rw [baseSpell_aEntry, String.append_empty])
    12 (by decide) (by decide) (by decide)

theorem startEdge_ne_ainEdge0 (k : Fin 91) :
    Race55Source.baseSpell (.startEdge k) ≠ Race55Source.baseSpell .ainEdge0 :=
  ne_of_take (Q := "c43-r1-ret[('Ain',),0]") (rb := "") (baseSpell_startEdge k)
    (by rw [baseSpell_ainEdge0, String.append_empty])
    14 (by decide) (by decide) (by decide)

theorem aEntry_ne_ainEdge0 :
    Race55Source.baseSpell .aEntry ≠ Race55Source.baseSpell .ainEdge0 := by
  rw [baseSpell_aEntry, baseSpell_ainEdge0]
  decide

/-- **Injectivity at an outgoing label.** -/
theorem baseSpell_inj_out {b b' : BaseLabel} (hb : IsOut b)
    (h : Race55Source.baseSpell b' = Race55Source.baseSpell b) : b' = b := by
  have hc := cls11_eq h
  cases b with
  | guideFork p => exact absurd hb (by simp [IsOut])
  | resetTerminal p => exact absurd hb (by simp [IsOut])
  | launchNorth p => exact absurd hb (by simp [IsOut])
  | apexEdge p k =>
    cases b' with
    | apexEdge p' k' =>
      obtain ⟨rfl, rfl⟩ := apexEdge_inj h
      rfl
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | centre =>
    cases b' with
    | centre => rfl
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | climb =>
    cases b' with
    | climb => rfl
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | startEdge k =>
    cases b' with
    | startEdge k' => rw [startEdge_inj h]
    | aEntry => exact absurd h.symm (startEdge_ne_aEntry k)
    | ainEdge0 => exact absurd h.symm (startEdge_ne_ainEdge0 k)
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | aEntry =>
    cases b' with
    | aEntry => rfl
    | startEdge k' => exact absurd h (startEdge_ne_aEntry k')
    | ainEdge0 => exact absurd h.symm aEntry_ne_ainEdge0
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | ainEdge0 =>
    cases b' with
    | ainEdge0 => rfl
    | startEdge k' => exact absurd h (startEdge_ne_ainEdge0 k')
    | aEntry => exact absurd h aEntry_ne_ainEdge0
    | _ => exact absurd hc (by simp only [cls11] <;> decide)

end Tile.Construction.Race.Spell



end

-- source: Tile.Construction.Return.RetRows
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label inventoryTileAt tileRows startT faceCode xm xp ym yp zm zp Entry)

open Tile.Construction.Return.WinnerReturnForced (startHead)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem startT_length : startT.length = 92 :=
    Tile.Construction.Return.WinnerReturnForced.length_startT

theorem startRow_eq (k : Fin 92) :
    startRow k = (startT[k.val]'(by rw [startT_length]; exact k.isLt)).row := by
  unfold startRow
  rw [List.getD_eq_getElem]

/-- **Every RET_START row is the coded typed RACE55 `start k` tile.** -/
theorem start_faces : ∀ (k : Fin 92) (e : Direction 3),
    inventoryTileAt (startRow k) e = (nativeTile (.start k) e).map code := by
  decide +kernel

/-- **The AIN row `199` is the coded typed RACE55 `ain0` tile.** -/
theorem ain0_faces : ∀ e : Direction 3,
    inventoryTileAt 199 e = (nativeTile .ain0 e).map code := by
  decide +kernel

theorem stripped_code_startEdge : ∀ k : Fin 91,
    stripped (code (.startEdge k)) = Tile.Construction.Race.Race55Source.baseSpell
        (.startEdge k) := by
  decide +kernel

theorem stripped_code_climb : stripped (code .climb) =
    Tile.Construction.Race.Race55Source.baseSpell .climb := by
  decide +kernel

theorem stripped_code_aEntry : stripped (code .aEntry) =
    Tile.Construction.Race.Race55Source.baseSpell .aEntry := by
  decide +kernel

theorem stripped_code_ainEdge0 :
    stripped (code .ainEdge0) = Tile.Construction.Race.Race55Source.baseSpell .ainEdge0 := by
  decide +kernel

theorem stripped_code_centre : stripped (code .centre) =
    Tile.Construction.Race.Race55Source.baseSpell .centre := by
  decide +kernel

theorem stripped_code {b : BaseLabel} (hb : RetKind b) :
    stripped (code b) = Tile.Construction.Race.Race55Source.baseSpell b := by
  rcases hb with rfl | ⟨k, rfl⟩ | rfl | rfl | rfl
  · exact stripped_code_climb
  · exact stripped_code_startEdge k
  · exact stripped_code_aEntry
  · exact stripped_code_ainEdge0
  · exact stripped_code_centre

theorem retKind_start (k : Fin 92) (e : Direction 3) (b : BaseLabel)
    (h : nativeTile (.start k) e = some b) : RetKind b := by
  have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | startIn k =>
    unfold Tile.Construction.Race.Race55Source.sInLabel
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  | startOut k =>
    unfold Tile.Construction.Race.Race55Source.sOutLabel
    split_ifs
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl ⟨_, rfl⟩)

end Tile.Construction.Return.RetRows



end

-- source: Tile.Construction.Race.RetFibre
section

set_option autoImplicit false

namespace Tile.Construction.Race.RetFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (rotD fN sideName)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily sIn sOut sInLabel sOutLabel)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Race.Labels

open Tile.Construction.Race.Spell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

open Tile.Construction.Return.Generated (tileSet portFiber receivers) in
theorem mem_portFiber (d : Direction 3) (p : GluePort Label)
    (t : Tile.Construction.Return.Generated.PhysicalTile) :
    t ∈ Tile.Construction.Return.Generated.portFiber (d, p) ↔
      t ∈ Tile.Construction.Return.Generated.tileSet ∧ t d = p := by
  have h := Finset.ext_iff.mp (Tile.Construction.Return.Generated.portDirectionEntries_eq d)
      ((d, p), t)
  rw [Tile.Construction.Return.Generated.mem_indexedDirectionEntries,
    Tile.Construction.Return.Generated.mem_expectedDirectionEntries] at h
  exact h

theorem mem_receivers (cur t : Tile.Construction.Return.Generated.PhysicalTile)
    (out : Direction 3) :
    t ∈ Tile.Construction.Return.Generated.receivers cur out ↔
      ∃ l, cur out = some l ∧ t ∈ Tile.Construction.Return.Generated.tileSet ∧ t out.opposite =
          some l := by
  unfold Tile.Construction.Return.Generated.receivers
  rcases h : cur out with _ | l
  · simp
  · rw [mem_portFiber]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨l, rfl, h1, h2⟩
    · rintro ⟨l', hl', h1, h2⟩
      cases hl'
      exact ⟨h1, h2⟩

/-- Consecutive moves of a checked route are local steps. -/
theorem routeOK_step {S : System 3 Label} {idx : PortIndex 3 Label} :
    ∀ (l : List (Position 3 × Tile.Construction.Return.Generated.PhysicalTile))
      (occ : Finset (Position 3)) (n : ℕ) (hn : n + 1 < l.length),
      RouteOK S idx occ l →
        ∃ occ' out, LocalStepOK S idx occ' ⟨l[n], out, l[n + 1]⟩
  | [], _, n, hn, _ => absurd hn (by simp)
  | [_], _, n, hn, _ => absurd hn (by simp)
  | a :: b :: rest, occ, 0, _, h => ⟨occ, h.1⟩
  | a :: b :: rest, occ, n + 1, hn, h =>
    routeOK_step (b :: rest) (insert a.1 occ) n (by simpa using hn) h.2

theorem retRoute_ok :
    RouteOK Tile.Construction.Return.RetNativeJ.refRet Tile.Construction.Return.Generated.portIndex
      (([Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.WinnerReturnForced.aReader false].map
        Tile.Construction.Return.Generated.cellPos).toFinset)
      (retRoute.map Tile.Construction.Return.Generated.decodeEntry) :=
  Tile.Construction.Return.Generated.rawRouteCheck_sound _ rfl _ _
      (Tile.Construction.Return.WinnerReturnForced.chk_start false)

/-- A route step: the receivers of the current tile on its exit face are the next tile. -/
theorem retRoute_receivers (n : ℕ) (hn : n + 1 < retRoute.length) :
    ∃ out, Tile.Construction.Return.Generated.receivers
        (Tile.Construction.Return.Generated.decodeEntry (retRoute[n]'(by omega))).2 out =
      {(Tile.Construction.Return.Generated.decodeEntry (retRoute[n + 1]'hn)).2} := by
  obtain ⟨occ, out, hstep⟩ := routeOK_step _ _ n (by simpa using hn) retRoute_ok
  refine ⟨out, ?_⟩
  rw [Tile.Construction.Return.Generated.receivers_eq Tile.Construction.Return.RetNativeJ.refRet
      rfl]
  have h := hstep.2.2.1
  rw [List.getElem_map, List.getElem_map] at h
  exact h

theorem retRoute_length : retRoute.length = 103 := by
  simp only
      [retRoute, List.length_append, Tile.Construction.Return.WinnerReturnForced.length_startT,
    Tile.Construction.Return.WinnerReturnForced.template_lengths.1, List.length_singleton]

theorem retRoute_start (k : ℕ) (hk : k < 92) :
    retRoute[k]'(by rw [retRoute_length]; omega) =
      startT[k]'(by rw [startT_length]; exact hk) := by
  simp only [retRoute, List.append_assoc]
  rw [List.getElem_append_left]

theorem retRoute_92 : (retRoute[92]'(by rw [retRoute_length]; omega)).row = 199 := by decide

theorem decode_row (e : Entry) : (Tile.Construction.Return.Generated.decodeEntry e).2 =
    inventoryTileAt e.row :=
  rfl

theorem code_inj {b b' : BaseLabel} (hb : RetKind b) (hb' : RetKind b') (hout : IsOut b)
    (h : code b' = code b) : b' = b := by
  have hs := congrArg stripped h
  rw [stripped_code hb', stripped_code hb] at hs
  exact baseSpell_inj_out hout hs

theorem isOut_of_retKind {b : BaseLabel} (hb : RetKind b) : IsOut b := by
  rcases hb with rfl | ⟨k, rfl⟩ | rfl | rfl | rfl <;> trivial

/-- The face of a RET_START row. -/
theorem startRow_face (k : Fin 92) (e : Direction 3) :
    inventoryTileAt (startRow k) e = (nativeTile (.start k) e).map code :=
  start_faces k e

/-- A receiver on a face of a coded typed RACE55 row: the face carries a RACE55 port. -/
theorem coded_port {r r' : Role} {row row' : ℕ} {out : Direction 3}
    (hrow : ∀ e, inventoryTileAt row e = (nativeTile r e).map code)
    (hrow' : ∀ e, inventoryTileAt row' e = (nativeTile r' e).map code)
    (hkind : ∀ e b, nativeTile r e = some b → RetKind b)
    (hkind' : ∀ e b, nativeTile r' e = some b → RetKind b)
    (hmem : inventoryTileAt row' ∈ Tile.Construction.Return.Generated.receivers
        (inventoryTileAt row) out) :
    ∃ b, nativeTile r out = some b ∧ nativeTile r' out.opposite = some b := by
  obtain ⟨l, hl, -, hl'⟩ := (mem_receivers _ _ _).mp hmem
  rw [hrow] at hl
  rw [hrow'] at hl'
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨b', hb', hbb⟩ := Option.map_eq_some_iff.mp hl'
  have hbk := hkind _ _ hb
  have := code_inj hbk (hkind' _ _ hb') (isOut_of_retKind hbk) hbb
  subst this
  exact ⟨b', hb, hb'⟩

theorem retKind_ain0 (e : Direction 3) (b : BaseLabel) (h : nativeTile .ain0 e = some b) :
    RetKind b := by
  have hp := (Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | ainIn => exact Or.inr (Or.inr (Or.inl rfl))
  | ainOut => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- **The AIN seam receiver**: row `start 91` sends `A` on `sOut 91` to the AIN row `199`. -/
theorem seam_receivers :
    Tile.Construction.Return.Generated.receivers (inventoryTileAt (startRow ⟨91, by omega⟩))
        (sOut ⟨91, by omega⟩) = {inventoryTileAt 199} := by
  obtain ⟨out, hout⟩ := retRoute_receivers 91 (by rw [retRoute_length]; omega)
  rw [decode_row, decode_row, retRoute_start 91 (by omega), retRoute_92,
    ← startRow_eq ⟨91, by omega⟩] at hout
  suffices hd : out = sOut ⟨91, by omega⟩ by rw [← hd]; exact hout
  have hmem : inventoryTileAt 199 ∈
      Tile.Construction.Return.Generated.receivers (inventoryTileAt (startRow ⟨91, by omega⟩))
          out := by
    rw [hout]; exact Finset.mem_singleton_self _
  obtain ⟨b, hb, hb'⟩ := coded_port (startRow_face _) ain0_faces
    (retKind_start _) retKind_ain0 hmem
  have hp := (Race55Source.nativeTile_some_iff _ _ _).mp hb
  cases hp with
  | startOut => rfl
  | startIn =>
    exfalso
    have hq := (Race55Source.nativeTile_some_iff _ _ _).mp hb'
    generalize hl : sInLabel ⟨91, by omega⟩ = l at hq
    cases hq <;> (unfold sInLabel at hl; split at hl <;> cases hl)

set_option linter.constructorNameAsVariable false in
theorem seam_mem_proof {t : Tile.Construction.Return.Generated.PhysicalTile}
    (h : t ∈ Tile.Construction.Return.Generated.receivers
        (inventoryTileAt (startRow ⟨91, by omega⟩))
      (sOut ⟨91, by omega⟩)) : t = inventoryTileAt 199 := by
  rw [seam_receivers] at h
  exact Finset.mem_singleton.mp h

attribute [local irreducible] Tile.Construction.Return.Generated.inventoryTileAt startRow

end Tile.Construction.Race.RetFibre



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Race in
open Tile.Construction.Race.RetFibre in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry) in
open Tile.Construction.Return.RetNativeJ (rotD fN sideName) in
open Tile.Construction.Return.RetLabels in
open Tile.Construction.Return.RetRows in
open Tile.Construction.Family.CensusA (RetFree) in
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily sIn sOut sInLabel sOutLabel) in
open Tile.Construction.Native.QT (rhoPow) in
theorem solution :
    ∀ {t : Tile.Construction.Return.Generated.PhysicalTile}
    (h : t ∈ Tile.Construction.Return.Generated.receivers
        (inventoryTileAt (startRow ⟨91, by omega⟩))
      (sOut ⟨91, by omega⟩)),
    t = inventoryTileAt 199 :=
  @Tile.Construction.Race.RetFibre.seam_mem_proof
end
