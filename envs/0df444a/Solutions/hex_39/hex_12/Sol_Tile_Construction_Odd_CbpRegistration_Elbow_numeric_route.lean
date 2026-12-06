-- Prove2me | solution 1 for Tile.Construction.Odd.CbpRegistration.Elbow.numeric_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:50:39.584792+00:00
-- url     : https://prove2.me/submissions/2e030282-178d-4a71-ba3e-db3073be09e5

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp
import Definitions.hex_a3.hex_f3.Def_Tile_Construction_Odd_CbpRegistration_part2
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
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
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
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
import Init.Prelude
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat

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

/-- **`p` has `n` as a neighbour exactly when `n` has `p` as one**, along the
opposite direction.  This is the whole of why a placement's blast radius is the
six cells around it. -/
theorem nbr_opposite_nbr (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e.opposite) e = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

theorem nbr_eq_iff (p n : Geometry.Position d) (e : Geometry.Direction d) :
    nbr p e = n ↔ p = nbr n e.opposite := by
  constructor
  · rintro rfl
    rw [nbr_nbr_opposite]
  · rintro rfl
    exact nbr_opposite_nbr n e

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

-- source: Tile.Construction.Passes.Choice
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Choice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace DeclRun

variable {S : System d Label}

end DeclRun

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

theorem origin_one : D.origin 1 = D.shift := by
  funext i
  simp [origin, Position.translate]

theorem origin_apply (k : ℕ) (a : Fin d) : D.origin k a = (k : ℤ) * D.shift a := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
      simp only [origin, Position.translate_apply, ih]
      push_cast
      ring

@[simp] theorem stations_cons (s : D.State) (σ : D.Sym) (w : List D.Sym) :
    D.stations s (σ :: w) = (s, σ, w) :: D.stations (D.step s σ) w := rfl

theorem Extent.hit (E : D.Extent) (j : ℕ) (hj : 1 ≤ j) (p q : Position d)
    (hq : E.lo ≤ q E.axis ∧ q E.axis ≤ E.hi)
    (hp : E.lo ≤ p E.axis ∧ p E.axis ≤ E.hi)
    (heq : Position.translate (D.origin j) q = p) :
    j = 1 ∧ q E.axis = E.hi ∧ p E.axis = E.lo := by
  have hax := congrFun heq E.axis
  rw [Position.translate_apply, D.origin_apply, E.shift_axis] at hax
  obtain ⟨hlo, hhi⟩ := hq
  obtain ⟨hp1, hp2⟩ := hp
  have hpos := E.lo_lt_hi
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [Nat.cast_one, one_mul] at hax
    exact ⟨rfl, by omega, by omega⟩
  · exfalso
    have hmul : (2 : ℤ) * (E.hi - E.lo) ≤ (j : ℤ) * (E.hi - E.lo) := by
      apply mul_le_mul_of_nonneg_right _ (by omega)
      exact_mod_cast h2
    have hneg : (j : ℤ) * (E.lo - E.hi) = -((j : ℤ) * (E.hi - E.lo)) := by ring
    linarith [hmul, hax, hlo, hhi, hp1, hp2, hpos, hneg]

theorem Extent.separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s σ s' σ', ∀ q ∈ D.template s σ, ∀ q' ∈ D.template s' σ',
      Position.translate (D.origin j) q.1.1 ≠ q'.1.1 := by
  intro j hj s σ s' σ' q hq q' hq' heq
  obtain ⟨rfl, hqhi, hq'lo⟩ := Extent.hit D E j hj q'.1.1 q.1.1 (E.extent s σ q hq)
    (E.extent s' σ' q' hq') heq
  apply E.faces_apart _ (E.hi_face s σ q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.lo_face s' σ' q' hq' hq'lo

theorem Extent.exit_separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s σ s' σ', D.live s' σ' = true →
      ∀ q ∈ D.template s σ, Position.translate (D.origin j) q.1.1 ≠ (D.exit s' σ' true).1 := by
  intro j hj s σ s' σ' hlive q hq heq
  obtain ⟨rfl, hqhi, hlo⟩ := Extent.hit D E j hj (D.exit s' σ' true).1 q.1.1 (E.extent s σ q hq)
    (E.exit_extent s' σ' hlive) heq
  apply E.faces_apart _ (E.hi_face s σ q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.exit_lo s' σ' hlive hlo

end Driver

end Tile.Construction.Passes.Choice



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

theorem complete_of_completeB (h : D.completeB = true) : D.Complete := by
  unfold completeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  constructor
  · intro b bp x hx q c hc
    have hbb : (b, bp) ∈ ([(false, false), (false, true), (true, false), (true, true)] :
        List (Bool × Bool)) := by cases b <;> cases bp <;> simp
    have := hs _ hbb x hx q (mem_directions q)
    rw [hc] at this
    simpa using this
  · intro v hv q L hL
    have := he v hv q (mem_directions q)
    rw [hL] at this
    simpa using this

end Data

theorem mem_selIndex_lookup (S : System 3 Label) (key : PortKey 3 Label) (v : PTile) :
    v ∈ (selIndex S).lookup key ↔ v ∈ S.tileSet ∧ v key.1 = key.2 := by
  unfold PortIndex.lookup
  split_ifs with hk
  · simp [selIndex]
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro hv hvk
    apply hk
    simp only [selIndex, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨v, hv, key.1, by rw [hvk]⟩

/-- The receivers through `selIndex` of a labelled face. -/
theorem mem_indexedIncoming (S : System 3 Label) (hS : S.glue = physics) (u : PTile)
    (o : Direction 3) (L : Label) (hu : u o = some L) (v : PTile) :
    v ∈ indexedIncoming S (selIndex S) u o ↔ v ∈ S.tileSet ∧ v o.opposite = some L := by
  unfold indexedIncoming
  rw [hu]
  simp only [hS, physics, Nat.lt_irrefl, zero_lt_one, if_true]
  exact mem_selIndex_lookup S _ v

/-- `selIndex` is exact at every tile. -/
theorem exactAt_selIndex (S : System 3 Label) (hS : S.glue = physics) (u : PTile) :
    ExactAt S (selIndex S) u := by
  intro o
  ext v
  rw [mem_incomingTiles]
  cases hu : u o with
  | none =>
      simp [indexedIncoming, hu, GluePhysics.interactionLaw, GluePhysics.bond]
  | some L =>
      rw [mem_indexedIncoming S hS u o L hu]
      simp only [hS, GluePhysics.interactionLaw, GluePhysics.bond_pos_iff, physics]
      constructor
      · rintro ⟨hv, hvo⟩
        exact ⟨hv, L, hvo, rfl, zero_lt_one⟩
      · rintro ⟨hv, L', h1, h2, -⟩
        cases h2
        exact ⟨hv, h1⟩

namespace Data

variable (D : Data)

/-- **Who can receive a stock-class face.**  A tile of the system carrying a
stock class `c` at `q` (not a launch label at `+z`) is a shape tile at some
row whose slot is a site of `c`, or an extra tile with `q` an extra direction
of `c`. -/
theorem fibre_cases (S : System 3 Label) (hfor : D.Foreign S) (hC : D.Complete)
    (v : PTile) (hv : v ∈ S.tileSet) (q : Direction 3) (c : ℕ) (vals : List ℕ)
    (hq : v q = some (c, vals)) (hc : c < D.nClasses) (hnl : ¬ (q = zp ∧ c = D.launchClass)) :
    (∃ r' ∈ D.rows, ∃ x ∈ D.slots r'.b r'.bp, v = D.tile x.2.1 r' ∧
      ((r'.b, r'.bp, q, x.2.1, x.2.2) : Site) ∈ D.sitesOf c ∧
      ∃ A', x.2.1.face q = some (c, A') ∧ A'.map (evalSel D.keyOf r') = vals) ∨
    (v ∈ D.extras ∧ q ∈ D.extraDirs c) := by
  rcases hfor v hv with hs | hf
  · rcases (D.mem_stock v).1 hs with ⟨r', hr', x, hx, rfl⟩ | he
    · left
      rw [tile_apply] at hq
      cases hface : x.2.1.face q with
      | none => rw [hface] at hq; simp at hq
      | some f =>
          obtain ⟨c', A'⟩ := f
          rw [hface] at hq
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
          obtain ⟨rfl, hvals⟩ := hq
          have hcl : x.2.1.classAt q = some c' := by simp [Kind.classAt, hface]
          exact ⟨r', hr', x, hx, rfl, (hC.slots _ _ x hx q c' hcl).2, A', hface, hvals⟩
    · right
      exact ⟨he, (hC.extras v he q (c, vals) hq).2⟩
  · exact absurd (hf q (c, vals) hq hc) hnl

theorem uniqueB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (o : Direction 3) (κ κ' : Kind) (h : D.uniqueB o κ κ' = true)
    (r : Row) (hmem : D.tile κ' r ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = {D.tile κ' r} := by
  unfold uniqueB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true ] at h
      obtain ⟨⟨⟨⟨⟨hc, hnl⟩, hface'⟩, hsites⟩, hextra⟩, hclosed⟩ := h
      have hu : D.tile κ r o = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · have hk : x.2.1 = κ' := by simpa using hsites _ hsite
          rw [hk] at hA' ⊢
          rw [hface'] at hA'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
          subst hA'
          exact D.closedB_sound κ' A hclosed r r' hvals
        · exact absurd hdir hextra
      · rintro rfl
        refine ⟨hmem, ?_⟩
        rw [tile_apply, hface']
        rfl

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

theorem uniqueRowB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (hfun : D.OptsFun) (b bp : Bool) (o : Direction 3) (κ κ' : Kind)
    (h : D.uniqueRowB b bp o κ κ' = true) (r : Row) (hr : r ∈ D.rows) (hb : r.b = b)
    (hbp : r.bp = bp) (hmem : D.tile κ' r ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = {D.tile κ' r} := by
  unfold uniqueRowB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hc, hnl⟩, hface'⟩, hsA⟩, hsites⟩, hextra⟩ := h
      have hu : D.tile κ r o = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · rcases hsites _ hsite with hz | ⟨⟨hzb0, hzbp0⟩, hk0⟩
          · exact absurd rfl hz
          have hzb : r'.b = b := hzb0
          have hzbp : r'.bp = bp := hzbp0
          have hk : x.2.1 = κ' := hk0
          rw [hk] at hA' ⊢
          rw [hface'] at hA'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
          subst hA'
          have hsv : evalSel D.keyOf r' Sel.s = evalSel D.keyOf r Sel.s :=
            (List.map_inj_left.mp hvals) Sel.s hsA
          have := D.row_eq_of_opts hfun r r' hr hr' hsv (hzb.trans hb.symm)
            (hzbp.trans hbp.symm)
          rw [this]
        · exact absurd hdir hextra
      · rintro rfl
        refine ⟨hmem, ?_⟩
        rw [tile_apply, hface']
        rfl

theorem emptyB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (d : Direction 3) (κ : Kind) (h : D.emptyB d κ = true) (r : Row) :
    indexedIncoming S (selIndex S) (D.tile κ r) d = ∅ := by
  unfold emptyB at h
  cases hf : κ.face d with
  | none =>
      have hu : D.tile κ r d = none := by rw [tile_apply, hf]; rfl
      simp [indexedIncoming, hu]
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true ] at h
      obtain ⟨⟨⟨hc, hnl⟩, hsites⟩, hextra⟩ := h
      have hu : D.tile κ r d = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ d _ hu]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro hv hvo
      have hnl' : ¬ (d.opposite = zp ∧ c = D.launchClass) := by
        rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
      rcases D.fibre_cases S hfor hC v hv d.opposite c _ hvo hc hnl' with
        ⟨r', -, x, -, -, hsite, -⟩ | ⟨-, hdir⟩
      · have hk := hsites _ hsite
        simp at hk
      · exact hextra hdir

theorem othersB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (occ : List (Position 3)) (p : Position 3) (κ : Kind) (o : Direction 3)
    (h : D.othersB occ p κ o = true) (r : Row) :
    ∀ e, e ≠ o → nbr p e ∈ occ.toFinset ∨
      indexedIncoming S (selIndex S) (D.tile κ r) e = ∅ := by
  intro e he
  have hh := List.all_eq_true.mp h e (mem_directions e)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh with (hh | hh) | hh
  · exact absurd hh he
  · exact Or.inl (List.mem_toFinset.mpr hh)
  · exact Or.inr (D.emptyB_sound S hS hfor hC e κ hh r)

theorem choiceB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (b : Bool) (o : Direction 3) (κ : Kind) (h : D.choiceB b o κ = true)
    (r : Row) (hr : r ∈ D.rows)
    (hmem : ∀ o' ∈ D.opts r.s b,
      D.tile (D.choiceKind b o'.1) ⟨r.s, b, o'.1, o'.2⟩ ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = D.choiceTiles r.s b := by
  unfold choiceB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true ] at h
      obtain ⟨⟨⟨⟨⟨⟨hA, hc⟩, hnl⟩, hsites⟩, hextra⟩, hf0⟩, hf1⟩ := h
      subst hA
      have hu : D.tile κ r o = some (c, [r.s]) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu]
      simp only [choiceTiles, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · have hk : r'.b = b ∧ x.2.1 = D.choiceKind r'.b r'.bp := by
            simpa using hsites _ hsite
          obtain ⟨hb, hkind⟩ := hk
          subst hb
          have hface := hA'
          rw [hkind] at hface
          have hcases : A' = [Sel.s] := by
            cases hbp : r'.bp
            · rw [hbp, hf0] at hface
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hface
              exact hface.symm
            · rw [hbp, hf1] at hface
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hface
              exact hface.symm
          subst hcases
          simp only [List.map_cons, List.map_nil, evalSel, List.cons.injEq, and_true] at hvals
          have hopt := ((D.mem_rows r').1 hr').2
          refine ⟨(r'.bp, r'.t), ?_, ?_⟩
          · rw [← hvals]; exact hopt
          · rw [hkind]
            obtain ⟨s', b', bp', t'⟩ := r'
            simp only at hvals ⊢
            subst hvals
            rfl
        · exact absurd hdir hextra
      · rintro ⟨o', ho', rfl⟩
        refine ⟨hmem o' ho', ?_⟩
        rw [tile_apply]
        cases hbp : o'.1
        · rw [hf0]; rfl
        · rw [hf1]; rfl

theorem zm_eq_opposite_zp : zp.opposite = zm := rfl

theorem ym_eq_opposite_yp : yp.opposite = ym := rfl

theorem exitLUB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (κ : Kind) (h : D.exitLUB κ = true) (r : Row)
    (hmem : D.luTile r.t ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) zp = {D.luTile r.t} := by
  unfold exitLUB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hf, hc⟩, hsites⟩, hextra⟩, hlu⟩, hclosed⟩ := h
  have hu : D.tile κ r zp = some (D.launchClass, [r.t]) := by
    rw [tile_apply, hf]; rfl
  ext v
  rw [mem_indexedIncoming S hS _ zp _ hu, Finset.mem_singleton, zm_eq_opposite_zp]
  constructor
  · rintro ⟨hv, hvo⟩
    have hnl : ¬ (zm = zp ∧ D.launchClass = D.launchClass) := by
      rintro ⟨h1, -⟩; exact absurd h1 (by decide)
    rcases D.fibre_cases S hfor hC v hv zm D.launchClass _ hvo hc hnl with
      ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
    · have hk : x.2.1 = D.luKind := by simpa using hsites _ hsite
      rw [hk] at hA' ⊢
      rw [hlu] at hA'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
      subst hA'
      unfold luTile
      apply D.closedB_sound D.luKind [Sel.s] hclosed
      simpa [evalSel] using hvals
    · exact absurd hdir hextra
  · rintro rfl
    refine ⟨hmem, ?_⟩
    unfold luTile
    rw [tile_apply, hlu]
    rfl

theorem exitHeadB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (κ : Kind) (h : D.exitHeadB κ = true) (r : Row)
    (hlive : D.keyOf r.t ∈ D.liveKeys) (hextras : ∀ v ∈ D.extras, v ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) yp = {D.head (D.keyOf r.t)} := by
  unfold exitHeadB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hf, hc⟩, hsites⟩, hheads⟩ := h
  have hk := hheads _ hlive
  have hu : D.tile κ r yp = some (D.resetClass, [D.keyOf r.t]) := by
    rw [tile_apply, hf]; rfl
  ext v
  rw [mem_indexedIncoming S hS _ yp _ hu, Finset.mem_singleton, ym_eq_opposite_yp]
  constructor
  · rintro ⟨hv, hvo⟩
    have hnl : ¬ (ym = zp ∧ D.resetClass = D.launchClass) := by
      rintro ⟨h1, -⟩; exact absurd h1 (by decide)
    rcases D.fibre_cases S hfor hC v hv ym D.resetClass _ hvo hc hnl with
      ⟨r', -, x, -, -, hsite, -⟩ | ⟨hve, -⟩
    · exact absurd rfl (hsites _ hsite)
    · have hmemf : v ∈ D.extras.filter
          fun v => decide (v ym = some (D.resetClass, [D.keyOf r.t])) :=
        List.mem_filter.mpr ⟨hve, by simpa using hvo⟩
      rw [hk] at hmemf
      simpa using hmemf
  · rintro rfl
    have hmemf : D.head (D.keyOf r.t) ∈
        D.extras.filter fun v => decide (v ym = some (D.resetClass, [D.keyOf r.t])) := by
      rw [hk]; simp
    obtain ⟨hve, hvo⟩ := List.mem_filter.mp hmemf
    exact ⟨hextras _ hve, by simpa using hvo⟩

theorem routeB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (hfun : D.OptsFun) (b bp final : Bool) (r : Row) (hr : r ∈ D.rows)
    (hb : r.b = b) (hbp : r.bp = bp) (alt : Option PTile)
    (hstock : D.stock ⊆ S.tileSet)
    (hmemc : ∀ o' ∈ D.opts r.s b,
      D.tile (D.choiceKind b o'.1) ⟨r.s, b, o'.1, o'.2⟩ ∈ S.tileSet)
    (hexit : final = true → D.keyOf r.t ∈ D.liveKeys)
    (hlu : final = false → D.luTile r.t ∈ S.tileSet) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, D.tile x.2.1 r ∈ S.tileSet) →
      (∀ x ∈ l, x.2.2 = Mode.choice →
        Entry.tiles ((x.1, D.tile x.2.1 r), alt) = D.choiceTiles r.s b) →
      D.routeB b bp final occ l = true → ∀ last, l.getLast? = some last →
      RouteOKC S (selIndex S) occ.toFinset
        (l.map (D.slotEntry r alt) ++ [(D.exitMove final last.1 r, none)]) := by
  intro l
  induction l with
  | nil => intro occ _ _ h; simp [routeB] at h
  | cons x rest ih =>
      intro occ hmem hopt h last hlast
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          simp only [routeB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hfresh, hexitB⟩, hothers⟩ := h
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, RouteOKC,
            and_true]
          refine ⟨if final then yp else zp, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · cases final <;> rfl
          · cases final <;> simpa [exitMove, slotEntry] using hfresh
          · cases final with
            | false =>
                rw [if_neg (by decide)] at hexitB
                exact D.exitLUB_sound S hS hfor hC x.2.1 hexitB r (hlu rfl)
            | true =>
                rw [if_pos rfl] at hexitB
                exact D.exitHeadB_sound S hS hfor hC x.2.1 hexitB r (hexit rfl)
                  (fun v hv => hstock ((D.mem_stock v).2 (Or.inr hv)))
          · exact D.othersB_sound S hS hfor hC occ x.1 x.2.1 _ hothers r
      | cons y rest' =>
          have hlast' : (y :: rest').getLast? = some last := by
            simpa [List.getLast?_cons_cons] using hlast
          simp only [routeB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨hpos, hfresh⟩, hrecv⟩, hothers⟩, hrest⟩ := h
          simp only [List.map_cons, List.cons_append, RouteOKC]
          refine ⟨⟨routeDirection x.1 y.1, hpos, ?_, ?_, ?_⟩, ?_⟩
          · simpa [slotEntry] using hfresh
          · show indexedIncoming S (selIndex S) (D.tile x.2.1 r) _ =
              Entry.tiles (D.slotEntry r alt y)
            cases hm : y.2.2 with
            | plain =>
                rw [hm, Bool.or_eq_true] at hrecv
                have hy := hmem y (by simp)
                rcases hrecv with hrecv | hrecv
                · rw [D.uniqueB_sound S hS hfor hC _ x.2.1 y.2.1 hrecv r hy]
                  simp [slotEntry, hm, Entry.tiles]
                · rw [D.uniqueRowB_sound S hS hfor hC hfun b bp _ x.2.1 y.2.1 hrecv r hr hb hbp hy]
                  simp [slotEntry, hm, Entry.tiles]
            | choice =>
                rw [hm] at hrecv
                rw [D.choiceB_sound S hS hfor hC b _ x.2.1 hrecv r hr hmemc]
                have := hopt y (by simp) hm
                rw [show D.slotEntry r alt y = ((y.1, D.tile y.2.1 r), alt) by
                  simp [slotEntry, hm]]
                exact this.symm
          · exact D.othersB_sound S hS hfor hC occ x.1 x.2.1 _ hothers r
          · have := ih (x.1 :: occ) (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
              (fun z hz => hopt z (List.mem_cons_of_mem _ hz)) hrest last hlast'
            simpa [List.toFinset_cons, slotEntry] using this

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

theorem WF.pick_lt (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) :
    (D.pick s b a).2 < D.n :=
  (hW.opts_prop s hs b).2.2 _ (hW.pick_mem s hs b a)

theorem WF.slot_mem_stock (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) (x : Slot)
    (hx : x ∈ D.slots b (D.pick s b a).1) :
    D.tile x.2.1 (D.rowOf s b a) ∈ D.stock :=
  D.tile_mem_stock _ (hW.rowOf_mem s hs b a) x hx

/-- The entry set of the choice cell is the set of option tiles. -/
theorem WF.choice_tiles (hW : D.WF) (s : ℕ) (hs : s < D.n) (b a : Bool) (x : Slot)
    (hx : x ∈ D.slots b (D.pick s b a).1) (hc : x.2.2 = Mode.choice) :
    Entry.tiles ((x.1, D.tile x.2.1 (D.rowOf s b a)), D.altOf s b a) = D.choiceTiles s b := by
  have hk : x.2.1 = D.choiceKind b (D.pick s b a).1 := by
    have := List.all_eq_true.mp (hW.choice b (D.pick s b a).1) x hx
    simpa [hc] using this
  rw [hk]
  unfold choiceTiles altOf rowOf pick
  rcases hW.opts_cases s hs b with ⟨o, ho⟩ | ⟨o₀, o₁, ho⟩
  · rw [ho]; cases a <;> simp [Entry.tiles]
  · rw [ho]
    cases a <;> simp [Entry.tiles] <;> exact Finset.pair_comm _ _

theorem driver_step_val (hW : D.WF) (s : Fin D.n) (σ : Bool × Bool) :
    (D.driver.step s σ).val = (D.pick s σ.1 σ.2).2 := by
  show (if h : (D.pick s σ.1 σ.2).2 < D.n then (⟨_, h⟩ : Fin D.n) else s).val = _
  rw [dif_pos (hW.pick_lt s s.isLt σ.1 σ.2)]

theorem carried_union_parent (b final : Bool) :
    ({readGuard b, exitGuard final} ∪ {pos (-1) 1 0} : Finset (Position 3)) =
      (occList b final).toFinset := by
  ext p
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, occList,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  tauto

theorem template_positions (s : Fin D.n) (σ : Bool × Bool) :
    ((D.driver.template s σ).map fun e => e.1.1) =
      (D.slots σ.1 (D.pick s σ.1 σ.2).1).map Prod.fst := by
  show ((D.slots σ.1 _).map (D.slotEntry _ _)).map (fun e => e.1.1) = _
  rw [List.map_map]
  rfl

/-- **The SELECT driver owes only its checked shapes.**  In every
temperature-one system containing the stock whose other tiles are foreign,
every obligation of the generic pass theorem with declared choices holds. -/
theorem driver_obligations (hW : D.WF) (S : System 3 Label) (hS : S.glue = physics)
    (hstock : D.stock ⊆ S.tileSet) (hfor : D.Foreign S) :
    D.driver.Obligations S (selIndex S) where
  head_first := by
    intro s σ
    show ((D.slots σ.1 _).map (D.slotEntry _ _)).head? = some ((pos (-1) 1 1, D.luTile s), none)
    rw [List.head?_map, hW.head]
    simp [slotEntry, hW.tile_lu, rowOf]
  nodup := by
    intro s σ final _
    rw [template_positions]
    show ((D.slots σ.1 _).map Prod.fst ++ [(D.exitMove final (pos 31 1 0) _).1]).Nodup
    rw [exitMove_fst]
    exact hW.nodup _ _ _
  route := by
    intro s σ final hlive
    obtain ⟨b, a⟩ := σ
    have hs := s.isLt
    have hr := hW.rowOf_mem s hs b a
    have hroute := D.routeB_sound S hS hfor (D.complete_of_completeB hW.complete)
      hW.optsFun_prop b (D.pick s b a).1 final (D.rowOf s b a) hr rfl rfl (D.altOf s b a) hstock
      (by
        intro o' ho'
        apply hstock
        have hr' : (⟨s, b, o'.1, o'.2⟩ : Row) ∈ D.rows := (D.mem_rows _).2 ⟨hs, ho'⟩
        obtain ⟨x, hx, hxk⟩ := List.any_eq_true.mp (hW.choiceMem b o'.1)
        have := D.tile_mem_stock _ hr' x hx
        simp only [decide_eq_true_eq] at hxk
        rwa [hxk] at this)
      (by
        intro hf
        have := hlive hf
        simpa [driver, rowOf] using this)
      (by
        intro _
        apply hstock
        exact hW.luTile_mem _ (hW.pick_lt s hs b a))
      (D.slots b (D.pick s b a).1) (occList b final)
      (fun x hx => hstock (hW.slot_mem_stock s hs b a x hx))
      (fun x hx hc => hW.choice_tiles s hs b a x hx hc)
      (hW.routes b (D.pick s b a).1 final)
    obtain ⟨last, hlast⟩ : ∃ last, (D.slots b (D.pick s b a).1).getLast? = some last := by
      have := hW.last b (D.pick s b a).1
      cases h : (D.slots b (D.pick s b a).1).getLast? with
      | none => rw [h] at this; simp at this
      | some l => exact ⟨l, rfl⟩
    have hlastpos : last.1 = pos 31 1 0 := by
      have := hW.last b (D.pick s b a).1
      rw [hlast] at this
      simpa using this
    have h := hroute last hlast
    rw [hlastpos] at h
    show RouteOKC S (selIndex S) ({readGuard b, exitGuard final} ∪ {pos (-1) 1 0}) _
    rw [carried_union_parent]
    exact h
  exit_nonfinal := by
    intro s σ σ'
    show (pos (-1) 1 1, D.luTile (D.driver.step s σ).val) =
      (Position.translate (pos (-32) 0 0) (nbr (pos 31 1 0) zp), D.luTile (D.pick s σ.1 σ.2).2)
    rw [driver_step_val hW]
    congr 1
    decide
  parent_produced := by
    intro s σ σ' final p hp
    simp only [driver, Finset.mem_singleton] at hp
    subst hp
    obtain ⟨last, hlast⟩ : ∃ last, (D.slots σ.1 (D.pick s σ.1 σ.2).1).getLast? = some last := by
      have := hW.last σ.1 (D.pick s σ.1 σ.2).1
      cases h : (D.slots σ.1 (D.pick s σ.1 σ.2).1).getLast? with
      | none => rw [h] at this; simp at this
      | some l => exact ⟨l, rfl⟩
    have hlastpos : last.1 = pos 31 1 0 := by
      have := hW.last σ.1 (D.pick s σ.1 σ.2).1
      rw [hlast] at this
      simpa using this
    refine ⟨D.slotEntry (D.rowOf s σ.1 σ.2) (D.altOf s σ.1 σ.2) last,
      List.mem_map.mpr ⟨last, List.mem_of_getLast? hlast, rfl⟩, ?_⟩
    show pos (-1) 1 0 = Position.translate (pos (-32) 0 0) last.1
    rw [hlastpos]
    decide
  separated := (selectExtent hW).separated
  exit_separated := (selectExtent hW).exit_separated
  exact := fun _ _ _ _ => exactAt_selIndex S hS _

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem tile_elbow (D : Data) (κ : Kind) (r : Row) : D.elbow.tile κ r = D.tile κ r := rfl

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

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

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

theorem srcSys_obligations (T : BFSelectTable) :
    T.base.data.driver.Obligations (srcSys T) (selIndex (srcSys T)) :=
  T.base.data.driver_obligations T.base.wf (srcSys T) rfl (subset_refl _)
    (fun v hv => Or.inl hv)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Passes.Out.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

end Tile.Construction.Passes.Out.PrefixEffect

namespace Tile.Construction.Passes.Out.PrefixEffect.SameMachine

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

variable {D D' : Data}

end Tile.Construction.Passes.Out.PrefixEffect.SameMachine

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

theorem pick_of_single {D : Data} {s : Nat} {b : Bool} {o : Bool × Nat}
    (h : D.opts s b = [o]) : D.pick s b false = o := by
  rw [pick_false, h]; rfl

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Generic

end Tile.Construction.Passes.Out.PrefixEffect



end

-- source: Tile.Construction.Odd.CbpRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Odd.CbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace Elbow

theorem swapFace_involutive (e : Direction 3) : swapFace (swapFace e) = e := by
  obtain ⟨axis,sign⟩ := e
  fin_cases axis <;> cases sign <;> rfl

theorem swapFace_opposite (e : Direction 3) :
    swapFace e.opposite = (swapFace e).opposite := by
  obtain ⟨axis,sign⟩ := e
  fin_cases axis <;> cases sign <;> rfl

theorem faceFor_involutive (l : Label) (e : Direction 3) :
    faceFor l (faceFor l e) = e := by
  unfold faceFor
  split_ifs
  · exact swapFace_involutive e
  · rfl

theorem faceFor_opposite (l : Label) (e : Direction 3) :
    faceFor l e.opposite = (faceFor l e).opposite := by
  unfold faceFor
  split_ifs
  · exact swapFace_opposite e
  · rfl

/-- All four installed sides have these same symbolic shape constructors;
only their row-machine objects differ. No row list is expanded. -/
theorem source_slots (side : Fin 4) (read write : Bool) :
    (Tile.Construction.Family.Select.oddData side).slots read write = BF0o.slots read write := by
  fin_cases side <;> rfl

/-- The untouched source suffix has three structural regions: the
west store column above height one, the far guide, and the eastern route.
This projects scalar coordinates of the original shapes only. -/
theorem tail_slab (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11) :
    (x.1 0 = -1 ∧ 2 ≤ x.1 2) ∨ 17 ≤ x.1 1 ∨ 2 ≤ x.1 0 := by
  rw [source_slots] at hx
  cases read <;> cases write
  all_goals simp only [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.drop_succ_cons,List.drop_zero,List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals repeat' rcases hx with rfl | hx
  all_goals try subst x
  all_goals norm_num [pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The removed cell has just its two original store neighbours among all
source slots. Only the first eleven slots need individual positions; the
whole remaining suffix is excluded by its structural slab. -/
theorem removed_neighbours (side : Fin 4) (read write : Bool)
    (p : Position 3) (e : Direction 3)
    (hp : p ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).map Prod.fst)
    (hit : nbr p e = anchor read + pos (-1) 0 0) :
    (p = anchor read ∧ e = xm) ∨
      (p = anchor read + pos (-1) 0 1 ∧ e = zm) := by
  have hs := List.take_append_drop 11 ((Tile.Construction.Family.Select.oddData side).slots read
      write)
  rw [← hs,List.map_append,List.mem_append] at hp
  rcases hp with hp | hp
  · rw [source_slots] at hp
    have hpos := (nbr_eq_iff p _ e).mp hit
    subst p
    obtain ⟨axis,sign⟩ := e
    cases read <;> cases write <;> fin_cases axis <;> cases sign
    all_goals simp [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
      anchor,nbr,Position.translate,Direction.step,Direction.opposite,
      AxisSign.opposite,AxisSign.coefficient,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,
          Fin.ext_iff,pos,funext_iff,
      Fin.forall_fin_succ,xm,zm] at hp ⊢
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have slab := tail_slab side read write x hx
    have hpos := (nbr_eq_iff x.1 _ e).mp hit
    have near := near_removed read e
    rw [← hpos] at near
    rcases slab with ⟨h1,h2⟩ | h | h <;> omega

theorem source_sites (side : Fin 4) :
    (Tile.Construction.Family.Select.oddData side).sites = BF0o.sites := by
  fin_cases side <;> rfl

/-- Completeness of the original symbolic site index confines every moved
label to one of the three original store constructors. Only the eight
original class slices are projected; machine rows are not inspected. -/
theorem moved_kind_at_store (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write)
    (e : Direction 3) (c : Nat) (selectors : List Sel)
    (hf : x.2.1.face e = some (c,selectors)) (hc : movedClass c) :
    ∃ j : Nat, j < 3 ∧
      (((Tile.Construction.Family.Select.oddData side).slots read write)[8+j]?).map
        (fun z => z.2.1) = some x.2.1 := by
  have hC := Data.complete_of_completeB _ (Tile.Construction.Passes.Cbp.StationLinks.odd_wf
      side).complete
  have hclass : x.2.1.classAt e = some c := by
    simp only [Kind.classAt,hf,Option.map_some]
  have hs := (hC.slots read write x hx e c hclass).2
  unfold Data.sitesOf at hs
  rw [source_sites] at hs
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change _ ∈ [_,_] at hs
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  all_goals rcases hs with ⟨hr,hw,_,hk,_⟩ | ⟨hr,hw,_,hk,_⟩
  all_goals subst read; subst write; rw [hk]; fin_cases side
  all_goals first
    | exact ⟨0,by omega,rfl⟩
    | exact ⟨1,by omega,rfl⟩
    | exact ⟨2,by omega,rfl⟩

/-- A constructor carrying a moved class cannot occur in the untouched prefix
or suffix. Projecting its one source marker avoids comparing whole
tiles or evaluating any rows. -/
theorem untouched_no_moved (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11)
    (e : Direction 3) (c : Nat) (selectors : List Sel)
    (hf : x.2.1.face e = some (c,selectors)) : ¬ movedClass c := by
  intro moved
  have hxall : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  obtain ⟨j,hj,hkind⟩ := moved_kind_at_store side read write x hxall e c selectors hf moved
  have hm : marker j x.2.1 ∈
      (((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
        ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11).map
          (fun z => marker j z.2.1) := List.mem_map.mpr ⟨x,hx,rfl⟩
  rw [source_slots] at hm hkind
  cases read <;> cases write <;> interval_cases j
  all_goals change some _ = some _ at hkind
  all_goals have hk := Option.some.inj hkind
  all_goals rw [← hk] at hm
  all_goals simp only [marker,BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.map,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    List.map_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    Nat.reduceEqDiff,ite_true,ite_false] at hm
  all_goals repeat' rcases hm with hm | hm
  all_goals cases hm

theorem transport_of_forwards {old new : PTile}
    (forward : ∀ e l, old e = some l → new (faceFor l e) = some l)
    (backward : ∀ e l, new e = some l → old (faceFor l e) = some l) :
    TileTransport old new := by
  intro e l
  constructor
  · exact backward e l
  · intro h
    simpa only [faceFor_involutive] using forward (faceFor l e) l h

theorem sa_tile_transport (a q : Label)
    (ha : movedClass a.1) (hq : ¬ movedClass q.1) :
    TileTransport (mk (some a) (some q) none none none none)
      (mk none (some q) none none none (some a)) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,ha,hq,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

theorem middle_tile_transport (a b : Label)
    (ha : movedClass a.1) (hb : movedClass b.1) :
    TileTransport (mk none (some a) none none none (some b))
      (mk (some b) none none none (some a) none) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,ha,hb,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

theorem sb_tile_transport (b q : Label)
    (hb : movedClass b.1) (hq : ¬ movedClass q.1) :
    TileTransport (mk none none none none (some b) (some q))
      (mk none (some b) none none none (some q)) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,hb,hq,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

theorem tile_eq_mk (D : Data) (k : Tile.Construction.Select.Select.Kind) (r : Row) :
    D.tile k r = mk
      (k.fxm.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fxp.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fym.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fyp.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fzm.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fzp.map fun f => (f.1,f.2.map (evalSel D.keyOf r))) := by
  funext e
  unfold Data.tile Kind.face mk
  split_ifs <;> rfl

/-- All three original store tiles obey the same full-tile transport for
arbitrary row states. The matched source constructors are projected before
evaluating their symbolic faces. -/
theorem actual_store_transport (side : Fin 4) (read write : Bool) (r : Row)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots read write).drop 8 = a :: b :: c ::
        rest) :
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile a.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1) r) ∧
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile b.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.elbowKind a.2.1 b.2.1) r) ∧
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile c.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1) r) := by
  rw [source_slots] at hd
  cases read <;> cases write
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp only [tile_eq_mk,Tile.Construction.Passes.Cbp.Elbow.saKind,
      Tile.Construction.Passes.Cbp.Elbow.elbowKind,Tile.Construction.Passes.Cbp.Elbow.sbKind,
    BF0o.k8,BF0o.k9,BF0o.k10,BF0o.k11,BF0o.k133,BF0o.k134,
    BF0o.k195,BF0o.k196,BF0o.k197,BF0o.k252,BF0o.k253,BF0o.k254,
    Option.map_none,Option.map_some,List.map_cons,List.map_nil,evalSel]
  all_goals constructor
  all_goals first
    | (apply sa_tile_transport <;> simp [movedClass])
    | constructor
  all_goals first
    | (apply middle_tile_transport <;> simp [movedClass])
    | (apply sb_tile_transport <;> simp [movedClass])

theorem slot_preimage (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp) :
    ∃ y ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp,
      TileTransport ((Tile.Construction.Family.Select.oddData side).tile y.2.1 r)
        ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
  obtain ⟨a,b,c,rest,hd,_,hn⟩ := actual_slots side r.b r.bp
  have hr : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  have ha : a ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8)
    rw [hd]
    simp
  have hb : b ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8)
    rw [hd]
    simp
  have hc : c ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8)
    rw [hd]
    simp
  have ht := actual_store_transport side r.b r.bp r a b c rest hd
  rw [hn,List.mem_append] at hx
  rcases hx with hp | hp
  · refine ⟨x,List.mem_of_mem_take hp,?_⟩
    apply untouched_tile
    intro e cls selectors hf
    exact untouched_no_moved side r.b r.bp x (List.mem_append.mpr (Or.inl hp)) e cls selectors hf
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · exact ⟨a,ha,ht.1⟩
    · exact ⟨b,hb,ht.2.1⟩
    · exact ⟨c,hc,ht.2.2⟩
    · have htail : x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 :=
        hr.symm ▸ hp
      refine ⟨x,List.mem_of_mem_drop htail,?_⟩
      apply untouched_tile
      intro e cls selectors hf
      exact untouched_no_moved side r.b r.bp x (List.mem_append.mpr (Or.inr htail)) e cls selectors
          hf

theorem extras_transport (side : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).extras) : TileTransport v v := by
  have he : (Tile.Construction.Family.Select.oddData side).extras = BF0o.extras := by
    fin_cases side <;> rfl
  rw [he] at hv
  change v ∈ [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  all_goals apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm,
    mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,movedClass,BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,
    BF0o.headFUP,BF0o.headbterm,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

/-- Every tile in the entire original elbowed numeric stock has a full-tile
old-stock preimage. Original extras are included explicitly. -/
theorem stock_preimage (side : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock) :
    ∃ u ∈ (Tile.Construction.Family.Select.oddData side).stock, TileTransport u v := by
  rcases ((Tile.Construction.Family.Select.oddData side).elbow.mem_stock v).mp hv with
    ⟨r,hr,x,hx,rfl⟩ | hextra
  · rw [Tile.Construction.Passes.Cbp.Elbow.rows_elbow] at hr
    obtain ⟨y,hy,ht⟩ := slot_preimage side r x hx
    exact ⟨(Tile.Construction.Family.Select.oddData side).tile y.2.1 r,
      (Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr y hy,ht⟩
  · exact ⟨v,((Tile.Construction.Family.Select.oddData side).mem_stock v).mpr (Or.inr hextra),
      extras_transport side v hextra⟩

/-- A singleton old receiving fibre transports to the entire new full-tile
fibre. The new successor is a source tile, not a one-face representative. -/
theorem singleton_fibre (side : Fin 4) (u v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (ht : TileTransport u v) (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).stock.filter
      (fun t => t e.opposite = some l) = {u}) :
    (Tile.Construction.Family.Select.oddData side).elbow.stock.filter
      (fun t => t (faceFor l e).opposite = some l) = {v} := by
  ext t
  simp only [Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hm,he⟩
    obtain ⟨s,hs,st⟩ := stock_preimage side t hm
    have he' := (st (faceFor l e).opposite l).mp he
    rw [← faceFor_opposite,faceFor_involutive] at he'
    have hu : s = u := by
      apply Finset.mem_singleton.mp
      rw [← hf]
      exact Finset.mem_filter.mpr ⟨hs,he'⟩
    subst s
    exact st.unique ht
  · rintro rfl
    refine ⟨hv,?_⟩
    apply (ht (faceFor l e).opposite l).mpr
    rw [← faceFor_opposite,faceFor_involutive]
    have hmem : u ∈ (Tile.Construction.Family.Select.oddData side).stock.filter
        (fun t => t e.opposite = some l) := by rw [hf]; exact Finset.mem_singleton_self u
    exact (Finset.mem_filter.mp hmem).2

theorem empty_fibre (side : Fin 4) (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).stock.filter
      (fun t => t e.opposite = some l) = ∅) :
    (Tile.Construction.Family.Select.oddData side).elbow.stock.filter
      (fun t => t (faceFor l e).opposite = some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t hm
  obtain ⟨stock,face⟩ := Finset.mem_filter.mp hm
  obtain ⟨s,hs,st⟩ := stock_preimage side t stock
  have he := (st (faceFor l e).opposite l).mp face
  rw [← faceFor_opposite,faceFor_involutive] at he
  have hmem : s ∈ (Tile.Construction.Family.Select.oddData side).stock.filter
      (fun t => t e.opposite = some l) := Finset.mem_filter.mpr ⟨hs,he⟩
  rw [hf] at hmem
  exact Finset.notMem_empty s hmem

/-- The original pre-elbow driver theorem is used at its actual singleton
option. All rows and the complete final/nonfinal route remain symbolic. -/
theorem old_numeric_route (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows)
    (ho : (Tile.Construction.Family.Select.oddData side).opts r.s r.b = [(r.bp,r.t)])
    (final : Bool)
    (live : final = true → (Tile.Construction.Family.Select.oddData side).keyOf r.t ∈
      (Tile.Construction.Family.Select.oddData side).liveKeys) :
    RouteOKC (Tile.Construction.Labels.SelExhaustion.srcSys
        (Tile.Construction.Align.Chain.oddTable side))
      (selIndex (Tile.Construction.Labels.SelExhaustion.srcSys
          (Tile.Construction.Align.Chain.oddTable side)))
      (occList r.b final).toFinset
      ((Tile.Construction.Head.EvenCbpRegistration.route
          (Tile.Construction.Family.Select.oddData side) r final).map fun m => (m,none)) := by
  rw [data_table] at hr ho live ⊢
  let T := Tile.Construction.Align.Chain.oddTable side
  have hs : r.s < T.base.data.n := ((T.base.data.mem_rows r).mp hr).1
  have hp : T.base.data.pick r.s r.b false = (r.bp,r.t) :=
      Tile.Construction.Passes.Out.PrefixEffect.pick_of_single ho
  have row : T.base.data.rowOf r.s r.b false = r := by
    cases r
    simp only [Data.rowOf,hp]
  have alt : T.base.data.altOf r.s r.b false = none := by
    have opt : T.base.data.opts r.s r.b = [(r.bp,r.t)] := ho
    simp [Data.altOf,opt]
  have h := (Tile.Construction.Labels.SelExhaustion.srcSys_obligations T).route ⟨r.s,hs⟩ (r.b,false)
      final (by
    intro hf
    simpa only [Data.driver,hp,decide_eq_true_eq] using live hf)
  simp only [Data.driver,hp,row,alt,Data.carried_union_parent] at h
  have entry : T.base.data.slotEntry r none =
      (fun x : Slot => ((x.1,T.base.data.tile x.2.1 r),none)) := by
    funext x
    dsimp only [Data.slotEntry]
    simp only [ite_self]
  rw [entry] at h
  simpa only [Tile.Construction.Head.EvenCbpRegistration.route,
      Tile.Construction.Head.EvenCbpRegistration.station,
    List.map_append,List.map_singleton,List.map_map,Function.comp_def] using h

theorem cellMap_injective (read : Bool) (p q : Position 3)
    (hp : p ≠ anchor read + pos 0 0 1) (hq : q ≠ anchor read + pos 0 0 1)
    (he : cellMap read p = cellMap read q) : p = q := by
  by_cases pm : p = anchor read + pos (-1) 0 0
  · by_cases qm : q = anchor read + pos (-1) 0 0
    · exact pm.trans qm.symm
    · have h : anchor read + pos 0 0 1 = q := by
        simpa only [cellMap,if_pos pm,if_neg qm] using he
      exact (hq h.symm).elim
  · by_cases qm : q = anchor read + pos (-1) 0 0
    · have h : p = anchor read + pos 0 0 1 := by
        simpa only [cellMap,if_neg pm,if_pos qm] using he
      exact (hp h).elim
    · simpa only [cellMap,if_neg pm,if_neg qm] using he

/-- The three store positions are absent from the untouched source part. -/
theorem untouched_positions (side : Fin 4) (read write : Bool) (p : Position 3)
    (hp : p ∈ (((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11).map Prod.fst) :
    p ≠ anchor read ∧ p ≠ anchor read + pos (-1) 0 0 ∧
      p ≠ anchor read + pos (-1) 0 1 := by
  rw [List.map_append,List.mem_append] at hp
  rcases hp with hp | hp
  · rw [source_slots] at hp
    refine ⟨?_,?_,?_⟩
    all_goals intro h; subst p; cases read <;> cases write
    all_goals simp [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
      anchor,pos,funext_iff,Fin.forall_fin_succ] at hp
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have slab := tail_slab side read write x hx
    refine ⟨?_,?_,?_⟩
    all_goals intro h; rw [h] at slab; cases read
    all_goals norm_num [anchor,pos,Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at slab

/-- No original source tile occupies the replacement cell. -/
theorem replacement_absent (side : Fin 4) (read write : Bool) :
    anchor read + pos 0 0 1 ∉ ((Tile.Construction.Family.Select.oddData side).slots read write).map
        Prod.fst := by
  intro hp
  have hs := List.take_append_drop 11 ((Tile.Construction.Family.Select.oddData side).slots read
      write)
  rw [← hs,List.map_append,List.mem_append] at hp
  rcases hp with hp | hp
  · rw [source_slots] at hp
    cases read <;> cases write
    all_goals simp [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
      anchor,pos,funext_iff,Fin.forall_fin_succ] at hp
  · obtain ⟨x,hx,hp⟩ := List.mem_map.mp hp
    have slab := tail_slab side read write x hx
    rw [hp] at slab
    cases read <;> norm_num [anchor,pos] at slab

theorem replacement_absent_cut (read final : Bool) :
    anchor read + pos 0 0 1 ∉ (occList read final).toFinset := by
  cases read <;> cases final
  all_goals simp [occList,Data.readGuard,Data.exitGuard,anchor,pos,
    funext_iff,Fin.forall_fin_succ]

theorem untouched_neighbour (side : Fin 4) (read write : Bool)
    (r : Row) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11)
    (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).tile x.2.1 r e = some l) :
    cellMap read (nbr x.1 e) = nbr (cellMap read x.1) (faceFor l e) := by
  obtain ⟨⟨cls,selectors⟩,hface,hval⟩ := Option.map_eq_some_iff.mp hf
  have heq : cls = l.1 := congrArg Prod.fst hval
  have unmoved : ¬ movedClass l.1 := heq ▸
    untouched_no_moved side read write x hx e cls selectors hface
  have hp := untouched_positions side read write x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hxall : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  have hn : nbr x.1 e ≠ anchor read + pos (-1) 0 0 := by
    intro hit
    rcases removed_neighbours side read write x.1 e
        (List.mem_map.mpr ⟨x,hxall,rfl⟩) hit with ⟨ha,_⟩ | ⟨hc,_⟩
    · exact hp.1 ha
    · exact hp.2.2 hc
  simp only [cellMap,if_neg hn,if_neg hp.2.1,faceFor,if_neg unmoved]

theorem store_neighbour (side : Fin 4) (read write : Bool) (r : Row)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots read write).drop 8 = a :: b :: c ::
        rest)
    (x : Slot) (hx : x ∈ [a,b,c]) (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).tile x.2.1 r e = some l) :
    cellMap read (nbr x.1 e) = nbr (cellMap read x.1) (faceFor l e) := by
  rw [source_slots] at hd
  cases read <;> cases write
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals rcases hx with rfl | rfl | rfl
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [Data.tile,Kind.face,
    BF0o.k8,BF0o.k9,BF0o.k10,BF0o.k11,BF0o.k133,BF0o.k134,
    BF0o.k195,BF0o.k196,BF0o.k197,BF0o.k252,BF0o.k253,BF0o.k254,
    xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [cellMap,anchor,faceFor,movedClass,swapFace,nbr,Position.translate,
    Direction.step,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,AxisSign.coefficient,
    pos,funext_iff,Fin.forall_fin_succ,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

/-- Every original source face commutes with the spatial surgery and its
label-directed face motion. External targets are covered by this equality;
no global injectivity of the spatial map is assumed. -/
theorem neighbour_transport (side : Fin 4) (read write : Bool) (r : Row)
    (x : Slot) (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write)
    (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).tile x.2.1 r e = some l) :
    cellMap read (nbr x.1 e) = nbr (cellMap read x.1) (faceFor l e) := by
  obtain ⟨a,b,c,rest,hd,_,_⟩ := actual_slots side read write
  have ho : (Tile.Construction.Family.Select.oddData side).slots read write =
      ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++ a :: b :: c ::
          rest := by
    conv_lhs => rw [← List.take_append_drop 8 ((Tile.Construction.Family.Select.oddData side).slots
        read write)]
    rw [hd]
  have hr : ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  rw [ho,List.mem_append] at hx
  rcases hx with hx | hx
  · exact untouched_neighbour side read write r x (List.mem_append.mpr (Or.inl hx)) e l hf
  · simp only [List.mem_cons] at hx
    rcases hx with ha | hb | hc | ht
    · exact store_neighbour side read write r a b c rest hd x (by simp [ha]) e l hf
    · exact store_neighbour side read write r a b c rest hd x (by simp [hb]) e l hf
    · exact store_neighbour side read write r a b c rest hd x (by simp [hc]) e l hf
    · exact untouched_neighbour side read write r x
        (List.mem_append.mpr (Or.inr (hr.symm ▸ ht))) e l hf

theorem head_extra (side : Fin 4) (key : Nat) :
    (Tile.Construction.Family.Select.oddData side).head key ∈
        (Tile.Construction.Family.Select.oddData side).extras := by
  have hh : (Tile.Construction.Family.Select.oddData side).head key = BF0o.head key := by
    fin_cases side <;> rfl
  have he : (Tile.Construction.Family.Select.oddData side).extras = BF0o.extras := by
    fin_cases side <;> rfl
  rw [hh,he]
  unfold BF0o.head
  split_ifs <;> simp [BF0o.extras]

theorem exit_transport (side : Fin 4) (r : Row) (final : Bool) :
    TileTransport ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).2
      ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).2 := by
  cases final
  · exact lu_transport side r.t
  · exact extras_transport side _ (head_extra side _)

theorem route_stock (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (final : Bool)
    (m : PhysicalMove 3 Label)
    (hm : m ∈ Tile.Construction.Head.EvenCbpRegistration.route
        (Tile.Construction.Family.Select.oddData side) r final) :
    m.2 ∈ (Tile.Construction.Family.Select.oddData side).stock := by
  rw [Tile.Construction.Head.EvenCbpRegistration.route,List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact (Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr x hx
  · simp only [List.mem_singleton] at hm
    subst m
    cases final
    · obtain ⟨hs,ho⟩ := ((Tile.Construction.Family.Select.oddData side).mem_rows r).mp hr
      have ht := ((Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).opts_prop r.s hs r.b).2.2
          _ ho
      exact (Tile.Construction.Passes.Cbp.StationLinks.odd_wf side).luTile_mem r.t ht
    · exact ((Tile.Construction.Family.Select.oddData side).mem_stock _).mpr
        (Or.inr (head_extra side _))

theorem tileMap_spec (side : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) :
    tileMap side u ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock ∧
      TileTransport u (tileMap side u) := by
  simp only [tileMap,dif_pos hu]
  exact Classical.choose_spec (stock_image side u hu)

theorem tileMap_eq (side : Fin 4) (u v : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) (ht : TileTransport u v) :
    tileMap side u = v := (tileMap_spec side u hu).2.unique ht

theorem cut_image (read final : Bool) :
    Finset.image (cellMap read) (occList read final).toFinset = (occList read final).toFinset := by
  cases read <;> cases final
  all_goals simp [occList,Data.readGuard,Data.exitGuard,cellMap,anchor,pos,
    funext_iff,Fin.forall_fin_succ]

theorem exit_position (side : Fin 4) (r : Row) (read final : Bool) :
    cellMap read ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).1 =
      ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).1 := by
  cases read <;> cases final
  all_goals simp [Data.exitMove,cellMap,anchor,nbr,Position.translate,Direction.step,
    AxisSign.coefficient,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,pos,funext_iff,
    Fin.forall_fin_succ,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

theorem replacement_absent_route (side : Fin 4) (r : Row) (final : Bool)
    (m : PhysicalMove 3 Label)
    (hm : m ∈ Tile.Construction.Head.EvenCbpRegistration.route
        (Tile.Construction.Family.Select.oddData side) r final) :
    m.1 ≠ anchor r.b + pos 0 0 1 := by
  rw [Tile.Construction.Head.EvenCbpRegistration.route,List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    intro h
    apply replacement_absent side r.b r.bp
    exact List.mem_map.mpr ⟨x,hx,h⟩
  · simp only [List.mem_singleton] at hm
    subst m
    intro h
    have hh := congrArg (fun p : Position 3 => p 0) h
    cases final <;> cases hb : r.b
    all_goals norm_num [Data.exitMove,anchor,nbr,Position.translate,Direction.step,
      AxisSign.coefficient,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,pos,Fin.ext_iff,yp,zp,
          hb] at hh

theorem old_tileSet (side : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.srcSys (Tile.Construction.Align.Chain.oddTable
        side)).tileSet =
      (Tile.Construction.Family.Select.oddData side).stock := by
  rw [data_table]
  rfl

theorem incoming_filter (S : System 3 Label) (hS : S.glue = physics)
    (u : PTile) (e : Direction 3) (l : Label) (hf : u e = some l) :
    indexedIncoming S (selIndex S) u e = S.tileSet.filter (fun t => t e.opposite = some l) := by
  ext t
  rw [Tile.Construction.Select.Select.mem_indexedIncoming S hS u e l hf]
  simp only [Finset.mem_filter]

/-- A local route step transports with the exact image of its occupied
cut. Injectivity is used only for the actual next cell and cut carrier. -/
theorem step_transport (side : Fin 4) (read : Bool)
    (occ : Finset (Position 3)) (m next : PhysicalMove 3 Label) (out : Direction 3)
    (hm : m.2 ∈ (Tile.Construction.Family.Select.oddData side).stock)
    (hn : next.2 ∈ (Tile.Construction.Family.Select.oddData side).stock)
    (cutAbsent : ∀ p ∈ occ, p ≠ anchor read + pos 0 0 1)
    (nextAbsent : next.1 ≠ anchor read + pos 0 0 1)
    (natural : ∀ e l, m.2 e = some l →
      cellMap read (nbr m.1 e) = nbr (cellMap read m.1) (faceFor l e))
    (step : LocalStepC (Tile.Construction.Labels.SelExhaustion.srcSys
        (Tile.Construction.Align.Chain.oddTable side))
      (selIndex (Tile.Construction.Labels.SelExhaustion.srcSys
          (Tile.Construction.Align.Chain.oddTable side))) occ m out (next,none)) :
    ∃ newOut, LocalStepC (numeric_system side) (selIndex (numeric_system side))
      (Finset.image (cellMap read) occ) (mapMove side read m) newOut
          (mapMove side read next,none) := by
  let oldS := Tile.Construction.Labels.SelExhaustion.srcSys
      (Tile.Construction.Align.Chain.oddTable side)
  have hmem : next.2 ∈ indexedIncoming oldS (selIndex oldS) m.2 out := by
    rw [step.receivers,Entry.tiles]
    exact Finset.mem_singleton_self _
  cases hface : m.2 out with
  | none =>
      have empty : indexedIncoming oldS (selIndex oldS) m.2 out = ∅ := by
        simp [indexedIncoming,hface]
      rw [empty] at hmem
      exact (Finset.notMem_empty _ hmem).elim
  | some label =>
      have curr := (tileMap_spec side m.2 hm).2
      have nextSpec := tileMap_spec side next.2 hn
      have newFace : tileMap side m.2 (faceFor label out) = some label := by
        apply (curr (faceFor label out) label).mpr
        simpa only [faceFor_involutive] using hface
      have oldFibre : (Tile.Construction.Family.Select.oddData side).stock.filter
          (fun t => t out.opposite = some label) = {next.2} := by
        have hh := incoming_filter oldS rfl m.2 out label hface
        rw [old_tileSet] at hh
        exact hh.symm.trans (by simpa only [Entry.tiles] using step.receivers)
      have newFibre := singleton_fibre side next.2 (tileMap side next.2)
        nextSpec.1 nextSpec.2 out label oldFibre
      refine ⟨faceFor label out,?_,?_,?_,?_⟩
      · change nbr (cellMap read m.1) (faceFor label out) = cellMap read next.1
        rw [← natural out label hface,step.position]
      · change cellMap read next.1 ∉ Finset.image (cellMap read) occ
        intro hnew
        obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hnew
        have eq := cellMap_injective read p next.1 (cutAbsent p hp) nextAbsent he
        exact step.fresh (eq ▸ hp)
      · change indexedIncoming (numeric_system side) (selIndex (numeric_system side))
          (tileMap side m.2) (faceFor label out) = _
        rw [incoming_filter (numeric_system side) rfl _ _ label newFace]
        change (Tile.Construction.Family.Select.oddData side).elbow.stock.filter
          (fun t => t (faceFor label out).opposite = some label) = _
        simpa only [Entry.tiles,mapMove] using newFibre
      · intro e notOut
        cases he : tileMap side m.2 e with
        | none =>
            right
            simp only [mapMove,indexedIncoming,he]
        | some l =>
            have oldFace := (curr e l).mp he
            have oldNotOut : faceFor l e ≠ out := by
              intro eq
              have h := oldFace
              rw [eq,hface] at h
              have same : label = l := Option.some.inj h
              subst l
              apply notOut
              calc
                e = faceFor label (faceFor label e) := (faceFor_involutive label e).symm
                _ = faceFor label out := by rw [eq]
            rcases step.other (faceFor l e) oldNotOut with occupied | empty
            · left
              have natEq := natural (faceFor l e) l oldFace
              rw [faceFor_involutive] at natEq
              exact Finset.mem_image.mpr ⟨nbr m.1 (faceFor l e),occupied,natEq⟩
            · right
              have hh := incoming_filter oldS rfl m.2 (faceFor l e) l oldFace
              rw [old_tileSet] at hh
              have oldEmpty : (Tile.Construction.Family.Select.oddData side).stock.filter
                  (fun t => t (faceFor l e).opposite = some l) = ∅ := hh.symm.trans empty
              have newEmpty := empty_fibre side (faceFor l e) l oldEmpty
              rw [faceFor_involutive] at newEmpty
              change indexedIncoming (numeric_system side) (selIndex (numeric_system side))
                (tileMap side m.2) e = ∅
              rw [incoming_filter (numeric_system side) rfl _ _ l he]
              exact newEmpty

theorem route_transport (side : Fin 4) (read : Bool)
    (l : List (PhysicalMove 3 Label)) (occ : Finset (Position 3))
    (stock : ∀ m ∈ l, m.2 ∈ (Tile.Construction.Family.Select.oddData side).stock)
    (absent : ∀ m ∈ l, m.1 ≠ anchor read + pos 0 0 1)
    (cutAbsent : ∀ p ∈ occ, p ≠ anchor read + pos 0 0 1)
    (natural : ∀ m ∈ l, ∀ e label, m.2 e = some label →
      cellMap read (nbr m.1 e) = nbr (cellMap read m.1) (faceFor label e))
    (checked : RouteOKC (Tile.Construction.Labels.SelExhaustion.srcSys
        (Tile.Construction.Align.Chain.oddTable side))
      (selIndex (Tile.Construction.Labels.SelExhaustion.srcSys
          (Tile.Construction.Align.Chain.oddTable side))) occ
      (l.map fun m => (m,none))) :
    RouteOKC (numeric_system side) (selIndex (numeric_system side))
      (Finset.image (cellMap read) occ)
      ((l.map (mapMove side read)).map fun m => (m,none)) := by
  induction l generalizing occ with
  | nil => trivial
  | cons x xs ih =>
      cases xs with
      | nil => trivial
      | cons y ys =>
          obtain ⟨⟨out,step⟩,tail⟩ := checked
          obtain ⟨newOut,newStep⟩ := step_transport side read occ x y out
            (stock x (by simp)) (stock y (by simp)) cutAbsent (absent y (by simp))
            (natural x (by simp)) step
          refine ⟨⟨newOut,newStep⟩,?_⟩
          have hs : ∀ m ∈ y :: ys, m.2 ∈ (Tile.Construction.Family.Select.oddData side).stock := by
            intro m hm
            exact stock m (List.mem_cons_of_mem x hm)
          have ha : ∀ m ∈ y :: ys, m.1 ≠ anchor read + pos 0 0 1 := by
            intro m hm
            exact absent m (List.mem_cons_of_mem x hm)
          have hc : ∀ p ∈ insert x.1 occ, p ≠ anchor read + pos 0 0 1 := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp
            · exact absent x (by simp)
            · exact cutAbsent p hp
          have hn : ∀ m ∈ y :: ys, ∀ e label, m.2 e = some label →
              cellMap read (nbr m.1 e) = nbr (cellMap read m.1) (faceFor label e) := by
            intro m hm
            exact natural m (List.mem_cons_of_mem x hm)
          have hh := ih (insert x.1 occ) hs ha hc hn tail
          simpa only [Finset.image_insert,List.map_cons,mapMove] using hh

/-- Untouched source slots retain their complete positioned tile. -/
theorem map_untouched (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11) :
    mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
      (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
  have hp := untouched_positions side r.b r.bp x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hall : x ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  have ht : TileTransport ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    apply untouched_tile
    intro e cls selectors hf
    exact untouched_no_moved side r.b r.bp x hx e cls selectors hf
  have hm := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      x hall) ht
  simp only [mapMove,cellMap,if_neg hp.2.1,hm]

/-- The three moved slots use their original row and exact new positions. -/
theorem map_store (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 8 = a :: b :: c ::
        rest) :
    mapMove side r.b (a.1,(Tile.Construction.Family.Select.oddData side).tile a.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.saSlot a).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.saSlot a).2.1 r) ∧
    mapMove side r.b (b.1,(Tile.Construction.Family.Select.oddData side).tile b.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.elbowSlot a b).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.elbowSlot a b).2.1 r) ∧
    mapMove side r.b (c.1,(Tile.Construction.Family.Select.oddData side).tile c.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.sbSlot b c).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.sbSlot b c).2.1 r) := by
  have ha : a ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have hb : b ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have hc : c ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have ht := actual_store_transport side r.b r.bp r a b c rest hd
  have ta := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      a ha) ht.1
  have tb := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      b hb) ht.2.1
  have tc := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      c hc) ht.2.2
  simp only [mapMove,Tile.Construction.Select.OddElbowSource.saSlot,
      Tile.Construction.Select.OddElbowSource.elbowSlot,
    Tile.Construction.Select.OddElbowSource.sbSlot,ta,tb,tc,Prod.mk.injEq,and_true]
  rw [source_slots] at hd
  cases hread : r.b <;> cases hwrite : r.bp
  all_goals rw [hread,hwrite] at hd
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp [cellMap,anchor,hread,pos,funext_iff,Fin.forall_fin_succ]

/-- Spatial and full-tile transport gives exactly the installed elbowed
station, preserving its original ordering and arbitrary row states. -/
theorem map_station (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) :
    (Tile.Construction.Head.EvenCbpRegistration.station
        (Tile.Construction.Family.Select.oddData side) r).map (mapMove side r.b) =
      Tile.Construction.Head.EvenCbpRegistration.station
          (Tile.Construction.Family.Select.oddData side).elbow r := by
  obtain ⟨a,b,c,rest,hd,_,hn⟩ := actual_slots side r.b r.bp
  have ho : (Tile.Construction.Family.Select.oddData side).slots r.b r.bp =
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8 ++ a :: b :: c ::
          rest := by
    conv_lhs => rw [← List.take_append_drop 8 ((Tile.Construction.Family.Select.oddData side).slots
        r.b r.bp)]
    rw [hd]
  have hs : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  have hp : ∀ x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8,
      mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
        (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    intro x hx
    exact map_untouched side r hr x (List.mem_append.mpr (Or.inl hx))
  have htail : ∀ x ∈ rest,
      mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
        (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    intro x hx
    exact map_untouched side r hr x (List.mem_append.mpr (Or.inr (hs.symm ▸ hx)))
  have hstore := map_store side r hr a b c rest hd
  unfold Tile.Construction.Head.EvenCbpRegistration.station
  rw [hn]
  conv_lhs => rw [ho]
  simp only [List.map_append,List.map_cons,List.map_map,
      Tile.Construction.Passes.Cbp.Elbow.tile_elbow,
    Function.comp_def]
  rw [List.map_congr_left hp,List.map_congr_left htail,hstore.1,hstore.2.1,hstore.2.2]

theorem exit_unmoved (side : Fin 4) (r : Row) (final : Bool)
    (e : Direction 3) (l : Label)
    (hf : ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).2 e =
        some l) :
    ¬ movedClass l.1 := by
  cases final
  · change (Tile.Construction.Family.Select.oddData side).luTile r.t e = some l at hf
    have hk : (Tile.Construction.Family.Select.oddData side).luKind = BF0o.k0 := by
        fin_cases side <;> rfl
    unfold Data.luTile at hf
    obtain ⟨⟨cls,selectors⟩,hc,hl⟩ := Option.map_eq_some_iff.mp hf
    rw [hk] at hc
    obtain ⟨axis,sign⟩ := e
    fin_cases axis <;> cases sign
    all_goals simp [BF0o.k0,Kind.face,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hc
    all_goals obtain ⟨rfl,rfl⟩ := hc
    all_goals subst l
    all_goals simp [movedClass]
  · change (Tile.Construction.Family.Select.oddData side).head
      ((Tile.Construction.Family.Select.oddData side).keyOf r.t) e = some l at hf
    have hh : (Tile.Construction.Family.Select.oddData side).head = BF0o.head := by
        fin_cases side <;> rfl
    rw [hh] at hf
    unfold BF0o.head at hf
    split_ifs at hf
    all_goals obtain ⟨axis,sign⟩ := e
    all_goals fin_cases axis <;> cases sign
    all_goals simp [BF0o.guardTile,BF0o.headALIGN,BF0o.headPACE,BF0o.headFUP,BF0o.headbterm,
      mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
    all_goals subst l
    all_goals simp [movedClass]

/-- Terminal targets are external to the moved store cell, on every face.
This establishes the queried-neighbour case beyond the source-slot carrier. -/
theorem exit_neighbour (side : Fin 4) (r : Row) (final : Bool)
    (e : Direction 3) (l : Label)
    (hf : ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0) r).2 e =
        some l) :
    cellMap r.b (nbr ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0)
        r).1 e) =
      nbr (cellMap r.b ((Tile.Construction.Family.Select.oddData side).exitMove final (pos 31 1 0)
          r).1) (faceFor l e) := by
  have hu := exit_unmoved side r final e l hf
  rw [exit_position,faceFor,if_neg hu]
  apply if_neg
  intro h
  have hh := congrArg (fun p : Position 3 => p 0) h
  obtain ⟨axis,sign⟩ := e
  cases final <;> cases hb : r.b <;> fin_cases axis <;> cases sign
  all_goals norm_num [Data.exitMove,anchor,nbr,Position.translate,Direction.step,
    AxisSign.coefficient,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,pos,Fin.ext_iff,yp,zp,
        hb] at hh

theorem map_route (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (final : Bool) :
    (Tile.Construction.Head.EvenCbpRegistration.route (Tile.Construction.Family.Select.oddData side)
        r final).map (mapMove side r.b) =
      Tile.Construction.Head.EvenCbpRegistration.route (Tile.Construction.Family.Select.oddData
          side).elbow r final := by
  have ht := tileMap_eq side _ _
    (route_stock side r hr final _ (List.mem_append_right _ (List.mem_singleton_self _)))
    (exit_transport side r final)
  simp only [Tile.Construction.Head.EvenCbpRegistration.route,List.map_append,List.map_singleton,
      map_station side r hr]
  congr 1
  apply congrArg List.singleton
  apply Prod.ext
  · exact exit_position side r r.b final
  · exact ht

/-- The complete original odd route is valid after elbow surgery. All
certificate premises concern the actual original row and its original key;
no post-elbow route condition is carried as an assumption. -/
theorem numeric_route_proof (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows)
    (ho : (Tile.Construction.Family.Select.oddData side).opts r.s r.b = [(r.bp,r.t)])
    (final : Bool)
    (live : final = true → (Tile.Construction.Family.Select.oddData side).keyOf r.t ∈
      (Tile.Construction.Family.Select.oddData side).liveKeys) :
    RouteOKC (numeric_system side) (selIndex (numeric_system side))
      (occList r.b final).toFinset
      ((Tile.Construction.Head.EvenCbpRegistration.route
          (Tile.Construction.Family.Select.oddData side).elbow r final).map fun m => (m,none)) := by
  have old := old_numeric_route side r hr ho final live
  have mapped := route_transport side r.b
    (Tile.Construction.Head.EvenCbpRegistration.route (Tile.Construction.Family.Select.oddData side)
        r final)
    (occList r.b final).toFinset
    (route_stock side r hr final)
    (replacement_absent_route side r final)
    (fun p hp h => replacement_absent_cut r.b final (h ▸ hp))
    (by
      intro m hm e l hf
      rcases List.mem_append.mp hm with hs | he
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
        exact neighbour_transport side r.b r.bp r x hx e l hf
      · simp only [List.mem_singleton] at he
        subst m
        exact exit_neighbour side r final e l hf)
    old
  simpa only [cut_image,map_route side r hr final] using mapped

end Elbow

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

open Tile.Construction.Head.EvenCbpRegistration (station route)

end

end Tile.Construction.Odd.CbpRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Odd in
open Tile.Construction.Odd.CbpRegistration in
open Tile.Construction.Odd.CbpRegistration.Elbow in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts (Admitted) in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor) in
open Tile.Construction.Native.SelectClassifier (renderSelect) in
open Tile.Construction.Select.Select.Data (occList) in
theorem solution :
    ∀ (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows)
    (ho : (Tile.Construction.Family.Select.oddData side).opts r.s r.b = [(r.bp,r.t)])
    (final : Bool)
    (live : final = true → (Tile.Construction.Family.Select.oddData side).keyOf r.t ∈
      (Tile.Construction.Family.Select.oddData side).liveKeys),
    RouteOKC (numeric_system side) (selIndex (numeric_system side))
      (occList r.b final).toFinset
      ((Tile.Construction.Head.EvenCbpRegistration.route
          (Tile.Construction.Family.Select.oddData side).elbow r final).map fun m => (m,none)) :=
  @Tile.Construction.Odd.CbpRegistration.Elbow.numeric_route_proof
end
