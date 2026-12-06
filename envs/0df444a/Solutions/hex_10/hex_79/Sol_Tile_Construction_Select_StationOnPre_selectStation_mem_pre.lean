-- Prove2me | solution 1 for Tile.Construction.Select.StationOnPre.selectStation_mem_pre
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:18:39.417298+00:00
-- url     : https://prove2.me/submissions/e52138ed-9920-401f-9446-c4da694bae34

import Theorems.hex_14.hex_b4.Thm_Tile_Construction_Select_StationSite_station_chain_mem
import Definitions.hex_bd.hex_bf.Def_Tile_Construction_Passes_Out_LiftConsistent
import Theorems.hex_3c.hex_64.Thm_Tile_Construction_Passes_Fan_Level_fanLevel_ok
import Theorems.hex_f5.hex_64.Thm_Tile_Construction_Passes_Fan_Level_fup_fan_ok
import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
import Theorems.hex_50.hex_1b.Thm_Tile_Construction_Passes_Fup_Level_fup_fup_ok
import Theorems.hex_d2.hex_84.Thm_Tile_Construction_Passes_Cbp_Level_cbpLevel_ok
import Theorems.hex_45.hex_90.Thm_Tile_Construction_Passes_Fup_Level_cbp_fup_ok
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
import Theorems.hex_bb.hex_e1.Thm_Tile_Construction_Select_StationOnPre_arm_ne_station
import Mathlib.Tactic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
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
import Mathlib.Data.List.Basic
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
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Data.List.Chain
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Init.Classical
import Init.Control.Id
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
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
import Init.Ext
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
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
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
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.Tactic.IntervalCases
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.String.Lemmas.Splits
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Internal.Linear
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Util
import Init.WFExtrinsicFix
import Mathlib.Data.List.Monad
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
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
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Tactics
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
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
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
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
import Lean.Elab.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

/-- The polyline through `a, b, …`: `a`, the segment to `b`, then the polyline from `b` without
its first cell (the recursive form of the source geometries' `polyline`). -/
theorem polyline_cons_cons (a b : Pt) (rest : List Pt) :
    polyline (a :: b :: rest) = a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 := rfl

theorem Covers.append {L M : List Pt} {S T : List (Pt × Pt)} (hL : Covers L S)
    (hM : Covers M T) : Covers (L ++ M) (S ++ T) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨bx, hbx, h⟩ := hL q hq
    exact ⟨bx, List.mem_append_left _ hbx, h⟩
  · obtain ⟨bx, hbx, h⟩ := hM q hq
    exact ⟨bx, List.mem_append_right _ hbx, h⟩

theorem covers_single (e : Pt) : Covers [e] [(e, e)] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨(e, e), List.mem_singleton_self _, inBox_self e⟩

/-- **No shifted hit from covers.** -/
theorem apart_of_covers {A B : List Pt} {S T : List (Pt × Pt)} (hA : Covers A S)
    (hB : Covers B T) {vx vy vz : Int} (h : BoxesShiftApart S T vx vy vz) :
    ∀ c ∈ A, ∀ c' ∈ B,
      ¬(c.1 = c'.1 + vx ∧ c.2.1 = c'.2.1 + vy ∧ c.2.2 = c'.2.2 + vz) := by
  intro c hc c' hc' heq
  obtain ⟨s, hs, h1⟩ := hA c hc
  obtain ⟨t, ht, h2⟩ := hB c' hc'
  have h3 := h s hs t ht
  unfold InBox at h1 h2
  simp only [BoxesApart, shiftPt] at h3
  omega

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

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Passes.Cbp.GridNodup
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.GridNodup

theorem boxB_mem {A : List Pt} (h : boxB A = true) {p : Pt} (hp : p ∈ A) : InBox p := by
  have := List.all_eq_true.mp h p hp
  simpa using this

theorem disjB_sound {A B : List Pt} {v : Pt} (hA : boxB A = true) (hB : boxB B = true)
    (h : disjB A B v = true) {a b : Pt} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b + v := by
  intro hab
  have ha' : InBox (a - v) := by
    have e : a - v = b := by rw [hab]; exact add_sub_cancel_right b v
    rw [e]; exact boxB_mem hB hb
  have hb' : InBox (b + v) := by rw [← hab]; exact boxB_mem hA ha
  have h1 := List.all_eq_true.mp h a (List.mem_filter.mpr ⟨ha, by simpa using ha'⟩)
  have h2 := List.all_eq_true.mp h1 b (List.mem_filter.mpr ⟨hb, by simpa using hb'⟩)
  simp only [decide_eq_true_eq] at h2
  exact h2 hab

@[simp] theorem X_zero : X 0 = 0 := by simp [X]

theorem mem_fam {as : List ℕ} {C : ℕ → List Pt} {p : Pt} :
    p ∈ fam as C ↔ ∃ a ∈ as, ∃ q ∈ C a, p = q + X a := by
  simp only [fam, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨a, ha, q, hq, rfl⟩
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨a, ha, q, hq, rfl⟩

/-- Coordinates of an equation between two anchored points. -/
theorem coords {q q' w : Pt} {a b : ℕ} (e : q + X a = q' + X b + w) :
    q.1 + 32 * (a : ℤ) = q'.1 + 32 * (b : ℤ) + w.1 ∧ q.2.1 = q'.2.1 + w.2.1 ∧
      q.2.2 = q'.2.2 + w.2.2 := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  obtain ⟨u, t, r⟩ := w
  simp only [X, Prod.mk_add_mk, Prod.mk.injEq] at e
  simp only
  omega

/-- Two boxed points at anchors more than one column apart are apart (any shift `w` with no
`x` component). -/
theorem near {q q' w : Pt} {a b : ℕ} (hq : InBox q) (hq' : InBox q') (hw : w.1 = 0)
    (e : q + X a = q' + X b + w) : a = b ∨ a = b + 1 ∨ b = a + 1 := by
  obtain ⟨e1, -, -⟩ := coords e
  obtain ⟨h1, h2, -⟩ := hq
  obtain ⟨h1', h2', -⟩ := hq'
  omega

/-- A check closes an anchored equation: `a = b + δ` gives `q = q' + (32 (b - a), 0, 0) + w`. -/
theorem close {A B : List Pt} {v w q q' : Pt} {a b : ℕ} (hA : boxB A = true) (hB : boxB B = true)
    (h : disjB A B v = true) (hq : q ∈ A) (hq' : q' ∈ B)
    (hv : v = (32 * ((b : ℤ) - a) + w.1, w.2.1, w.2.2)) (e : q + X a = q' + X b + w) : False := by
  apply disjB_sound hA hB h hq hq'
  obtain ⟨e1, e2, e3⟩ := coords e
  subst hv
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  obtain ⟨u, t, r⟩ := w
  simp only at e1 e2 e3
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega

theorem LevelData.ok_sound {D : LevelData} (h : D.ok = true) : D.OK := by
  simp only [LevelData.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bL, bN⟩, bF⟩, nL⟩, nN⟩, nF⟩, LF⟩, NF⟩, NN1⟩, NL1⟩, FN1⟩, FL1⟩, hS⟩ := h
  exact ⟨bL, bN, bF, nL, nN, nF, LF, NF, NN1, NL1, FN1, FL1,
    fun d hd => (hS d hd).1.1.1.1.1.1.1.1.1, fun d hd => (hS d hd).1.1.1.1.1.1.1.1.2,
    fun d hd => (hS d hd).1.1.1.1.1.1.1.2, fun d hd => (hS d hd).1.1.1.1.1.1.2,
    fun d hd => (hS d hd).1.1.1.1.1.2, fun d hd => (hS d hd).1.1.1.1.2,
    fun d hd => (hS d hd).1.1.1.2, fun d hd => (hS d hd).1.1.2,
    fun d hd => (hS d hd).1.2, fun d hd => (hS d hd).2⟩

theorem LevelData.mem_cells {D : LevelData} {β : ℕ → Bits} {L : ℕ} {p : Pt} :
    p ∈ D.cells β L ↔ ∃ c a, c.Occ L a ∧ ∃ q ∈ D.part β c a, p = q + X a := by
  simp only [LevelData.cells, List.mem_append, mem_fam, List.mem_range, List.mem_reverse,
    List.mem_map]
  constructor
  · rintro (⟨a, ha, q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨a, ha, q, hq, rfl⟩ | hp)
    · exact ⟨.st, a, ha, q, hq, rfl⟩
    · exact ⟨.lst, L - 1, rfl, q, hq, rfl⟩
    · exact ⟨.nl, a, (by show a + 1 < L; omega), q, hq, rfl⟩
    · exact ⟨.fst, 0, rfl, p, hp, by rw [X_zero, add_zero]⟩
  · rintro ⟨c, a, hc, q, hq, rfl⟩
    cases c
    · exact Or.inl ⟨a, hc, q, hq, rfl⟩
    · exact Or.inr (Or.inl ⟨q, hq, by rw [show a = L - 1 from hc]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, (by have : a + 1 < L := hc; omega), q, hq, rfl⟩))
    · have ha : a = 0 := hc
      subst ha
      exact Or.inr (Or.inr (Or.inr (by rw [X_zero, add_zero]; exact hq)))

theorem LevelData.part_box {D : LevelData} (hD : D.OK) {β : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    (c : Part) (a : ℕ) : boxB (D.part β c a) = true := by
  cases c
  · exact hD.bS _ (hβ a)
  · exact hD.bL
  · exact hD.bN
  · exact hD.bF

/-- **Two parts of a level meet only as the same part at the same column.** -/
theorem close0 {A B : List Pt} {v q q' : Pt} {a b : ℕ} (hA : boxB A = true) (hB : boxB B = true)
    (h : disjB A B v = true) (hq : q ∈ A) (hq' : q' ∈ B)
    (hv : v = (32 * ((b : ℤ) - a), 0, 0)) (e : q + X a = q' + X b) : False := by
  apply disjB_sound hA hB h hq hq'
  subst hv
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  simp only [X, Prod.mk_add_mk, Prod.mk.injEq] at e ⊢
  omega

theorem LevelData.part_apart {D : LevelData} (hD : D.OK) {β : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    {L : ℕ} {c c' : Part} {a a' : ℕ} (hc : c.Occ L a) (hc' : c'.Occ L a') {q q' : Pt}
    (hq : q ∈ D.part β c a) (hq' : q' ∈ D.part β c' a') (e : q + X a = q' + X a') :
    c = c' ∧ a = a' := by
  have hb := D.part_box hD hβ
  have hn := near (w := 0) (boxB_mem (hb c a) hq) (boxB_mem (hb c' a') hq') rfl
    (by rw [add_zero]; exact e)
  have hbS := fun a => hD.bS _ (hβ a)
  have hSL := fun a => hD.SL _ (hβ a)
  have hSN := fun a => hD.SN _ (hβ a)
  have hSF := fun a => hD.SF _ (hβ a)
  have hSL1 := fun a => hD.SL1 _ (hβ a)
  have hSN1 := fun a => hD.SN1 _ (hβ a)
  have hNS1 := fun a => hD.NS1 _ (hβ a)
  have hFS1 := fun a => hD.FS1 _ (hβ a)
  have hSS1 := fun a b => hD.SS1 _ (hβ a) _ (hβ b)
  rcases hn with h | h | h
  · subst h
    have e' := e.symm
    have hv0 : (0 : Pt) = (32 * ((a : ℤ) - a), 0, 0) := by
      rw [sub_self, mul_zero]; rfl
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' hq hq' <;>
      first
      | exact ⟨rfl, rfl⟩
      | omega
      | (exfalso; first
          | exact close0 (hbS _) hD.bL (hSL _) hq hq' hv0 e
          | exact close0 (hbS _) hD.bN (hSN _) hq hq' hv0 e
          | exact close0 (hbS _) hD.bF (hSF _) hq hq' hv0 e
          | exact close0 hD.bL hD.bF hD.LF hq hq' hv0 e
          | exact close0 hD.bN hD.bF hD.NF hq hq' hv0 e
          | exact close0 (hbS _) hD.bL (hSL _) hq' hq hv0 e'
          | exact close0 (hbS _) hD.bN (hSN _) hq' hq hv0 e'
          | exact close0 (hbS _) hD.bF (hSF _) hq' hq hv0 e'
          | exact close0 hD.bL hD.bF hD.LF hq' hq hv0 e'
          | exact close0 hD.bN hD.bF hD.NF hq' hq hv0 e')
  · -- `a = a' + 1`: the primed part is the left one
    subst h
    have e' := e.symm
    have hv : X1 = (32 * (((a' + 1 : ℕ) : ℤ) - (a' : ℤ)), 0, 0) := by
      refine Prod.ext ?_ rfl
      show (32 : ℤ) = 32 * (((a' + 1 : ℕ) : ℤ) - (a' : ℤ))
      omega
    exfalso
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' hq hq' <;>
      first
      | omega
      | exact close0 (hbS _) (hbS _) (hSS1 _ _) hq' hq hv e'
      | exact close0 (hbS _) hD.bL (hSL1 _) hq' hq hv e'
      | exact close0 (hbS _) hD.bN (hSN1 _) hq' hq hv e'
      | exact close0 hD.bN (hbS _) (hNS1 _) hq' hq hv e'
      | exact close0 hD.bF (hbS _) (hFS1 _) hq' hq hv e'
      | exact close0 hD.bN hD.bN hD.NN1 hq' hq hv e'
      | exact close0 hD.bN hD.bL hD.NL1 hq' hq hv e'
      | exact close0 hD.bF hD.bN hD.FN1 hq' hq hv e'
      | exact close0 hD.bF hD.bL hD.FL1 hq' hq hv e'
  · -- `a' = a + 1`
    subst h
    have hv : X1 = (32 * (((a + 1 : ℕ) : ℤ) - (a : ℤ)), 0, 0) := by
      refine Prod.ext ?_ rfl
      show (32 : ℤ) = 32 * (((a + 1 : ℕ) : ℤ) - (a : ℤ))
      omega
    exfalso
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' hq hq' <;>
      first
      | omega
      | exact close0 (hbS _) (hbS _) (hSS1 _ _) hq hq' hv e
      | exact close0 (hbS _) hD.bL (hSL1 _) hq hq' hv e
      | exact close0 (hbS _) hD.bN (hSN1 _) hq hq' hv e
      | exact close0 hD.bN (hbS _) (hNS1 _) hq hq' hv e
      | exact close0 hD.bF (hbS _) (hFS1 _) hq hq' hv e
      | exact close0 hD.bN hD.bN hD.NN1 hq hq' hv e
      | exact close0 hD.bN hD.bL hD.NL1 hq hq' hv e
      | exact close0 hD.bF hD.bN hD.FN1 hq hq' hv e
      | exact close0 hD.bF hD.bL hD.FL1 hq hq' hv e

theorem fam_nodup {as : List ℕ} {C : ℕ → List Pt} (has : as.Nodup) (hC : ∀ a ∈ as, (C a).Nodup)
    (hdis : ∀ a ∈ as, ∀ b ∈ as, ∀ q ∈ C a, ∀ q' ∈ C b, q + X a = q' + X b → a = b) :
    (fam as C).Nodup := by
  unfold fam
  rw [List.nodup_flatMap]
  refine ⟨fun a ha => (hC a ha).map (add_left_injective _), ?_⟩
  refine has.pairwise_of_forall_ne fun a ha b hb hab => ?_
  intro p hpa hpb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpa
  obtain ⟨q', hq', e⟩ := List.mem_map.mp hpb
  exact hab (hdis a ha b hb q hq q' hq' e.symm)

/-- **The cells of one level are pairwise distinct.** -/
theorem LevelData.cells_nodup {D : LevelData} (hD : D.OK) {β : ℕ → Bits}
    (hβ : ∀ a, β a ∈ D.dom) (L : ℕ) : (D.cells β L).Nodup := by
  have ap := fun {c c' : Part} {a a' : ℕ} (hc : c.Occ L a) (hc' : c'.Occ L a') {q q' : Pt}
    (hq : q ∈ D.part β c a) (hq' : q' ∈ D.part β c' a') (e : q + X a = q' + X a') =>
    D.part_apart hD hβ hc hc' hq hq' e
  unfold LevelData.cells
  have hSt : (fam (List.range L) fun a => D.S (β a)).Nodup :=
    fam_nodup (List.nodup_range ..) (fun a _ => hD.nS _ (hβ a))
      (fun a ha b hb q hq q' hq' e =>
        (ap (c := .st) (c' := .st) (List.mem_range.mp ha) (List.mem_range.mp hb) hq hq' e).2)
  have hNL : (fam (List.range (L - 1)).reverse fun _ => D.NL).Nodup :=
    fam_nodup (List.nodup_reverse.mpr (List.nodup_range ..)) (fun _ _ => hD.nN)
      (fun a ha b hb q hq q' hq' e =>
        (ap (c := .nl) (c' := .nl) (a := a) (a' := b)
          (by have := List.mem_range.mp (List.mem_reverse.mp ha); show a + 1 < L; omega)
          (by have := List.mem_range.mp (List.mem_reverse.mp hb); show b + 1 < L; omega)
          hq hq' e).2)
  have hLst : (D.Lst.map (· + X (L - 1))).Nodup := hD.nL.map (add_left_injective _)
  -- membership in the four blocks as parts
  have mSt : ∀ p ∈ fam (List.range L) (fun a => D.S (β a)),
      ∃ a, Part.Occ L .st a ∧ ∃ q ∈ D.part β .st a, p = q + X a := by
    intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_fam.mp hp
    exact ⟨a, List.mem_range.mp ha, q, hq, rfl⟩
  have mL : ∀ p ∈ D.Lst.map (· + X (L - 1)),
      ∃ a, Part.Occ L .lst a ∧ ∃ q ∈ D.part β .lst a, p = q + X a := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨L - 1, rfl, q, hq, rfl⟩
  have mN : ∀ p ∈ fam (List.range (L - 1)).reverse (fun _ => D.NL),
      ∃ a, Part.Occ L .nl a ∧ ∃ q ∈ D.part β .nl a, p = q + X a := by
    intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_fam.mp hp
    exact ⟨a, (by have := List.mem_range.mp (List.mem_reverse.mp ha); show a + 1 < L; omega),
      q, hq, rfl⟩
  have mF : ∀ p ∈ D.Fst, ∃ a, Part.Occ L .fst a ∧ ∃ q ∈ D.part β .fst a, p = q + X a :=
    fun p hp => ⟨0, rfl, p, hp, by rw [X_zero, add_zero]⟩
  have dis : ∀ {c c' : Part}, c ≠ c' → ∀ {A B : List Pt},
      (∀ p ∈ A, ∃ a, Part.Occ L c a ∧ ∃ q ∈ D.part β c a, p = q + X a) →
      (∀ p ∈ B, ∃ a, Part.Occ L c' a ∧ ∃ q ∈ D.part β c' a, p = q + X a) → List.Disjoint A B := by
    intro c c' hcc A B hA hB p hpA hpB
    obtain ⟨a, ha, q, hq, rfl⟩ := hA p hpA
    obtain ⟨a', ha', q', hq', e⟩ := hB _ hpB
    exact hcc (ap ha ha' hq hq' e).1
  refine List.Nodup.append hSt (List.Nodup.append hLst (List.Nodup.append hNL hD.nF ?_) ?_) ?_
  · exact dis (c := .nl) (c' := .fst) (by decide) mN mF
  · intro p hp hp'
    rcases List.mem_append.mp hp' with h | h
    · exact dis (c := .lst) (c' := .nl) (by decide) mL mN hp h
    · exact dis (c := .lst) (c' := .fst) (by decide) mL mF hp h
  · intro p hp hp'
    rcases List.mem_append.mp hp' with h | h
    · exact dis (c := .st) (c' := .lst) (by decide) mSt mL hp h
    rcases List.mem_append.mp h with h | h
    · exact dis (c := .st) (c' := .nl) (by decide) mSt mN hp h
    · exact dis (c := .st) (c' := .fst) (by decide) mSt mF hp h

/-- Every cell of a level is a boxed point at a column `a < L` (for `1 ≤ L`). -/
theorem LevelData.cells_box {D : LevelData} (hD : D.OK) {β : ℕ → Bits}
    (hβ : ∀ a, β a ∈ D.dom) {L : ℕ} (hL : 1 ≤ L) {p : Pt} (hp : p ∈ D.cells β L) :
    ∃ a < L, ∃ q, InBox q ∧ p = q + X a := by
  obtain ⟨c, a, hc, q, hq, rfl⟩ := LevelData.mem_cells.mp hp
  refine ⟨a, ?_, q, boxB_mem (D.part_box hD hβ c a) hq, rfl⟩
  cases c <;> simp only [Part.Occ] at hc <;> omega

theorem pairOK_part {D D' : LevelData} {dz : ℤ} {couple : Bits → Bits → Bool}
    (h : pairOK D D' dz couple = true) {β β' : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    (hβ' : ∀ a, β' a ∈ D'.dom) {L : ℕ} {c c' : Part} {a a' : ℕ} (hc : c.Occ L a)
    (hc' : c'.Occ L a') (hd : a' = a ∨ a' = a + 1 ∨ a = a' + 1) :
    PairPart D D' dz couple β β' c c' a a' ((a' : ℤ) - a) := by
  intro hcpl
  simp only [pairOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩ := h
  have g2 := fun a => h2 _ (hβ a)
  have g3 := fun a => h3 _ (hβ' a)
  have g12 := fun a => h12 _ (hβ a)
  have g13 := fun a => h13 _ (hβ' a)
  have g19 := fun a => h19 _ (hβ a)
  have g20 := fun a => h20 _ (hβ' a)
  rcases hd with rfl | rfl | rfl
  · rw [sub_self]
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' ⊢ <;>
      first
      | omega
      | exact (g2 _).1.1 | exact (g2 _).1.2 | exact (g2 _).2
      | exact (g3 _).1.1 | exact (g3 _).1.2 | exact (g3 _).2
      | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
      | (rcases h1 _ (hβ _) _ (hβ' _) with h | h
         · rw [hcpl rfl rfl (sub_self _)] at h; exact absurd h (by decide)
         · exact h)
  · have e : (((a + 1 : ℕ) : ℤ) - a) = 1 := by omega
    rw [e]
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' ⊢ <;>
      first
      | omega
      | exact h11 _ (hβ _) _ (hβ' _)
      | exact (g12 _).1 | exact (g12 _).2 | exact (g13 _).1 | exact (g13 _).2
      | exact h14 | exact h15 | exact h16 | exact h17
  · have e : ((a' : ℤ) - ((a' + 1 : ℕ) : ℤ)) = -1 := by omega
    rw [e]
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' ⊢ <;>
      first
      | omega
      | exact h18 _ (hβ _) _ (hβ' _)
      | exact (g19 _).1 | exact (g19 _).2 | exact (g20 _).1 | exact (g20 _).2
      | exact h21 | exact h22 | exact h23 | exact h24

/-- **Consecutive levels are disjoint**, given the bit coupling of every shared column. -/
theorem pair_disjoint {D D' : LevelData} {dz : ℤ} {couple : Bits → Bits → Bool}
    (h : pairOK D D' dz couple = true) (hD : D.OK) (hD' : D'.OK) {β β' : ℕ → Bits}
    (hβ : ∀ a, β a ∈ D.dom) (hβ' : ∀ a, β' a ∈ D'.dom)
    (hc : ∀ a, couple (β a) (β' a) = true) (L : ℕ) :
    List.Disjoint (D.cells β L) ((D'.cells β' L).map (· + up dz)) := by
  intro p hp hp'
  obtain ⟨c, a, hca, q, hq, rfl⟩ := LevelData.mem_cells.mp hp
  obtain ⟨r, hr, e⟩ := List.mem_map.mp hp'
  obtain ⟨c', a', hca', q', hq', rfl⟩ := LevelData.mem_cells.mp hr
  have e' : q + X a = q' + X a' + up dz := e.symm
  have hb := boxB_mem (D.part_box hD hβ c a) hq
  have hb' := boxB_mem (D'.part_box hD' hβ' c' a') hq'
  have hd : a = a' ∨ a = a' + 1 ∨ a' = a + 1 := near hb hb' rfl e'
  have hd' : a' = a ∨ a' = a + 1 ∨ a = a' + 1 := by omega
  have hpp := pairOK_part h hβ hβ' hca hca' hd'
  refine close (D.part_box hD hβ c a) (D'.part_box hD' hβ' c' a') (hpp ?_) hq hq'
    (by simp [V, up]) e'
  intro h1 h2 h3
  have : a = a' := by omega
  subst this
  exact hc a

/-- **A chain of levels at consecutive heights is pairwise distinct**: each level is
pairwise distinct and in its height range, and consecutive levels are disjoint. -/
theorem nodup_levels : ∀ (ls : List (ℕ × List Pt)),
    (∀ x ∈ ls, x.2.Nodup ∧ ∀ p ∈ x.2, InLevel x.1 p) →
    List.IsChain (fun x y => y.1 = x.1 + 1 ∧ List.Disjoint x.2 y.2) ls →
    (ls.flatMap (·.2)).Nodup ∧
      ∀ x ∈ ls.head?, ∀ p ∈ ls.flatMap (·.2), 17 * (x.1 : ℤ) - 1 ≤ p.2.1
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | [x], h, _ => by
    refine ⟨by simpa using (h x (by simp)).1, ?_⟩
    intro y hy p hp
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
    exact ((h _ (by simp)).2 p hp).1
  | x :: y :: rest, h, hc => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨hxy, hdis⟩, hc'⟩ := hc
    obtain ⟨ih, ihb⟩ := nodup_levels (y :: rest) (fun z hz => h z (List.mem_cons_of_mem _ hz)) hc'
    have hx := h x (by simp)
    refine ⟨?_, ?_⟩
    · rw [List.flatMap_cons]
      refine List.Nodup.append hx.1 ih ?_
      intro p hpx hpr
      have hlow := ihb y (by simp) p hpr
      rcases List.mem_flatMap.mp hpr with ⟨z, hz, hpz⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hdis hpx hpz
      · -- a later level: at height at least `y.1 + 1`
        have hxp := (hx.2 p hpx).2
        have hz' : ∀ z ∈ rest, y.1 + 1 ≤ z.1 := by
          have key : ∀ (l : List (ℕ × List Pt)) (y : ℕ × List Pt),
              List.IsChain (fun x y => y.1 = x.1 + 1 ∧ List.Disjoint x.2 y.2) (y :: l) →
              ∀ z ∈ l, y.1 + 1 ≤ z.1 := by
            intro l
            induction l with
            | nil => intro y _ z hz; simp at hz
            | cons w l ihl =>
              intro y hcw z hz
              rw [List.isChain_cons_cons] at hcw
              rcases List.mem_cons.mp hz with rfl | hz
              · omega
              · have := ihl w hcw.2 z hz
                omega
          exact key rest y hc'
        have hzl := ((h z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2 p hpz).1
        have := hz' z hz
        have hzz : (17 : ℤ) * (z.1 : ℤ) ≥ 17 * ((x.1 : ℤ) + 2) := by
          have : (x.1 : ℤ) + 2 ≤ z.1 := by omega
          omega
        omega
    · intro z hz p hp
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hz
      rw [List.flatMap_cons] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact (hx.2 p hp).1
      · have := ihb y (by simp) p hp
        omega

theorem pairOK_of_parts {D D' : LevelData} {dz : ℤ} {couple : Bits → Bits → Bool}
    (hS : ∀ d ∈ D.dom, pairSameAt D D' dz couple d = true) (hT : pairSameRest D D' dz = true)
    (hR : pairRight D D' dz = true) (hL : pairLeft D D' dz = true) :
    pairOK D D' dz couple = true := by
  simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hS hT hR hL
  simp only [pairOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  obtain ⟨⟨⟨⟨⟨⟨⟨t3, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, t10⟩ := hT
  obtain ⟨⟨⟨⟨⟨⟨r11, r12⟩, r13⟩, r14⟩, r15⟩, r16⟩, r17⟩ := hR
  obtain ⟨⟨⟨⟨⟨⟨l18, l19⟩, l20⟩, l21⟩, l22⟩, l23⟩, l24⟩ := hL
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun d hd => (hS d hd).1, fun d hd => (hS d hd).2⟩, t3⟩, t4⟩,
    t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, t10⟩, r11⟩, r12⟩, r13⟩, r14⟩, r15⟩, r16⟩, r17⟩, l18⟩, l19⟩, l20⟩,
    l21⟩, l22⟩, l23⟩, l24⟩

end Tile.Construction.Passes.Cbp.GridNodup



end

-- source: Tile.Geometry.SegmentBoxes
section

set_option autoImplicit false

namespace Tile.Checker.SegmentBoxes

/-- `inBoxB` as six inequalities (proved on variables; callers state the components of a
concrete box or cell by `show`, so no tuple projection is left to `simp`). -/
theorem inBoxB_iff (b : Box) (c : Pt3) :
    inBoxB b c = true ↔
      ((((b.1.1 ≤ c.1 ∧ c.1 ≤ b.2.1) ∧ b.1.2.1 ≤ c.2.1) ∧ c.2.1 ≤ b.2.2.1) ∧
        b.1.2.2 ≤ c.2.2) ∧ c.2.2 ≤ b.2.2.2 := by
  simp only [inBoxB, Bool.and_eq_true, decide_eq_true_eq, iff_self]

theorem boxApartB_sound {s t : Box} {v : Pt3} (h : boxApartB s t v = true) {a b : Pt3}
    (ha : inBoxB s a = true) (hb : inBoxB t b = true) : a ≠ shift b v := by
  intro hab
  have ha' := (inBoxB_iff s a).1 ha
  have hb' := (inBoxB_iff t b).1 hb
  have e1 : a.1 = b.1 + v.1 := by
    have h' := congrArg (fun x : Pt3 => x.1) hab
    exact h'
  have e2 : a.2.1 = b.2.1 + v.2.1 := by
    have h' := congrArg (fun x : Pt3 => x.2.1) hab
    exact h'
  have e3 : a.2.2 = b.2.2 + v.2.2 := by
    have h' := congrArg (fun x : Pt3 => x.2.2) hab
    exact h'
  simp only [boxApartB, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- **No cell of `A` is a cell of `B` shifted by `v`**, from covers and apart boxes. -/
theorem ne_shift_of_covers {A B : List Pt3} {S T : List Box} {v : Pt3} (hA : Cover A S)
    (hB : Cover B T) (h : apartAllB S T v = true) {a b : Pt3} (ha : a ∈ A) (hb : b ∈ B) :
    a ≠ shift b v := by
  obtain ⟨s, hs, has⟩ := hA a ha
  obtain ⟨t, ht, hbt⟩ := hB b hb
  exact boxApartB_sound (List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht) has hbt

export Tile.Geometry.Segments (axisSegment polyline)

theorem inBoxB_segBox {a b c : Pt3}
    (hx : (a.1 ≤ c.1 ∧ c.1 ≤ b.1) ∨ (b.1 ≤ c.1 ∧ c.1 ≤ a.1))
    (hy : (a.2.1 ≤ c.2.1 ∧ c.2.1 ≤ b.2.1) ∨ (b.2.1 ≤ c.2.1 ∧ c.2.1 ≤ a.2.1))
    (hz : (a.2.2 ≤ c.2.2 ∧ c.2.2 ≤ b.2.2) ∨ (b.2.2 ≤ c.2.2 ∧ c.2.2 ≤ a.2.2)) :
    inBoxB (segBox a b) c = true := by
  have h1 := Int.min_le_left a.1 b.1
  have h2 := Int.min_le_right a.1 b.1
  have h3 := Int.le_max_left a.1 b.1
  have h4 := Int.le_max_right a.1 b.1
  have h5 := Int.min_le_left a.2.1 b.2.1
  have h6 := Int.min_le_right a.2.1 b.2.1
  have h7 := Int.le_max_left a.2.1 b.2.1
  have h8 := Int.le_max_right a.2.1 b.2.1
  have h9 := Int.min_le_left a.2.2 b.2.2
  have h10 := Int.min_le_right a.2.2 b.2.2
  have h11 := Int.le_max_left a.2.2 b.2.2
  have h12 := Int.le_max_right a.2.2 b.2.2
  refine (inBoxB_iff _ _).2 ?_
  show ((((min a.1 b.1 ≤ c.1 ∧ c.1 ≤ max a.1 b.1) ∧ min a.2.1 b.2.1 ≤ c.2.1) ∧
      c.2.1 ≤ max a.2.1 b.2.1) ∧ min a.2.2 b.2.2 ≤ c.2.2) ∧ c.2.2 ≤ max a.2.2 b.2.2
  omega

/-- An end coordinate lies between the ends. -/
theorem between_left (u v : Int) : (u ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ u) := by omega

theorem segBox_left (a b : Pt3) : inBoxB (segBox a b) a = true :=
  inBoxB_segBox (between_left _ _) (between_left _ _) (between_left _ _)

/-- A unit step `i + 1 ≤ |b - a|` from `a` towards `b` stays between `a` and `b`. -/
theorem step_between (a b : Int) (i : Nat) (hi : i < (b - a).natAbs) :
    (a ≤ a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ∧
        a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ≤ b) ∨
      (b ≤ a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ∧
        a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ≤ a) := by
  have hi' : (i : Int) < ((b - a).natAbs : Int) := by omega
  by_cases hp : 0 < b - a
  · rw [if_pos hp]
    have hn : (((b - a).natAbs : Nat) : Int) = b - a := Int.natAbs_of_nonneg (Int.le_of_lt hp)
    omega
  · rw [if_neg hp]
    have hn : (((b - a).natAbs : Nat) : Int) = a - b := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      omega
    omega

/-- **An axis segment lies in the box of its ends.** -/
theorem axisSegment_inBox {a b q : Pt3} (hq : q ∈ axisSegment a b) :
    inBoxB (segBox a b) q = true := by
  simp only [axisSegment] at hq
  split at hq
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact inBoxB_segBox (step_between _ _ i (List.mem_range.mp hi)) (between_left _ _)
      (between_left _ _)
  · split at hq
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact inBoxB_segBox (between_left _ _) (step_between _ _ i (List.mem_range.mp hi))
        (between_left _ _)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact inBoxB_segBox (between_left _ _) (between_left _ _)
        (step_between _ _ i (List.mem_range.mp hi))

/-- **A polyline lies in the boxes of its corner segments.** -/
theorem cover_polyline : ∀ xs : List Pt3, Cover (polyline xs) (cornerBoxes xs)
  | [] => fun c hc => by simp [polyline] at hc
  | [a] => fun c hc => by
    simp only [Tile.Geometry.Segments.polyline, Tile.Geometry.Segments.polyFrom,
      List.mem_singleton] at hc
    refine ⟨segBox a a, by simp [cornerBoxes], ?_⟩
    rw [hc]
    exact segBox_left a a
  | a :: b :: rest => fun c hc => by
    -- `a :: axisSegment a b ++ L` is `(a :: axisSegment a b) ++ L`
    rw [Tile.Geometry.Segments.polyline_cons_cons] at hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · refine ⟨segBox a b, by simp [cornerBoxes], ?_⟩
      rw [hc]
      exact segBox_left a b
    · exact ⟨segBox a b, by simp [cornerBoxes], axisSegment_inBox hc⟩
    · obtain ⟨s, hs, hcs⟩ := cover_polyline (b :: rest) c (List.mem_of_mem_drop hc)
      exact ⟨s, by simp only [cornerBoxes, List.mem_cons]; exact Or.inr hs, hcs⟩

end Tile.Checker.SegmentBoxes



end

-- source: Tile.Geometry.Shear
section

set_option autoImplicit false

namespace Tile.Geometry.Shear

open Tile.Geometry.Segments

theorem mem_shearBoxes {S : List (Pt × Pt)} {bx b : Pt × Pt} (hbx : bx ∈ S)
    (hb : b ∈ lowB bx ++ upB bx ++ brB bx) : b ∈ shearBoxes S :=
  List.mem_flatMap.mpr ⟨bx, hbx, hb⟩

/-- A shifted cell of a box lies in its lower or upper part. -/
theorem shP_mem {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    ∃ b ∈ lowB bx ++ upB bx ++ brB bx, InBox b.1 b.2 (shP q) := by
  unfold InBox at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  by_cases hy : 13 ≤ q.2.1
  · have hc : 13 ≤ max bx.1.2.1 bx.2.2.1 := by omega
    refine ⟨((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 13, min bx.1.2.2 bx.2.2.2 + 7),
      (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1, max bx.1.2.2 bx.2.2.2 + 7)), ?_, ?_⟩
    · simp [upB, hc]
    · simp only [InBox, shP, if_pos hy]
      omega
  · have hc : min bx.1.2.1 bx.2.2.1 ≤ 12 := by omega
    refine ⟨((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1, min bx.1.2.2 bx.2.2.2),
      (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 12, max bx.1.2.2 bx.2.2.2)), ?_, ?_⟩
    · simp [lowB, hc]
    · simp only [InBox, shP, if_neg hy]
      omega

/-- A bridge cell at the cell `q` of a box (`q` on row `12` or `13`, `z` within `7` above `q`)
lies in the bridge region of the box. -/
theorem bridge_mem {bx : Pt × Pt} {q c : Pt} (h : InBox bx.1 bx.2 q)
    (hy : q.2.1 = 12 ∨ q.2.1 = 13) (hx : c.1 = q.1) (hcy : c.2.1 = q.2.1)
    (hz : q.2.2 ≤ c.2.2 ∧ c.2.2 ≤ q.2.2 + 7) :
    ∃ b ∈ lowB bx ++ upB bx ++ brB bx, InBox b.1 b.2 c := by
  unfold InBox at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc : min bx.1.2.1 bx.2.2.1 ≤ 13 ∧ 12 ≤ max bx.1.2.1 bx.2.2.1 := by omega
  refine ⟨((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 12, min bx.1.2.2 bx.2.2.2),
    (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 13, max bx.1.2.2 bx.2.2.2 + 7)), ?_, ?_⟩
  · simp [brB, hc]
  · simp only [InBox]
    omega

/-- The bridge cells of an upward crossing at `cur` (from `prev`, `prev.z = cur.z`). -/
theorem bridge_up_cells {prev cur c : Pt} (hp : prev.2.1 < 13) (hz : prev.2.2 = cur.2.2)
    (hc : c ∈ bridge (shP prev) (shP cur) true) :
    c.1 = cur.1 ∧ c.2.1 = cur.2.1 ∧ cur.2.2 ≤ c.2.2 ∧ c.2.2 ≤ cur.2.2 + 7 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have hk := k.isLt
  have hp' : ¬ 13 ≤ prev.2.1 := by omega
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [shP, hp'] <;> omega

/-- The bridge cells of a downward crossing at `cur` (from `prev`, `prev.z = cur.z`). -/
theorem bridge_down_cells {prev cur c : Pt} (hp : 13 ≤ prev.2.1) (hz : prev.2.2 = cur.2.2)
    (hc : c ∈ bridge (shP prev) (shP cur) false) :
    c.1 = cur.1 ∧ c.2.1 = cur.2.1 ∧ cur.2.2 ≤ c.2.2 ∧ c.2.2 ≤ cur.2.2 + 7 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have hk := k.isLt
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [shP, hp] <;> omega

/-- The shear after a covered cell `prev`, along a path whose crossings are unit `y`-steps. -/
theorem covers_shearGo (S : List (Pt × Pt)) :
    ∀ (rest : List Pt) (prev : Pt), List.IsChain Step (prev :: rest) →
      (∀ q ∈ prev :: rest, ∃ bx ∈ S, InBox bx.1 bx.2 q) →
      Covers (shearGo prev (shP prev) rest) (shearBoxes S)
  | [], prev, _, hS => by
    intro c hc
    simp only [shearGo, List.mem_singleton] at hc
    subst hc
    obtain ⟨bx, hbx, hin⟩ := hS prev (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨b, hb, hb'⟩ := shP_mem hin
    exact ⟨b, mem_shearBoxes hbx hb, hb'⟩
  | cur :: rest, prev, hch, hS => by
    obtain ⟨hstep, hrest⟩ := List.isChain_cons_cons.mp hch
    have ih := covers_shearGo S rest cur hrest
      (fun q hq => hS q (List.mem_cons.mpr (Or.inr hq)))
    have hprev : ∃ b ∈ shearBoxes S, InBox b.1 b.2 (shP prev) := by
      obtain ⟨bx, hbx, hin⟩ := hS prev (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨b, hb, hb'⟩ := shP_mem hin
      exact ⟨b, mem_shearBoxes hbx hb, hb'⟩
    obtain ⟨bc, hbc, hinc⟩ :=
      hS cur (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
    intro c hc
    unfold shearGo at hc
    by_cases hu : crossUp prev cur = true
    · rw [if_pos hu, List.mem_append, List.mem_cons] at hc
      obtain ⟨-, hz, hy⟩ := hstep.1 hu
      rcases hc with (hc | hc) | hc
      · subst hc; exact hprev
      · have hp : prev.2.1 < 13 := by
          simp only [crossUp, decide_eq_true_eq] at hu
          exact hu.1
        obtain ⟨e1, e2, e3, e4⟩ := bridge_up_cells hp hz hc
        obtain ⟨b, hb, hb'⟩ := bridge_mem hinc (Or.inr hy) e1 e2 ⟨e3, e4⟩
        exact ⟨b, mem_shearBoxes hbc hb, hb'⟩
      · exact ih c hc
    · rw [if_neg hu] at hc
      by_cases hd : crossDown prev cur = true
      · rw [if_pos hd, List.mem_append, List.mem_cons] at hc
        obtain ⟨-, hz, hy⟩ := hstep.2 hd
        rcases hc with (hc | hc) | hc
        · subst hc; exact hprev
        · have hp : 13 ≤ prev.2.1 := by
            simp only [crossDown, decide_eq_true_eq] at hd
            exact hd.1
          obtain ⟨e1, e2, e3, e4⟩ := bridge_down_cells hp hz hc
          obtain ⟨b, hb, hb'⟩ := bridge_mem hinc (Or.inl hy) e1 e2 ⟨e3, e4⟩
          exact ⟨b, mem_shearBoxes hbc hb, hb'⟩
        · exact ih c hc
      · rw [if_neg hd, List.mem_cons] at hc
        rcases hc with hc | hc
        · subst hc; exact hprev
        · exact ih c hc

/-- **A sheared path is covered by the sheared boxes** of a cover of the path, when its
crossings of the cut are unit `y`-steps. -/
theorem covers_shear {L : List Pt} {S : List (Pt × Pt)} (hch : List.IsChain Step L)
    (hS : Covers L S) : Covers (shear L) (shearBoxes S) := by
  cases L with
  | nil => intro c hc; simp [shear] at hc
  | cons a rest => exact covers_shearGo S rest a hch hS

/-- A unit step is a `Step`. -/
theorem step_of_unit {a b : Pt}
    (h : (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
      (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1)) ∨
      (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ (a.2.2 + 1 = b.2.2 ∨ b.2.2 + 1 = a.2.2))) : Step a b := by
  refine ⟨fun hu => ?_, fun hd => ?_⟩
  · simp only [crossUp, decide_eq_true_eq] at hu
    rcases h with ⟨h1, h2⟩ | h | h
    · have := congrArg Prod.fst h1; omega
    · omega
    · omega
  · simp only [crossDown, decide_eq_true_eq] at hd
    rcases h with ⟨h1, h2⟩ | h | h
    · have := congrArg Prod.fst h1; omega
    · omega
    · omega

theorem step_of_cutAdj {a b : Pt} (h : CutAdj a b) : Step a b := by
  refine ⟨fun hu => ?_, fun hd => ?_⟩
  · simp only [crossUp, decide_eq_true_eq] at hu
    rcases h with h | ⟨h1, h2, h3⟩
    · have := h.mpr hu.2
      omega
    · exact ⟨h1, h2, by omega⟩
  · simp only [crossDown, decide_eq_true_eq] at hd
    rcases h with h | ⟨h1, h2, h3⟩
    · have := h.mp hd.1
      omega
    · exact ⟨h1, h2, by omega⟩

theorem isChain_step {L : List Pt} (h : List.IsChain CutAdj L) : List.IsChain Step L :=
  h.imp fun _ _ hab => step_of_cutAdj hab

theorem cutAdj_above {a b : Pt} (ha : 13 ≤ a.2.1) (hb : 13 ≤ b.2.1) : CutAdj a b :=
  Or.inl ⟨fun _ => hb, fun _ => ha⟩

theorem cutAdj_below {a b : Pt} (ha : a.2.1 ≤ 12) (hb : b.2.1 ≤ 12) : CutAdj a b :=
  Or.inl ⟨fun h => by omega, fun h => by omega⟩

/-- A chain from a relation that holds between any two members. -/
theorem isChain_of_forall {α : Type} {R : α → α → Prop} :
    ∀ (L : List α), (∀ a ∈ L, ∀ b ∈ L, R a b) → List.IsChain R L
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    refine List.IsChain.cons_cons (h a (by simp) b (by simp)) (isChain_of_forall (b :: rest) ?_)
    intro x hx y hy
    exact h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

/-- A path above the cut. -/
theorem isChain_above (L : List Pt) (h : ∀ a ∈ L, 13 ≤ a.2.1) : List.IsChain CutAdj L :=
  isChain_of_forall L fun a ha b hb => cutAdj_above (h a ha) (h b hb)

/-- A path below the cut. -/
theorem isChain_below (L : List Pt) (h : ∀ a ∈ L, a.2.1 ≤ 12) : List.IsChain CutAdj L :=
  isChain_of_forall L fun a ha b hb => cutAdj_below (h a ha) (h b hb)

/-- A vertical run upwards. -/
theorem isChain_up (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) := by
  rw [List.isChain_map]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.isChain_range_succ]
    intro k _
    refine Or.inr ⟨rfl, rfl, Or.inl ?_⟩
    dsimp only
    omega

/-- A vertical run downwards. -/
theorem isChain_down (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) := by
  rw [List.isChain_map]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.isChain_range_succ]
    intro k _
    refine Or.inr ⟨rfl, rfl, Or.inr ?_⟩
    dsimp only
    omega

/-- A list of naturals cast to integers through the list monad (the elaborated form of
`(List.range n).map fun k => (.., (k : Int), ..)` when the binder is read as an integer), mapped:
the same as mapping the casts. -/
theorem map_bind_cast {β : Type} (f : ℤ → β) :
    ∀ l : List ℕ,
      List.map f (l >>= fun a => pure (a : ℤ)) = l.map (fun a : ℕ => f (a : ℤ))
  | [] => rfl
  | a :: l => by
    have h : ((a :: l) >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) =
        (a : ℤ) :: (l >>= fun b : ℕ => (pure (b : ℤ) : List ℤ)) := rfl
    rw [h]
    simp only [List.map_cons, map_bind_cast f l]

/-- A `finRange` list is the `range` list of the values. -/
theorem map_finRange_val {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f :=
  List.ext_getElem (by simp) (fun k h1 h2 => by simp)

/-- A vertical run upwards, indexed by `Fin n`. -/
theorem isChain_upF (x y0 z : ℤ) (n : ℕ) :
    List.IsChain CutAdj ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact isChain_up x y0 z n

/-- **Chains over a `flatMap`**: each block a chain, every cell of a block related to every
cell of the next block. -/
theorem isChain_flatMap {α β : Type} {R : β → β → Prop} (g : α → List β) :
    ∀ (l : List α), (∀ a ∈ l, g a ≠ [] ∧ List.IsChain R (g a)) →
      List.IsChain (fun a b => ∀ x ∈ g a, ∀ y ∈ g b, R x y) l →
        List.IsChain R (l.flatMap g)
  | [], _, _ => by simp
  | [a], h, _ => by simpa using (h a (by simp)).2
  | a :: b :: rest, h, hc => by
    have hab := (List.isChain_cons_cons.mp hc).1
    have ih := isChain_flatMap g (b :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (List.isChain_cons_cons.mp hc).2
    rw [List.flatMap_cons]
    refine List.isChain_append.mpr ⟨(h a (by simp)).2, ih, fun x hx y hy => ?_⟩
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (h b (by simp)).1] at hy
    exact hab x (List.mem_of_getLast? hx) y (List.mem_of_mem_head? hy)

/-- The first element of a `flatMap`. -/
theorem head?_flatMap_of {α β : Type} (g : α → List β) (l : List α) (a : α)
    (hl : l.head? = some a) (hg : g a ≠ []) : (l.flatMap g).head? = (g a).head? := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at hl
    subst hl
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ hg]

/-- The last element of a `flatMap`. -/
theorem getLast?_flatMap_of {α β : Type} (g : α → List β) :
    ∀ (l : List α) (a : α), l.getLast? = some a → g a ≠ [] →
      (l.flatMap g).getLast? = (g a).getLast?
  | [], _, hl, _ => by simp at hl
  | [x], a, hl, hg => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp
  | x :: y :: rest, a, hl, hg => by
    have hl' : (y :: rest).getLast? = some a := hl
    have ih := getLast?_flatMap_of g (y :: rest) a hl' hg
    rw [List.flatMap_cons, List.getLast?_append, ih, List.getLast?_eq_some_getLast hg]
    rfl

/-- The last element of an append whose right part ends in `a`. -/
theorem getLast?_append_some {α : Type} {l₁ l₂ : List α} {a : α}
    (h : l₂.getLast? = some a) :
    (l₁ ++ l₂).getLast? = some a := by
  rw [List.getLast?_append, h]
  rfl

/-- The last element of an append lies in its nonempty right part. -/
theorem mem_of_getLast?_append {α : Type} {l₁ l₂ : List α} {x : α} (h : l₂ ≠ [])
    (hx : x ∈ (l₁ ++ l₂).getLast?) : x ∈ l₂ := by
  rw [getLast?_append_some (List.getLast?_eq_some_getLast h)] at hx
  rw [Option.mem_def, Option.some.injEq] at hx
  rw [← hx]
  exact List.getLast_mem h

theorem head?_finRange {n : ℕ} (h : 0 < n) : (List.finRange n).head? = some ⟨0, h⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ, List.head?_cons]
    exact congrArg some (Fin.ext (by simp))

theorem getLast?_finRange {n : ℕ} (h : 0 < n) :
    (List.finRange n).getLast? = some ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ_last, getLast?_append_some (a := Fin.last k) (by simp)]
    exact congrArg some (Fin.ext (by simp))

theorem nsP_side {Y : ℤ} (hY : 14 ≤ Y) (q : Pt) : (13 ≤ (nsP Y q).2.1 ↔ 13 ≤ q.2.1) := by
  simp only [nsP]
  split_ifs <;> omega

theorem nsP_cutAdj {Y : ℤ} (hY : 14 ≤ Y) {a b : Pt} (h : CutAdj a b) :
    CutAdj (nsP Y a) (nsP Y b) := by
  by_cases hs : (13 ≤ a.2.1 ↔ 13 ≤ b.2.1)
  · refine Or.inl ?_
    rw [nsP_side hY, nsP_side hY]
    exact hs
  · rcases h with h | ⟨h1, h2, h3⟩
    · exact absurd h hs
    · have ha : a.2.1 ≤ 13 := by
        by_contra hc
        exact hs ⟨fun _ => by omega, fun _ => by omega⟩
      have hb : b.2.1 ≤ 13 := by
        by_contra hc
        exact hs ⟨fun _ => by omega, fun _ => by omega⟩
      refine Or.inr ?_
      simp only [nsP, if_neg (show ¬ Y ≤ a.2.1 by omega), if_neg (show ¬ Y ≤ b.2.1 by omega),
        add_zero]
      exact ⟨h1, h2, h3⟩

/-- **North shift with bridge cells keeps a cut-adjacent chain**: every cell moved by `nsP Y`
(`Y ≥ 14`), cells above the cut inserted before or after a cell at `y ≥ 14`. -/
theorem isChain_ins {α : Type} {Y : ℤ} (hY : 14 ≤ Y) (v : α → Pt)
    (pre post : α → List Pt)
    (hins : ∀ a, pre a ++ post a ≠ [] → 14 ≤ (v a).2.1)
    (hup : ∀ a, ∀ d ∈ pre a ++ post a, 13 ≤ d.2.1) (l : List α)
    (h : List.IsChain (fun a b => CutAdj (v a) (v b)) l) :
    List.IsChain CutAdj (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) := by
  have hblk : ∀ a, ∀ x ∈ pre a ++ nsP Y (v a) :: post a,
      x = nsP Y (v a) ∨ (13 ≤ x.2.1 ∧ 14 ≤ (v a).2.1) := by
    intro a x hx
    rcases List.mem_append.mp hx with hx | hx
    · have hne : pre a ++ post a ≠ [] := by
        intro he
        rw [List.append_eq_nil_iff] at he
        rw [he.1] at hx
        simp at hx
      exact Or.inr ⟨hup a x (List.mem_append_left _ hx), hins a hne⟩
    · rcases List.mem_cons.mp hx with hx | hx
      · exact Or.inl hx
      · have hne : pre a ++ post a ≠ [] := by
          intro he
          rw [List.append_eq_nil_iff] at he
          rw [he.2] at hx
          simp at hx
        exact Or.inr ⟨hup a x (List.mem_append_right _ hx), hins a hne⟩
  have hsh : ∀ q : Pt, 13 ≤ q.2.1 → 13 ≤ (nsP Y q).2.1 := fun q hq => (nsP_side hY q).mpr hq
  apply isChain_flatMap
  · intro a _
    refine ⟨by simp, isChain_of_forall _ fun x hx y hy => ?_⟩
    rcases hblk a x hx with hx' | ⟨hx1, hx2⟩ <;> rcases hblk a y hy with hy' | ⟨hy1, hy2⟩
    · rw [hx', hy']
      exact Or.inl Iff.rfl
    · rw [hx']
      exact cutAdj_above (hsh _ (by omega)) hy1
    · rw [hy']
      exact cutAdj_above hx1 (hsh _ (by omega))
    · exact cutAdj_above hx1 hy1
  · refine h.imp fun a b hab x hx y hy => ?_
    rcases hblk a x hx with hx' | ⟨hx1, hx2⟩ <;> rcases hblk b y hy with hy' | ⟨hy1, hy2⟩
    · rw [hx', hy']
      exact nsP_cutAdj hY hab
    · have hva : 13 ≤ (v a).2.1 := by
        rcases hab with h' | ⟨-, -, h'⟩
        · exact h'.mpr (by omega)
        · omega
      rw [hx']
      exact cutAdj_above (hsh _ hva) hy1
    · have hvb : 13 ≤ (v b).2.1 := by
        rcases hab with h' | ⟨-, -, h'⟩
        · exact h'.mp (by omega)
        · omega
      rw [hy']
      exact cutAdj_above hx1 (hsh _ hvb)
    · exact cutAdj_above hx1 hy1

theorem nsP_mem {Y : ℤ} {bx : Pt × Pt} {q : Pt} (h : InBox bx.1 bx.2 q) :
    InBox (nsB Y bx).1 (nsB Y bx).2 (nsP Y q) := by
  unfold InBox at h ⊢
  simp only [nsB, nsP]
  split_ifs <;> omega

/-- **Covers of a north shift with bridge cells**: the shifted boxes of a cover of the
unshifted cells, and boxes for the inserted cells. -/
theorem covers_ins {α : Type} (Y : ℤ) (v : α → Pt) (pre post : α → List Pt) (l : List α)
    {S D : List (Pt × Pt)} (hS : Covers (l.map v) S)
    (hD : ∀ a ∈ l, ∀ d ∈ pre a ++ post a, ∃ bx ∈ D, InBox bx.1 bx.2 d) :
    Covers (l.flatMap fun a => pre a ++ nsP Y (v a) :: post a) (S.map (nsB Y) ++ D) := by
  intro q hq
  obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
  have hq' : q = nsP Y (v a) ∨ q ∈ pre a ++ post a := by
    rcases List.mem_append.mp hq with h1 | h1
    · exact Or.inr (List.mem_append_left _ h1)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (List.mem_append_right _ h2)
  rcases hq' with hq' | hq'
  · obtain ⟨bx, hbx, hin⟩ := hS (v a) (List.mem_map_of_mem ha)
    rw [hq']
    exact ⟨nsB Y bx, List.mem_append_left _ (List.mem_map_of_mem hbx), nsP_mem hin⟩
  · obtain ⟨bx, hbx, hin⟩ := hD a ha q hq'
    exact ⟨bx, List.mem_append_right _ hbx, hin⟩

/-- Every cell in its own point box. -/
theorem covers_points (L : List Pt) : Covers L (L.map fun q => (q, q)) :=
  fun q hq => ⟨(q, q), List.mem_map_of_mem hq, inBox_self q⟩

theorem covers_up (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 + (k : ℤ), z)) [upBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, upBox]
  omega

theorem covers_upF (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.finRange n).map fun i => (x, y0 + (i.val : ℤ), z)) [upBox x y0 z n] := by
  rw [map_finRange_val n (fun k : ℕ => (x, y0 + (k : ℤ), z))]
  exact covers_up x y0 z n

theorem covers_down (x y0 z : ℤ) (n : ℕ) :
    Covers ((List.range n).map fun k : ℕ => (x, y0 - (k : ℤ), z)) [downBox x y0 z n] := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [InBox, downBox]
  omega

theorem sp_mem_shearGo : ∀ (rest : List Pt) (prev sp : Pt), sp ∈ shearGo prev sp rest
  | [], _, _ => by simp [shearGo]
  | cur :: rest, prev, sp => by
    unfold shearGo
    split_ifs <;> simp

theorem mem_shearGo : ∀ (rest : List Pt) (prev sp q : Pt), q ∈ rest →
    shP q ∈ shearGo prev sp rest
  | [], _, _, _, h => by simp at h
  | cur :: rest, prev, sp, q, h => by
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      have := sp_mem_shearGo rest cur (shP cur)
      unfold shearGo
      split_ifs <;> simp [this]
    · have := mem_shearGo rest cur (shP cur) q h
      unfold shearGo
      split_ifs <;> simp [this]

/-- **Every cell of a path, shifted, is a cell of its shear.** -/
theorem mem_shear {L : List Pt} {q : Pt} (h : q ∈ L) : shP q ∈ shear L := by
  cases L with
  | nil => simp at h
  | cons a rest =>
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact sp_mem_shearGo rest a (shP a)
    · exact mem_shearGo rest a (shP a) q h

end Tile.Geometry.Shear



end

-- source: Tile.Construction.Passes.Fan.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

end Tile.Construction.Passes.Fan.Route

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralInventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralLaunchFibre

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchRoute

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralRouteRoles

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

/-- An axis segment commutes with horizontal translation: its step count and
orientation depend only on coordinate differences. -/
theorem axisSegment_shiftX (d : Int) (a b : Pt) :
    axisSegment (shiftX d a) (shiftX d b) =
      (axisSegment a b).map (shiftX d) := by
  have hx : b.1 + d - (a.1 + d) = b.1 - a.1 := by omega
  simp only [axisSegment, shiftX, hx, bne_iff_ne]
  split_ifs <;> simp [List.map_map, Function.comp_def, shiftX,
    add_assoc, add_comm]
  all_goals
    intro i hi horder
    omega

/-- Translating the corner list translates the entire source polyline. The
proof follows the list recursion, independently of path length. -/
theorem polyline_shiftX (d : Int) (xs : List Pt) :
    polyline (xs.map (shiftX d)) = (polyline xs).map (shiftX d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [List.map_cons, polyline, axisSegment_shiftX,
        List.map_append, List.map_cons]
      simp only [List.map_cons] at ih
      rw [ih, List.map_drop]

/-- The source direction selector depends on coordinate differences, so a
common horizontal translation preserves even its fallback direction. -/
theorem toward_shiftX (d : Int) (a b : Pt) :
    toward (shiftX d a) (shiftX d b) = toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [toward, shiftX, hp, hm]
  rfl

theorem lowerCorners_shiftX (first : Bool) (x d : Int) :
    lowerCorners first (x + d) = (lowerCorners first x).map (shiftX d) := by
  cases first <;> simp [lowerCorners, shiftX, add_assoc, add_sub_assoc] <;> omega

theorem lowerPoints_shiftX (first : Bool) (x d : Int) :
    lowerPoints first (x + d) = (lowerPoints first x).map (shiftX d) := by
  unfold lowerPoints
  rw [lowerCorners_shiftX, polyline_shiftX]

theorem tailPoints_shiftX (x d : Int) :
    tailPoints (x + d) = (tailPoints x).map (shiftX d) := by
  have hc : [(x + d,2,0), (x + d,2,5), (x + d + 1,2,5),
      (x + d + 1,8,5), (x + d,8,5)] =
      ([(x,2,0), (x,2,5), (x+1,2,5), (x+1,8,5), (x,8,5)] : List Pt).map
        (shiftX d) := by simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  rw [hc, polyline_shiftX, List.map_dropLast]

/-- A translated path has the same row at each semantic path index. -/
theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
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
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

theorem lowerPoints_length (first : Bool) (x : Int) :
    (lowerPoints first x).length = (lowerPoints first 31).length := by
  have h := congrArg List.length (lowerPoints_shiftX first 31 (x - 31))
  simpa using h

/-- A lower-path row is independent of the release column. -/
theorem lowerTile_eq (p : Parity) (first : Bool) (x : Int)
    (i : Fin (lowerPoints first x).length) :
    serialTile (lowerPoints first x) (x,8,5)
      (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
      (some (xm, .west p .entrance)) i =
    serialTile (lowerPoints first 31) (31,8,5)
      (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
      (some (xm, .west p .entrance))
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  have h := serialTile_shiftX (x - 31) (lowerPoints first 31) (31,8,5)
    (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
    (some (xm, .west p .entrance))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Fan.StructuralTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralTranslate

end Tile.Construction.Passes.Fan.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Fan.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Driver

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralExcursion

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (p : Parity) (s : State) (b : Bool) :
    (rawStorePiece p s b).map Prod.fst =
      rawStorePositions p b (output s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (hbridge : bridge.1 = pos x y 2) :
    (xs.flatMap fun (q,t) =>
      let translated := (northShift y q, change q t)
      if q = pos x y 2 then [bridge,translated] else [translated]).map Prod.fst =
    (xs.map Prod.fst).flatMap (fun q =>
      if q = pos x y 2 then [pos x y 2,northShift y q]
      else [northShift y q]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨q,t⟩
      by_cases hq : q = pos x y 2
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, hbridge, ih]
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, ih]

theorem nativeStore_positions (p : Parity) (s : State) (b : Bool) :
    (nativeStorePiece p s b).map Prod.fst =
      nativeStorePositions p b (output s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (output s b).1) (storeX p)
      (rawStorePiece p s b) (changedStoreTile p s b)
      (storeBridge p s b) rfl

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (p : Parity) (s : State) (b : Bool) :
    (nativeReturnPiece p s b).map Prod.fst =
      nativeReturnPositions p (output s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath p s b).map Prod.fst =
      returnPathPositions p (output s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (output s b).1).length)
        (fun i => let q := returnPoint p (output s b).1 i;
          northShift (sourceStoreY (output s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile p s b)
        (crossesDown p (output s b).1)
        (returnBridge p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

theorem excursion_positions (p : Parity) (s : State) (b : Bool) :
    (excursionPiece p s b).map Prod.fst = excursionPositions (output s b) := by
  simp [excursionPiece, excursionPositions, List.map_map, Function.comp_def]

theorem stationPiece_positions (p : Parity) (s : State) (b : Bool) :
    (stationPiece p s b).map Prod.fst =
      stationPositions p b (output s b) := by
  simp only [stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, excursion_positions, nativeReturn_positions]
  rfl

end Tile.Construction.Passes.Fan.Positions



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

end Tile.Construction.Passes.Delay.PrefixAdjacency



end

-- source: Tile.Construction.Passes.Lift.PolylineShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PolylineShear

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment Pt)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned polyline_chain polyline_last)

theorem isChain_of_alignedB : ∀ xs : List Pt, alignedB xs = true → List.IsChain Aligned xs
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: rest, h => by
    simp only [alignedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.IsChain.cons_cons h.1 (isChain_of_alignedB (b :: rest) h.2)

/-- **The source polyline is the polyline of `Tile.Geometry.Segments`.** -/
theorem polyline_eq_seg : ∀ xs : List Pt, polyline xs = Tile.Geometry.Segments.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    show a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 =
      Tile.Geometry.Segments.polyline (a :: b :: rest)
    rw [polyline_eq_seg (b :: rest)]
    rfl

/-- A source polyline lies in the segment boxes of its corners. -/
theorem covers_polyline (xs : List Pt) :
    Tile.Geometry.Segments.Covers (polyline xs) (Tile.Geometry.Segments.pieceBoxes xs) := by
  rw [polyline_eq_seg]
  exact Tile.Geometry.Segments.covers_polyline xs

/-- Through aligned corners, the crossings of the shear cut are unit `y`-steps. -/
theorem step_chain {xs : List Pt} (h : List.IsChain Aligned xs) :
    List.IsChain Tile.Geometry.Shear.Step (polyline xs) :=
  (polyline_chain xs h).imp fun _ _ hab => Tile.Geometry.Shear.step_of_unit hab

/-- The same with one more cell `d` after the last corner `c`. -/
theorem step_chain_append {xs : List Pt} {c d : Pt} (h : List.IsChain Aligned xs)
    (hl : xs.getLast? = some c) (hd : Tile.Geometry.Shear.Step c d) :
    List.IsChain Tile.Geometry.Shear.Step (polyline xs ++ [d]) := by
  rw [List.isChain_append]
  refine ⟨step_chain h, .singleton d, ?_⟩
  intro x hx y hy
  rw [polyline_last xs h, hl] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
  subst hx
  subst hy
  exact hd

end Tile.Construction.Passes.Lift.PolylineShear



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt)

open Tile.Geometry.Segments (pieceBoxes Covers covers_single InBox)

open Tile.Geometry.Shear (shear shearBoxes covers_shear)

open Tile.Construction.Passes.Lift.PolylineShear (covers_polyline step_chain step_chain_append isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

/-- **Annotating keeps the cells.** -/
theorem annotateR_cells : ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map EntR.c = L.map cellR
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotateR, List.map_cons, cellR, annotateR_cells (P3 m.1) rest]

theorem bridgeMovesR_cells (a b : MoveR) (g : LR) (up : Bool) :
    (bridgeMovesR a b g up).map cellR = Tile.Geometry.Shear.bridge (cellR a) (cellR b) up := by
  simp only [bridgeMovesR, Tile.Geometry.Shear.bridge, List.map_map]
  rfl

/-- **The shear commutes with the cells.** -/
theorem shearGoR_cells : ∀ (L : List MoveR) (prev sprev : MoveR),
    (shearGoR prev sprev L).map cellR =
      Tile.Geometry.Shear.shearGo (cellR prev) (cellR sprev) (L.map cellR)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpR prev cur = Tile.Geometry.Shear.crossUp (cellR prev) (cellR cur) := rfl
    have hd : crossesDownR prev cur = Tile.Geometry.Shear.crossDown (cellR prev) (cellR cur) :=
      rfl
    have hs : cellR (shiftedR cur) = Tile.Geometry.Shear.shP (cellR cur) := rfl
    have hbb : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (beforeBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (afterBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have ih := shearGoR_cells rest
    simp only [shearGoR, Tile.Geometry.Shear.shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesR_cells, hbb, hab, hs, ih]

theorem shearMovesR_cells (L : List MoveR) :
    (shearMovesR L).map cellR = shear (L.map cellR) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesR, shear, List.map_cons]
    exact shearGoR_cells rest a (shiftedR a)

/-- The cells of a serial piece are its points. -/
theorem serialPieceR_cells (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) :
    (serialPieceR xs producer incoming edge finalPort).map cellR = xs := by
  have h : (serialPieceR xs producer incoming edge finalPort).map cellR =
      (List.finRange xs.length).map xs.get := by
    simp only [serialPieceR, List.map_map]
    rfl
  rw [h]
  first
    | exact List.finRange_map_get xs
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp)

theorem eT_cells :
    eT.map EntR.c =
      shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline tailCR ++ [(31, 8, 5)]) := by
  rw [eT, annotateR_cells, TR, shearMovesR_cells, List.map_append, tailPieceR, serialPieceR_cells]
  all_goals rfl

theorem eLo_cells (first : Bool) :
    (eLo first).map EntR.c = shear (lowerPoints 31 0 first) := by
  rw [eLo, annotateR_cells, LoR, shearMovesR_cells, lowerPieceR, serialPieceR_cells]

theorem eH_cells : eH.map EntR.c = shear (headPoints (-1) 0) := by
  rw [eH, annotateR_cells, HR, shearMovesR_cells, headPieceR, serialPieceR_cells]

theorem coverT : Covers (eT.map EntR.c) boxT := by
  rw [eT_cells]
  exact covers_shear
    (step_chain_append (c := (32, 8, 5)) (isChain_of_alignedB _ (by decide)) rfl (by decide))
    ((covers_polyline tailCR).append (covers_single _))

theorem coverLo (first : Bool) : Covers ((eLo first).map EntR.c) (boxLo first) := by
  rw [eLo_cells]
  exact covers_shear (step_chain (isChain_of_alignedB _ (by cases first <;> decide)))
    (covers_polyline _)

theorem coverH : Covers (eH.map EntR.c) boxH := by
  rw [eH_cells]
  exact covers_shear (step_chain (isChain_of_alignedB _ (by decide))) (covers_polyline _)

theorem coverW : Covers (eW.map EntR.c) boxW := by
  rw [eW, annotateR_cells, WR, List.map_append, westPieceR, List.map_map]
  refine Covers.append ?_ (covers_single _)
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hi := i.isLt
  refine ⟨((29, 8, 5), (0, 8, 5)), by simp, ?_⟩
  show InBox (29, 8, 5) (0, 8, 5) (31 - 2 - ((i.val : ℕ) : ℤ), 8, 5)
  simp only [InBox]
  omega

theorem geo_nT : cT.Nodup := by decide +kernel

theorem geo_nS : ∀ f, (cS f).Nodup := by decide +kernel

theorem geo_nH : cH.Nodup := by decide +kernel

theorem geo_T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6) := by
  decide +kernel

theorem geo_S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6) := by decide +kernel

theorem geo_H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧
    c ≠ (-1, 8, 4) := by decide +kernel

theorem geo : Geo := ⟨geo_nT, geo_nS, geo_nH, geo_T, geo_S, geo_H⟩

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Lift.Lift1StationShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1StationShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Geometry.Segments (Covers InBox pieceBoxes covers_single inBox_self)

open Tile.Geometry.Shear

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt MoveL LL P3 Ent annotate ents stationL stationPieceL nativeStationPieceL readerPieceL nativeStorePieceL rawStorePieceL nativeReturnPieceL nativeReturnPathL loPieceL guidePieceL forkTileL storeBridgeL returnBridgeL shearMovesL shearGoL shiftedL crossesUpL crossesDownL crossedGlueL beforeBridgeL afterBridgeL bridgeMovesL)

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown)

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint)

theorem annotate_cells : ∀ (pr : Pt) (l : List MoveL), (annotate pr l).map Ent.c = l.map cellL
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotate, List.map_cons, cellL, annotate_cells (P3 m.1) rest]

theorem bridgeMovesL_cells (a b : MoveL) (g : LL) (up : Bool) :
    (bridgeMovesL a b g up).map cellL = bridge (cellL a) (cellL b) up := by
  simp only [bridgeMovesL, bridge, List.map_map]
  rfl

theorem shearGoL_cells : ∀ (L : List MoveL) (prev sprev : MoveL),
    (shearGoL prev sprev L).map cellL = shearGo (cellL prev) (cellL sprev) (L.map cellL)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpL prev cur = crossUp (cellL prev) (cellL cur) := rfl
    have hd : crossesDownL prev cur = crossDown (cellL prev) (cellL cur) := rfl
    have hs : cellL (shiftedL cur) = shP (cellL cur) := rfl
    have hbb : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (beforeBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveL) (g : LL) (up : Bool), cellL (afterBridgeL a g up) = cellL a :=
      fun _ _ _ => rfl
    have ih := shearGoL_cells rest
    simp only [shearGoL, shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesL_cells, hbb, hab, hs, ih]

theorem shearMovesL_cells (L : List MoveL) : (shearMovesL L).map cellL = shear (L.map cellL) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesL, shear, List.map_cons]
    exact shearGoL_cells rest a (shiftedL a)

/-- **The station cells are the shear of the unsheared station cells.** -/
theorem ents_shear (p : Parity) (b w : Bool) :
    (ents p b w).map Ent.c = shear ((stationPieceL p b w).map cellL) := by
  rw [Tile.Construction.Passes.Lift.Lift1J.ents, annotate_cells,
      Tile.Construction.Passes.Lift.Lift1J.stationL, shearMovesL_cells]

theorem reader_cells (b : Bool) : (readerPieceL b).map cellL = readerC b := by
  cases b <;> rfl

theorem rawStore_cells (p : Parity) (b w : Bool) :
    (rawStorePieceL p b w).map cellL = startC p b ++ runC p b w ++ termC p w := by
  cases p <;> simp only [rawStorePieceL, startC, runC, termC, List.map_append, List.map_map] <;> rfl

theorem map_flatMap' {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, map_flatMap' f g l]

theorem store_cells (p : Parity) (b w : Bool) :
    (nativeStorePieceL p b w).map cellL = storeC p b w := by
  rw [nativeStorePieceL, map_flatMap', storeC]
  congr 1
  funext m
  dsimp only
  unfold preS
  split_ifs <;> rfl

theorem return_cells (p : Parity) (w : Bool) : (nativeReturnPathL p w).map cellL = retC p w := by
  rw [nativeReturnPathL, map_flatMap', retC]
  congr 1
  funext i
  dsimp only
  unfold postR
  cases crossesDown p w i <;> rfl

theorem lo_cells (p : Parity) : (loPieceL p).map cellL = loC p := by
  cases p <;> rfl

theorem guide_cells : guidePieceL.map cellL = guideC := by
  simp only [guidePieceL, guideC, List.map_map]
  rfl

/-- **The unsheared station cells, piece by piece.** -/
theorem cells_eq (p : Parity) (b w : Bool) :
    (stationPieceL p b w).map cellL =
      readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC ++ [(31, 1, 0)] := by
  rw [stationPieceL, nativeStationPieceL, Tile.Construction.Passes.Lift.Lift1J.nativeReturnPieceL]
  simp only [List.map_append, reader_cells, store_cells, return_cells, lo_cells, guide_cells,
    List.map_cons, List.map_nil]
  rfl

theorem storeY_ge (w : Bool) : 16 ≤ sourceStoreY w := by cases w <;> decide

theorem reader_below (b : Bool) : ∀ q ∈ readerC b, q.2.1 ≤ 12 := by
  cases b <;> decide

theorem start_below (p : Parity) (b : Bool) : ∀ q ∈ startC p b, q.2.1 ≤ 12 := by
  cases p <;> cases b <;> decide

theorem term_above (p : Parity) (w : Bool) : ∀ q ∈ termC p w, 13 ≤ q.2.1 := by
  cases p <;> cases w <;> decide

theorem lo_below (p : Parity) : ∀ q ∈ loC p, q.2.1 ≤ 12 := by
  cases p <;> decide

theorem guidePoints_eq :
    Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
      Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCorners := rfl

theorem mem_guidePoints (i : Fin 63) :
    thisPoint i ∈ Tile.Construction.Passes.Fan.StructuralGuide.guidePoints := by
  unfold thisPoint Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint
  exact List.getElem_mem ..

theorem cover_guide : Covers guideC (pieceBoxes guideCorners) := by
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have h := mem_guidePoints i
  rw [guidePoints_eq] at h
  exact Tile.Construction.Passes.Lift.PolylineShear.covers_polyline guideCorners _ h

theorem guide_below : ∀ q ∈ guideC, q.2.1 ≤ 12 := by
  intro q hq
  have h := Tile.Geometry.Segments.region_of_covers cover_guide
    (x0 := 7) (x1 := 31) (y0 := 1) (y1 := 9) (z0 := 0) (z1 := 7) (by decide) q hq
  unfold Tile.Geometry.Segments.InReg at h
  omega

theorem guideC_ne : guideC ≠ [] := by
  simp [guideC]

/-- The first source store move. -/
theorem rawStore_head (p : Parity) (b w : Bool) :
    ∃ t, (rawStorePieceL p b w).head? = some (pos 0 (sourceStartY b) 0, t) :=
  ⟨Tile.Construction.Passes.Lift.Lift1J.startTileL p b, rfl⟩

/-- The last source store move. -/
theorem rawStore_last (p : Parity) (b w : Bool) :
    ∃ t, (rawStorePieceL p b w).getLast? = some (pos 2 (sourceStoreY w) 0, t) := by
  cases p <;>
    exact ⟨_, by
      rw [rawStorePieceL]
      simp only [List.getLast?_append]
      rfl⟩

theorem pos_ne_z {a b c a' b' c' : ℤ} (h : c ≠ c') : pos a b c ≠ pos a' b' c' := by
  intro he
  have h2 := congrFun he 2
  exact h h2

theorem store_head_below (p : Parity) (b w : Bool) :
    ∀ y ∈ (storeC p b w).head?, y.2.1 ≤ 12 := by
  obtain ⟨t, ht⟩ := rawStore_head p b w
  intro y hy
  rw [storeC, head?_flatMap_of
    (fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []) _ _ ht (by simp)] at hy
  have hpre : preS p w (pos 0 (sourceStartY b) 0, t) = [] := by
    unfold preS
    exact if_neg (pos_ne_z (by decide))
  rw [hpre] at hy
  simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  change sourceStartY b + (if sourceStoreY w ≤ sourceStartY b then 1 else 0) ≤ 12
  cases b <;> cases w <;> decide

theorem store_last_above (p : Parity) (b w : Bool) :
    ∀ x ∈ (storeC p b w).getLast?, 13 ≤ x.2.1 := by
  obtain ⟨t, ht⟩ := rawStore_last p b w
  intro x hx
  rw [storeC, getLast?_flatMap_of
    (fun m => preS p w m ++ nsP (sourceStoreY w) (cellL m) :: []) _ _ ht (by simp)] at hx
  have hpre : preS p w (pos 2 (sourceStoreY w) 0, t) = [] := by
    unfold preS
    exact if_neg (pos_ne_z (by decide))
  rw [hpre] at hx
  simp only [List.nil_append, List.getLast?_singleton, Option.mem_def,
    Option.some.injEq] at hx
  rw [← hx]
  change 13 ≤ sourceStoreY w + (if sourceStoreY w ≤ sourceStoreY w then 1 else 0)
  cases w <;> decide

theorem returnPoints_pos (p : Parity) (w : Bool) : 0 < (returnPoints p w).length := by
  cases p <;> cases w <;> decide

theorem ret_head_above (p : Parity) (w : Bool) :
    ∀ y ∈ (retC p w).head?, 13 ≤ y.2.1 := by
  intro y hy
  rw [retC, head?_flatMap_of
    (fun i => ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i) _ _
    (head?_finRange (returnPoints_pos p w)) (by simp)] at hy
  simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hy]
  have h0 : (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 = sourceStoreY w := by
    cases p <;> cases w <;> rfl
  change 13 ≤ (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 +
    (if sourceStoreY w ≤ (returnPoint p w ⟨0, returnPoints_pos p w⟩).2.1 then 1 else 0)
  rw [h0]
  have := storeY_ge w
  split_ifs <;> omega

theorem ret_last_below (p : Parity) (w : Bool) :
    ∀ x ∈ (retC p w).getLast?, x.2.1 ≤ 12 := by
  intro x hx
  rw [retC, getLast?_flatMap_of
    (fun i => ([] : List Pt) ++ nsP (sourceStoreY w) (returnPoint p w i) :: postR p w i) _ _
    (getLast?_finRange (returnPoints_pos p w)) (by simp)] at hx
  have hc : crossesDown p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩ = false := by
    cases p <;> cases w <;> rfl
  have h1 : (returnPoint p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩).2.1 = 1 := by
    cases p <;> cases w <;> rfl
  have hpost : postR p w ⟨(returnPoints p w).length - 1, by
      have := returnPoints_pos p w
      omega⟩ = [] := by
    unfold postR
    rw [hc]
    rfl
  rw [hpost] at hx
  simp only [List.nil_append, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
  rw [← hx]
  simp only [nsP]
  rw [h1]
  have := storeY_ge w
  split_ifs <;> omega

theorem chain_rawStore (p : Parity) (b w : Bool) :
    List.IsChain CutAdj (startC p b ++ runC p b w ++ termC p w) := by
  have hn : 0 < northRunCount b w := by cases b <;> cases w <;> decide
  have hrunH : (runC p b w).head? = some (storeX p, sourceStartY b + 1 + 0, 2) := by
    rw [runC, List.head?_map, head?_finRange hn]
    rfl
  have hrunL : (runC p b w).getLast? =
      some (storeX p, sourceStartY b + 1 + ((northRunCount b w - 1 : ℕ) : ℤ), 2) := by
    rw [runC, List.getLast?_map, getLast?_finRange hn]
    rfl
  have hstartL : (startC p b).getLast? = some (storeX p, sourceStartY b, 2) := by
    rw [startC]
    exact getLast?_append_some rfl
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨isChain_below _ (start_below p b),
    isChain_upF (storeX p) (sourceStartY b + 1) 2 (northRunCount b w), fun x hx y hy => ?_⟩,
    isChain_above _ (term_above p w),
    fun x hx y hy => ?_⟩
  · rw [hstartL, Option.mem_def, Option.some.injEq] at hx
    rw [hrunH, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact Or.inr ⟨rfl, rfl, Or.inl (by dsimp only; omega)⟩
  · rw [getLast?_append_some hrunL, Option.mem_def, Option.some.injEq] at hx
    refine cutAdj_above ?_ (term_above p w y (List.mem_of_mem_head? hy))
    rw [← hx]
    change 13 ≤ sourceStartY b + 1 + ((northRunCount b w - 1 : ℕ) : ℤ)
    cases b <;> cases w <;> decide

/-- The even return points, by pieces. -/
theorem even_pieces (w : Bool) :
    Tile.Construction.Passes.Delay.Return.evenReturnPoints w =
      ((if w then [(3, sourceStoreY w, 0), (3, 17, 0), (3, 18, 0)] else [(3, sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      (List.range 17).map (fun k : ℕ => ((3 : ℤ), (17 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)] := by
  unfold Tile.Construction.Passes.Delay.Return.evenReturnPoints
  rfl

/-- The odd return points, by pieces. -/
theorem odd_pieces (w : Bool) :
    Tile.Construction.Passes.Delay.Return.oddReturnPoints w =
      ([(3, sourceStoreY w, 0), (4, sourceStoreY w, 0), (4, sourceStoreY w, 1),
        (4, sourceStoreY w, 2), (4, sourceStoreY w, 3)] ++
        (List.range (19 - sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), sourceStoreY w + 1 + (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      (List.range 18).map (fun k : ℕ => ((5 : ℤ), (18 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)] := by
  unfold Tile.Construction.Passes.Delay.Return.oddReturnPoints
  simp only [map_bind_cast]

theorem returnPoints_even (w : Bool) :
    returnPoints .even w = Tile.Construction.Passes.Delay.Return.evenReturnPoints w := rfl

theorem returnPoints_odd (w : Bool) :
    returnPoints .odd w = Tile.Construction.Passes.Delay.Return.oddReturnPoints w := rfl

/-- A path `A ++ D ++ B`: `A` above the cut ending above, `D` a run whose first cell is above and
whose last cell is below, `B` below the cut. -/
theorem chain_ADB {A D B : List Pt} (hA : ∀ q ∈ A, 13 ≤ q.2.1) (hD : List.IsChain CutAdj D)
    (hB : ∀ q ∈ B, q.2.1 ≤ 12) {d₀ d₁ : Pt} (h0 : D.head? = some d₀)
    (h1 : D.getLast? = some d₁)
    (h0' : 13 ≤ d₀.2.1) (h1' : d₁.2.1 ≤ 12) : List.IsChain CutAdj (A ++ D ++ B) := by
  refine List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨isChain_above A hA, hD,
    fun x hx y hy => ?_⟩, isChain_below B hB, fun x hx y hy => ?_⟩
  · rw [h0, Option.mem_def, Option.some.injEq] at hy
    rw [hy] at h0'
    exact cutAdj_above (hA x (List.mem_of_getLast? hx)) h0'
  · rw [getLast?_append_some h1, Option.mem_def, Option.some.injEq] at hx
    rw [hx] at h1'
    exact cutAdj_below h1' (hB y (List.mem_of_mem_head? hy))

theorem chain_return (p : Parity) (w : Bool) : List.IsChain CutAdj (returnPoints p w) := by
  cases p
  · rw [returnPoints_even, even_pieces]
    exact chain_ADB (by cases w <;> decide) (isChain_down 3 17 3 17) (by decide)
      (d₀ := (3, 17, 3)) (d₁ := (3, 1, 3)) (by decide) (by decide) (by decide) (by decide)
  · rw [returnPoints_odd, odd_pieces]
    exact chain_ADB (by cases w <;> decide) (isChain_down 5 18 3 18) (by decide)
      (d₀ := (5, 18, 3)) (d₁ := (5, 1, 3)) (by decide) (by decide) (by decide) (by decide)

theorem finRange_returnPoint (p : Parity) (w : Bool) :
    (List.finRange (returnPoints p w).length).map (returnPoint p w) = returnPoints p w := by
  first
    | exact List.finRange_map_get (returnPoints p w)
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp [returnPoint])

theorem mem_postR {p : Parity} {w : Bool} {i : Fin (returnPoints p w).length} {d : Pt}
    (hd : d ∈ postR p w i) :
    crossesDown p w i = true ∧ d = (if p = .odd then 5 else 3, sourceStoreY w, 3) := by
  unfold postR at hd
  cases hc : crossesDown p w i
  · rw [hc] at hd
    simp at hd
  · rw [hc] at hd
    exact ⟨rfl, List.mem_singleton.mp hd⟩

theorem chain_store (p : Parity) (b w : Bool) : List.IsChain CutAdj (storeC p b w) := by
  have hY := storeY_ge w
  refine isChain_ins (by omega) cellL (preS p w) (fun _ => []) ?_ ?_ _ ?_
  · intro m hm
    simp only [List.append_nil, preS] at hm
    split_ifs at hm with h
    · change 14 ≤ m.1 1
      rw [h]
      change 14 ≤ sourceStoreY w
      omega
    · exact absurd rfl hm
  · intro m d hd
    simp only [List.append_nil, preS] at hd
    split_ifs at hd
    · rw [List.mem_singleton] at hd
      rw [hd]
      change 13 ≤ sourceStoreY w
      omega
    · simp at hd
  · have h := chain_rawStore p b w
    rw [← rawStore_cells] at h
    rwa [List.isChain_map] at h

theorem chain_ret (p : Parity) (w : Bool) : List.IsChain CutAdj (retC p w) := by
  have hY := storeY_ge w
  refine isChain_ins (by omega) (returnPoint p w) (fun _ => []) (postR p w) ?_ ?_ _ ?_
  · intro i hi
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hi
    simp only [List.nil_append] at hd
    have h := (mem_postR hd).1
    simp only [crossesDown, decide_eq_true_eq] at h
    have := h.1
    omega
  · intro i d hd
    simp only [List.nil_append] at hd
    rw [(mem_postR hd).2]
    change 13 ≤ sourceStoreY w
    omega
  · have h := chain_return p w
    rw [← finRange_returnPoint] at h
    rwa [List.isChain_map] at h

/-- **Every crossing of the cut by the unsheared station is a unit `y`-step.** -/
theorem chain_cells (p : Parity) (b w : Bool) :
    List.IsChain CutAdj ((stationPieceL p b w).map cellL) := by
  rw [cells_eq]
  have hst := chain_store p b w
  have hrt := chain_ret p w
  have hstne : storeC p b w ≠ [] := by
    obtain ⟨t, ht⟩ := rawStore_head p b w
    have hm : nsP (sourceStoreY w) (cellL (pos 0 (sourceStartY b) 0, t)) ∈ storeC p b w := by
      unfold storeC
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_mem_head? ht, by simp⟩
    exact List.ne_nil_of_mem hm
  have hrtne : retC p w ≠ [] := by
    have hm :
        nsP (sourceStoreY w) (returnPoint p w ⟨0, returnPoints_pos p w⟩) ∈ retC p w := by
      unfold retC
      exact List.mem_flatMap.mpr ⟨⟨0, returnPoints_pos p w⟩, List.mem_finRange _, by simp⟩
    exact List.ne_nil_of_mem hm
  have hloL : (loC p).getLast? = some (7, 1, 0) := by cases p <;> rfl
  -- reader ++ store
  have h1 : List.IsChain CutAdj (readerC b ++ storeC p b w) :=
    List.isChain_append.mpr ⟨isChain_below _ (reader_below b), hst, fun x hx y hy =>
      cutAdj_below (reader_below b x (List.mem_of_getLast? hx)) (store_head_below p b w y hy)⟩
  -- return ++ LO tail
  have h2 : List.IsChain CutAdj (retC p w ++ loC p) :=
    List.isChain_append.mpr ⟨hrt, isChain_below _ (lo_below p), fun x hx y hy =>
      cutAdj_below (ret_last_below p w x hx) (lo_below p y (List.mem_of_mem_head? hy))⟩
  have h3 : List.IsChain CutAdj (readerC b ++ storeC p b w ++ (retC p w ++ loC p)) :=
    List.isChain_append.mpr ⟨h1, h2, fun x hx y hy => by
      rw [getLast?_append_some (List.getLast?_eq_some_getLast hstne)] at hx
      have hx' : x ∈ (storeC p b w).getLast? := by
        rw [List.getLast?_eq_some_getLast hstne]
        exact hx
      exact cutAdj_above (store_last_above p b w x hx')
        (ret_head_above p w y (by
          rw [List.head?_append_of_ne_nil _ hrtne] at hy
          exact hy))⟩
  have h4 : List.IsChain CutAdj
      (readerC b ++ storeC p b w ++ (retC p w ++ loC p) ++ guideC) :=
    List.isChain_append.mpr ⟨h3, isChain_below _ guide_below, fun x hx y hy =>
      cutAdj_below
        (by
          rw [getLast?_append_some (getLast?_append_some hloL), Option.mem_def,
            Option.some.injEq] at hx
          rw [← hx]
          decide)
        (guide_below y (List.mem_of_mem_head? hy))⟩
  exact List.isChain_append.mpr ⟨h4, .singleton _, fun x hx y hy => by
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]
    exact cutAdj_below (guide_below x (mem_of_getLast?_append guideC_ne hx)) (by decide)⟩

theorem cover_rawStore (p : Parity) (b w : Bool) :
    Covers ((rawStorePieceL p b w).map cellL) (rawStoreB p b w) := by
  rw [rawStore_cells]
  exact ((covers_points _).append (covers_upF _ _ _ _)).append (covers_points _)

theorem cover_return (p : Parity) (w : Bool) : Covers (returnPoints p w) (rawReturnB p w) := by
  cases p
  · rw [returnPoints_even, even_pieces]
    exact ((covers_points _).append (covers_down 3 17 3 17)).append (covers_points _)
  · rw [returnPoints_odd, odd_pieces]
    exact ((covers_points _).append (covers_down 5 18 3 18)).append (covers_points _)

theorem cover_store (p : Parity) (b w : Bool) :
    Covers (storeC p b w) ((rawStoreB p b w).map (nsB (sourceStoreY w)) ++
      [((storeX p, sourceStoreY w, 2), (storeX p, sourceStoreY w, 2))]) := by
  refine covers_ins (sourceStoreY w) cellL (preS p w) (fun _ => []) _ (cover_rawStore p b w) ?_
  intro m _ d hd
  simp only [List.append_nil, preS] at hd
  split_ifs at hd
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact ⟨_, List.mem_singleton_self _, inBox_self _⟩
  · simp at hd

theorem cover_ret (p : Parity) (w : Bool) :
    Covers (retC p w) ((rawReturnB p w).map (nsB (sourceStoreY w)) ++
      [((if p = .odd then 5 else 3, sourceStoreY w, 3),
        (if p = .odd then 5 else 3, sourceStoreY w, 3))]) := by
  refine covers_ins (sourceStoreY w) (returnPoint p w) (fun _ => []) (postR p w) _ ?_ ?_
  · rw [finRange_returnPoint]
    exact cover_return p w
  · intro i _ d hd
    simp only [List.nil_append] at hd
    rw [(mem_postR hd).2]
    exact ⟨_, List.mem_singleton_self _, inBox_self _⟩

/-- **The unsheared station cells lie in the station boxes.** -/
theorem cover_cells (p : Parity) (b w : Bool) :
    Covers ((stationPieceL p b w).map cellL) (stBoxes p b w) := by
  rw [cells_eq]
  exact ((((covers_points _).append (cover_store p b w)).append
    ((cover_ret p w).append (covers_points _))).append cover_guide).append (covers_single _)

/-- **The station cells lie in the sheared station boxes.** -/
theorem ents_cover (p : Parity) (b w : Bool) :
    Covers ((ents p b w).map Ent.c) (shearBoxes (stBoxes p b w)) := by
  rw [ents_shear]
  exact covers_shear (isChain_step (chain_cells p b w)) (cover_cells p b w)

end Tile.Construction.Passes.Lift.Lift1StationShear



end

-- source: Tile.Construction.Passes.Fup.Cells
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Cells

open Tile.Construction.Passes.Lift.Lift1J (Pt P3)

open Tile.Geometry.Segments (Covers InReg BoxIn InBox region_of_covers)

open Tile.Construction.Passes.Lift.Lift1RouteJ (MoveR cellR annotateR_cells TR LoR WR HR eT eLo eW eH boxT boxLo boxW boxH coverT coverLo coverW coverH)

/-- The cells of the reset tail and its fork are covered by `boxT`. -/
theorem coverTR : Covers (TR.map cellR) boxT := by
  rw [← annotateR_cells (31, 1, 0) TR]
  exact coverT

/-- The cells of a segment (lower path and west chain) are covered by its boxes. -/
theorem coverSeg (east : Bool) : Covers ((LoR east ++ WR).map cellR) (boxLo east ++ boxW) := by
  rw [List.map_append, ← annotateR_cells (31, 8, 5) (LoR east), ← annotateR_cells (30, 8, 5) WR]
  exact (coverLo east).append coverW

/-- The cells of the head are covered by `boxH`. -/
theorem coverHR : Covers (HR.map cellR) boxH := by
  rw [← annotateR_cells (-1, 8, 5) HR]
  exact coverH

/-- **The reset tail and its fork** lie in `x ∈ [31, 32]`. -/
theorem TR_slab : ∀ q ∈ TR.map cellR, InReg 31 32 (-1) 25 (-1) 18 q :=
  region_of_covers coverTR (by decide +kernel)

/-- **A segment (lower path and west chain)** lies in `x ∈ [-1, 32]`. -/
theorem seg_slab (east : Bool) :
    ∀ q ∈ (LoR east ++ WR).map cellR, InReg (-1) 32 (-1) 25 (-1) 18 q :=
  region_of_covers (coverSeg east) (by cases east <;> decide +kernel)

/-- **The head** lies in `x ∈ [-3, 1]`. -/
theorem HR_slab : ∀ q ∈ HR.map cellR, InReg (-3) 1 (-1) 25 (-1) 18 q :=
  region_of_covers coverHR (by decide +kernel)

open Tile.Geometry.Shear (shP shear shearGo mem_shear sp_mem_shearGo getLast?_append_some)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned axisSegment_last polyline_last)

open Tile.Construction.Passes.Lift.PolylineShear (isChain_of_alignedB)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (headCorners lowerCorners)

/-- **Every corner of an aligned polyline is one of its cells.** -/
theorem corner_mem_polyline : ∀ xs : List Pt, List.IsChain Aligned xs → ∀ c ∈ xs,
    c ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs
  | [], _, c, hc => by simp at hc
  | [a], _, c, hc => by
    change c ∈ [a]
    exact hc
  | a :: b :: rest, h, c, hc => by
    obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
    have hb : b ∈ a :: Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b :=
      List.mem_of_getLast? (axisSegment_last a b hab)
    have hpl : Tile.Construction.Passes.Fan.StructuralGuide.polyline (b :: rest) =
        b :: (Tile.Construction.Passes.Fan.StructuralGuide.polyline (b :: rest)).drop 1 := by
      cases rest <;> rfl
    change c ∈ (a :: Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) ++
      (Tile.Construction.Passes.Fan.StructuralGuide.polyline (b :: rest)).drop 1
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_append_left _ (List.mem_cons.mpr (Or.inl rfl))
    · have ih := corner_mem_polyline (b :: rest) hr c hc
      rw [hpl] at ih
      rcases List.mem_cons.mp ih with rfl | ih
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ ih

/-- A corner of an aligned polyline, shifted, is a cell of the sheared polyline. -/
theorem shP_corner_mem {xs : List Pt} (h : List.IsChain Aligned xs) {c : Pt} (hc : c ∈ xs) :
    shP c ∈ shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline xs) :=
  mem_shear (corner_mem_polyline xs h c hc)

/-- The cells of the lower path: its sheared polyline. -/
theorem LoR_cells (first : Bool) :
    (LoR first).map cellR =
      shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline (lowerCorners 31 0 first)) := by
  rw [← annotateR_cells (31, 8, 5) (LoR first)]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.eLo_cells first

/-- A corner of the lower path, shifted, is a cell of the lower path. -/
theorem LoR_corner (first : Bool) {c : Pt} (hc : c ∈ lowerCorners 31 0 first) :
    shP c ∈ (LoR first).map cellR := by
  rw [LoR_cells]
  exact shP_corner_mem (isChain_of_alignedB (lowerCorners 31 0 first) (by cases first <;> decide))
    hc

/-- The first lower path starts at its first corner `(31,8,4)` (below the cut). -/
theorem LoR_start : ((31 : ℤ), (8 : ℤ), (4 : ℤ)) ∈ (LoR true).map cellR := by
  have h := LoR_corner true (c := ((31 : ℤ), (8 : ℤ), (4 : ℤ))) (by decide)
  have e : shP ((31 : ℤ), (8 : ℤ), (4 : ℤ)) = ((31 : ℤ), (8 : ℤ), (4 : ℤ)) := by decide
  rwa [e] at h

open Tile.Geometry.Segments (nodup_append_single apart_of_covers covers_single)

theorem cT_eq : Tile.Construction.Passes.Lift.Lift1RouteJ.cT = TR.map cellR :=
    annotateR_cells (31, 1, 0) TR

theorem cS_eq (f : Bool) : Tile.Construction.Passes.Lift.Lift1RouteJ.cS f =
    (LoR f ++ WR).map cellR := by
  show (Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (31, 8, 5) (LoR f) ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (30, 8, 5) WR).map
    Tile.Construction.Passes.Lift.Lift1RouteJ.EntR.c = _
  rw [List.map_append, annotateR_cells, annotateR_cells, List.map_append]

theorem cH_eq : Tile.Construction.Passes.Lift.Lift1RouteJ.cH = HR.map cellR ++
    [((-1 : ℤ), (18 : ℤ), (8 : ℤ))] := by
  show (Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (-1, 8, 5) HR ++
      [Tile.Construction.Passes.Lift.Lift1RouteJ.luE]).map
      Tile.Construction.Passes.Lift.Lift1RouteJ.EntR.c = _
  rw [List.map_append, annotateR_cells]
  rfl

/-- **The reset tail and the prefix exit `(31,8,4)` have no repeated cell.** -/
theorem TR_exit_nodup : (TR.map cellR ++ [((31 : ℤ), (8 : ℤ), (4 : ℤ))]).Nodup := by
  rw [← cT_eq]
  refine nodup_append_single Tile.Construction.Passes.Lift.Lift1RouteJ.geo.nT fun h => ?_
  refine (Tile.Construction.Passes.Lift.Lift1RouteJ.geo.T _ h).2.1 ?_
  rw [cS_eq, List.map_append]
  exact List.mem_append_left _ LoR_start

/-- **The head and the next LU cell `(-1,18,8)` have no repeated cell.** -/
theorem HR_lu_nodup : (HR.map cellR ++ [((-1 : ℤ), (18 : ℤ), (8 : ℤ))]).Nodup := by
  rw [← cH_eq]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.geo.nH

/-- **The head has no repeated cell.** -/
theorem HR_nodup : (HR.map cellR).Nodup :=
  (List.nodup_append.mp HR_lu_nodup).1

/-- **Segment cells are not reset-tail cells**: the segment boxes are apart from the tail boxes. -/
theorem seg_TR_apart (east : Bool) :
    ∀ c ∈ (LoR east ++ WR).map cellR, ∀ c' ∈ TR.map cellR, c ≠ c' := by
  intro c hc c' hc' he
  have h := apart_of_covers (coverSeg east) coverTR (vx := 0) (vy := 0) (vz := 0)
    (by cases east <;> decide +kernel) c hc c' hc'
  subst he
  exact h (by simp)

open Tile.Construction.Passes.Lift.Lift1J (Parity MoveL ents stationL)

open Tile.Construction.Passes.Lift.Lift1StationShear (cellL annotate_cells ents_cover stBoxes)

/-- The cells of a station are covered by its sheared boxes. -/
theorem coverSt (p : Parity) (b w : Bool) :
    Covers ((stationL p b w).map cellL) (Tile.Geometry.Shear.shearBoxes (stBoxes p b w)) := by
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)]
  exact ents_cover p b w

/-- **A station** lies in `x ∈ [-1, 31]`. -/
theorem station_slab (p : Parity) (b w : Bool) :
    ∀ q ∈ (stationL p b w).map cellL, InReg (-1) 31 (-1) 25 (-1) 18 q :=
  region_of_covers (coverSt p b w) (by cases p <;> cases b <;> cases w <;> decide +kernel)

open Tile.Construction.Passes.Lift.Lift1StationShear (ents_shear cells_eq rawStore_cells storeC termC)

open Tile.Geometry.Shear (nsP)

/-- **A station and its exit (`(31,1,1)` nonfinal, `(31,2,0)` final) have no repeated cell.** -/
theorem station_exit_nodup (p : Parity) (b w : Bool) {c : Pt}
    (hc : c = ((31 : ℤ), (1 : ℤ), (1 : ℤ)) ∨ c = ((31 : ℤ), (2 : ℤ), (0 : ℤ))) :
    ((stationL p b w).map cellL ++ [c]).Nodup := by
  have hF := Tile.Construction.Passes.Lift.Lift1J.allShapes p b w
  rw [← annotate_cells Tile.Construction.Passes.Lift.Lift1J.parentC (stationL p b w)]
  refine nodup_append_single hF.cells fun h => ?_
  obtain ⟨en, hen, he⟩ := List.mem_map.mp h
  obtain ⟨-, h1, h2, -⟩ := hF.off en hen
  rcases hc with rfl | rfl
  · exact h1 he
  · exact h2 he

open Tile.Geometry.Shear (crossDown crossUp Step bridge_up_cells bridge_down_cells isChain_step isChain_of_forall isChain_flatMap nsP_side map_finRange_val)

open Tile.Construction.Passes.Lift.Lift1StationShear (chain_cells cover_cells cover_ret cover_guide readerC loC guideC retC startC runC preS reader_below start_below term_above storeY_ge)

end Tile.Construction.Passes.Fup.Cells



end

-- source: Tile.Construction.Passes.Fup.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.Tables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Tables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

@[simp] theorem shiftEntry_cell (n : ℕ) (e : Entry) : (shiftEntry n e).cell = e.cell := (rfl)

@[simp] theorem shiftEntry_row (n : ℕ) (e : Entry) : (shiftEntry n e).row = e.row + n := (rfl)

/-- Placing a typed move by `entOf 0` keeps its cell. -/
theorem cells_entOf0 {α : Type} (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab)
    (L : List (Position 3 × PhysicalTile 3 α)) :
    (L.map (Tile.Construction.Passes.Fup.TypedTables.entOf 0 g)).map Entry.cell =
      L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, Tile.Construction.Passes.Fup.TypedTables.entOf,
    Entry.cell, Tile.Construction.Passes.Lift.Lift1J.P3, Int.add_zero]

/-- **The pass-0 station cells are the station's cells.** -/
theorem stationTable_cells0 (p b : Bool) :
    (stationTable 0 p b).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) b b).map
          Tile.Construction.Passes.Lift.Lift1StationShear.cellL := by
  cases p <;> cases b
  all_goals exact cells_entOf0 _ _

end Tile.Construction.Passes.Fup.Tables



end

-- source: Tile.Construction.Passes.Fup.RouteTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

/-- Placing a typed move by `entOf dx` and shifting back by `-dx` keeps its cell. -/
theorem cell_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (m) :
    Entry.cell (shiftX sx (Tile.Construction.Passes.Fup.TypedTables.entOf dx g m)) =
      Tile.Construction.Passes.Lift.Lift1J.P3 m.1 := by
  simp only [Tile.Construction.Passes.Fup.TypedTables.entOf, shiftX, Entry.cell,
    Tile.Construction.Passes.Lift.Lift1J.P3]
  congr 1
  omega

/-- The cells of a list of placed and shifted-back typed moves. -/
theorem cells_entOf {α : Type} (dx sx : ℤ) (hs : dx + sx = 0)
    (g : α → Tile.Construction.Passes.Fup.TemplateTables.FLab) (L : List _) :
    ((L.map (Tile.Construction.Passes.Fup.TypedTables.entOf dx g)).map (shiftX sx)).map
      Entry.cell = L.map (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  simp only [List.map_map]
  exact List.map_congr_left fun m _ => cell_entOf dx sx hs g m

/-- **The pass-0 prefix cells are the reset tail's cells.** -/
theorem prefixTable_cells0 (p : Bool) :
    (prefixTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf (-31) 31 (by decide) _ _
  · exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 segment cells are the segment piece's cells.** -/
theorem segTable_cells0 (p east : Bool) :
    (segTable 0 p east).map Entry.cell =
      (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR east ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p <;> cases east
  all_goals exact cells_entOf (-31) 31 (by decide) _ _

/-- **The pass-0 head cells are the head piece's cells.** -/
theorem headTable_cells0 (p : Bool) :
    (headTable 0 p).map Entry.cell = Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR := by
  cases p
  · exact cells_entOf 1 (-1) (by decide) _ _
  · exact cells_entOf 1 (-1) (by decide) _ _

end Tile.Construction.Passes.Fup.RouteTables



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- **The slot points do not depend on the side.** -/
theorem slotPts_side (side : Fin 4) (odd b bp : Bool) :
    slotPts side odd b bp = slotPts 0 odd b bp := by
  fin_cases side <;> cases odd <;> cases b <;> cases bp <;> decide +kernel

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline cover_polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_inBox polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

/-- Every station cell lies in one of its run boxes. -/
theorem cover_S (odd : Bool) (d : Bits) : Cover ((cbpLevel odd).S d) (segsS odd d) := by
  change Cover (slotPts 0 odd d.1 d.2.1) (cornerBoxes (stationCorners odd d.1 d.2.1))
  rw [slotPts_polyline]
  exact cover_polyline _

theorem last_polyline : cbpLst = polyline lastCorners := by
  rfl

theorem middle_polyline : cbpNL = polyline middleCorners := by
  rfl

theorem head_polyline : cbpFst = polyline headCorners := by
  rfl

theorem cover_Fst (odd : Bool) : Cover (cbpLevel odd).Fst segsFst := by
  change Cover cbpFst (cornerBoxes headCorners)
  rw [head_polyline]
  exact cover_polyline _

theorem cover_NL (odd : Bool) : Cover (cbpLevel odd).NL segsNL := by
  change Cover cbpNL (cornerBoxes middleCorners)
  rw [middle_polyline]
  exact cover_polyline _

theorem cover_Lst (odd : Bool) : Cover (cbpLevel odd).Lst segsLst := by
  change Cover cbpLst (cornerBoxes lastCorners)
  rw [last_polyline]
  exact cover_polyline _

theorem in_box_of_segment_box {a b q : Pt}
    (ha : InBox a) (hb : InBox b)
    (hq : Tile.Checker.SegmentBoxes.inBoxB
      (Tile.Checker.SegmentBoxes.segBox a b) q = true) : InBox q := by
  rcases ha with ⟨haxlo, haxhi, haylo, hayhi, hazlo, hazhi⟩
  rcases hb with ⟨hbxlo, hbxhi, hbylo, hbyhi, hbzlo, hbzhi⟩
  rcases (Tile.Checker.SegmentBoxes.inBoxB_iff _ _).mp hq with
    ⟨⟨⟨⟨⟨hxlo, hxhi⟩, hylo⟩, hyhi⟩, hzlo⟩, hzhi⟩
  change min a.1 b.1 ≤ q.1 at hxlo
  change q.1 ≤ max a.1 b.1 at hxhi
  change min a.2.1 b.2.1 ≤ q.2.1 at hylo
  change q.2.1 ≤ max a.2.1 b.2.1 at hyhi
  change min a.2.2 b.2.2 ≤ q.2.2 at hzlo
  change q.2.2 ≤ max a.2.2 b.2.2 at hzhi
  have hxmin : -3 ≤ min a.1 b.1 := le_min haxlo hbxlo
  have hxmax : max a.1 b.1 ≤ 32 := max_le haxhi hbxhi
  have hymin : -1 ≤ min a.2.1 b.2.1 := le_min haylo hbylo
  have hymax : max a.2.1 b.2.1 ≤ 25 := max_le hayhi hbyhi
  have hzmin : -44 ≤ min a.2.2 b.2.2 := le_min hazlo hbzlo
  have hzmax : max a.2.2 b.2.2 ≤ 18 := max_le hazhi hbzhi
  unfold InBox
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- A source corner chain bounded in InBox has every corner-segment box
bounded there too. Induction visits only the corner chain. -/
theorem in_box_of_corner_boxes :
    ∀ xs : List Pt, (∀ p ∈ xs, InBox p) →
      ∀ box ∈ Tile.Checker.SegmentBoxes.cornerBoxes xs,
        ∀ q, Tile.Checker.SegmentBoxes.inBoxB box q = true → InBox q
  | [], _, box, hbox, _, _ => by
      simp [Tile.Checker.SegmentBoxes.cornerBoxes] at hbox
  | [a], hall, box, hbox, q, hq => by
      simp only [Tile.Checker.SegmentBoxes.cornerBoxes,
        List.mem_singleton] at hbox
      subst box
      have ha : InBox a := hall a (by simp)
      exact in_box_of_segment_box ha ha hq
  | a :: b :: rest, hall, box, hbox, q, hq => by
      have ha : InBox a := hall a (by simp)
      have hb : InBox b := hall b (by simp)
      have htail : ∀ p ∈ b :: rest, InBox p := by
        intro p hp
        exact hall p (List.mem_cons.mpr (Or.inr hp))
      simp only [Tile.Checker.SegmentBoxes.cornerBoxes,
        List.mem_cons] at hbox
      rcases hbox with rfl | hother
      · exact in_box_of_segment_box ha hb hq
      · exact in_box_of_corner_boxes (b :: rest) htail box hother q hq

/-- Points in a ground corridor stay below its coordinate ceilings. -/
theorem poly_from_ground_profile :
    ∀ (corners : List Pt) (start : Pt),
      (start.1 ≤ 2 ∧ start.2.1 ≤ 3 ∧ start.2.2 = 0) →
      (∀ c ∈ corners, c.1 ≤ 2 ∧ c.2.1 ≤ 3 ∧ c.2.2 = 0) →
      ∀ (q : Pt), q ∈ polyFrom start corners →
        q.1 ≤ 2 ∧ q.2.1 ≤ 3 ∧ q.2.2 = 0 := by
  intro corners
  induction corners with
  | nil =>
      intro start hs hc q hq
      simp only [polyFrom, List.not_mem_nil] at hq
  | cons next rest ih =>
      intro start hs hc q hq
      have hn : next.1 ≤ 2 ∧ next.2.1 ≤ 3 ∧ next.2.2 = 0 :=
        hc next (by simp)
      have ht : ∀ c ∈ rest, c.1 ≤ 2 ∧ c.2.1 ≤ 3 ∧ c.2.2 = 0 := by
        intro c hm
        exact hc c (by simp [hm])
      change q ∈ axisSegment start next ++ polyFrom next rest at hq
      rcases List.mem_append.mp hq with hseg | htail
      · have hbox := axisSegment_inBox start next q hseg
        have hxmax : max start.1 next.1 ≤ 2 := max_le hs.1 hn.1
        have hymax : max start.2.1 next.2.1 ≤ 3 :=
          max_le hs.2.1 hn.2.1
        have hzmin : min start.2.2 next.2.2 = 0 := by
          simp [hs.2.2, hn.2.2]
        have hzmax : max start.2.2 next.2.2 = 0 := by
          simp [hs.2.2, hn.2.2]
        simp only [Tile.Geometry.Segments.InBox, hzmin, hzmax] at hbox
        omega
      · exact ih next hn ht q htail

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- **The installed CBP level is its corner geometry.** -/
theorem cbpGeom_eq (odd : Bool) : cbpGeom odd = cbpLevel odd := by
  unfold cbpGeom cbpLevel
  rw [Boxes.last_polyline, Boxes.middle_polyline, Boxes.head_polyline]
  congr 1
  funext d
  exact (Boxes.slotPts_polyline odd d.1 d.2.1).symm

theorem cbpGeom_dom (odd : Bool) : (cbpGeom odd).dom = cbpDom := rfl

theorem cbpLevel_dom (odd : Bool) : (cbpLevel odd).dom = cbpDom := by
  rw [← cbpGeom_eq]
  exact cbpGeom_dom odd

/-- `disjB` from a cell-pair fact (`disjB` keeps the pairs at offset `v`). -/
theorem _root_.Tile.Construction.Passes.Cbp.GridNodup.disjB_of_forall {A B : List Pt} {v : Pt}
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ b + v) : disjB A B v = true := by
  unfold disjB
  simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq]
  intro a ha b hb
  exact h a ha.1 b hb.1

/-- Separation of covered components implies the windowed grid separation. -/
theorem Boxes.disjB_of_covers {A B : List Pt}
    {S T : List Tile.Checker.SegmentBoxes.Box} {v : Pt}
    (hA : Tile.Checker.SegmentBoxes.Cover A S)
    (hB : Tile.Checker.SegmentBoxes.Cover B T)
    (h : Tile.Checker.SegmentBoxes.apartAllB S T v = true) : disjB A B v = true :=
  disjB_of_forall fun _ ha _ hb =>
    Tile.Checker.SegmentBoxes.ne_shift_of_covers hA hB h ha hb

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

theorem cbp_same_false_0 : pairSameAt (cbpGeom false) (cbpGeom true) 0 writeRead (false, false, 0) =
    true := by ((
                   (
                       simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                           pairRight,
                         pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                             Bool.or_eq_true,
                         decide_eq_true_eq, cbpLevel_dom, cbpDom]
                       repeat' apply And.intro
                       all_goals first
                         | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                         | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                         | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                         | with_reducible exact Boxes.nodup_S _ _
                         | with_reducible exact Boxes.nodup_Fst _
                         | with_reducible exact Boxes.nodup_NL _
                         | with_reducible exact Boxes.nodup_Lst _
                         | with_reducible exact Boxes.boxB_S _ _
                         | with_reducible exact Boxes.boxB_Fst _
                         | with_reducible exact Boxes.boxB_NL _
                         | with_reducible exact Boxes.boxB_Lst _
                         | (left; decide +kernel)
                         | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                              first
                                  | with_reducible exact Boxes.cover_S _ _
                                  | with_reducible exact Boxes.cover_Fst _
                                  | with_reducible exact Boxes.cover_NL _
                                  | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_same_false_1 : pairSameAt (cbpGeom false) (cbpGeom true) 0 writeRead (false, true, 0) =
    true := by ((
                   (
                       simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                           pairRight,
                         pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                             Bool.or_eq_true,
                         decide_eq_true_eq, cbpLevel_dom, cbpDom]
                       repeat' apply And.intro
                       all_goals first
                         | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                         | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                         | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                         | with_reducible exact Boxes.nodup_S _ _
                         | with_reducible exact Boxes.nodup_Fst _
                         | with_reducible exact Boxes.nodup_NL _
                         | with_reducible exact Boxes.nodup_Lst _
                         | with_reducible exact Boxes.boxB_S _ _
                         | with_reducible exact Boxes.boxB_Fst _
                         | with_reducible exact Boxes.boxB_NL _
                         | with_reducible exact Boxes.boxB_Lst _
                         | (left; decide +kernel)
                         | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                              first
                                  | with_reducible exact Boxes.cover_S _ _
                                  | with_reducible exact Boxes.cover_Fst _
                                  | with_reducible exact Boxes.cover_NL _
                                  | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_same_false_2 : pairSameAt (cbpGeom false) (cbpGeom true) 0 writeRead (true, false, 0) =
    true := by ((
                   (
                       simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                           pairRight,
                         pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                             Bool.or_eq_true,
                         decide_eq_true_eq, cbpLevel_dom, cbpDom]
                       repeat' apply And.intro
                       all_goals first
                         | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                         | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                         | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                         | with_reducible exact Boxes.nodup_S _ _
                         | with_reducible exact Boxes.nodup_Fst _
                         | with_reducible exact Boxes.nodup_NL _
                         | with_reducible exact Boxes.nodup_Lst _
                         | with_reducible exact Boxes.boxB_S _ _
                         | with_reducible exact Boxes.boxB_Fst _
                         | with_reducible exact Boxes.boxB_NL _
                         | with_reducible exact Boxes.boxB_Lst _
                         | (left; decide +kernel)
                         | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                              first
                                  | with_reducible exact Boxes.cover_S _ _
                                  | with_reducible exact Boxes.cover_Fst _
                                  | with_reducible exact Boxes.cover_NL _
                                  | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_same_false_3 : pairSameAt (cbpGeom false) (cbpGeom true) 0 writeRead (true, true, 0) =
    true := by ((
                   (
                       simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                           pairRight,
                         pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                             Bool.or_eq_true,
                         decide_eq_true_eq, cbpLevel_dom, cbpDom]
                       repeat' apply And.intro
                       all_goals first
                         | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                         | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                         | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                         | with_reducible exact Boxes.nodup_S _ _
                         | with_reducible exact Boxes.nodup_Fst _
                         | with_reducible exact Boxes.nodup_NL _
                         | with_reducible exact Boxes.nodup_Lst _
                         | with_reducible exact Boxes.boxB_S _ _
                         | with_reducible exact Boxes.boxB_Fst _
                         | with_reducible exact Boxes.boxB_NL _
                         | with_reducible exact Boxes.boxB_Lst _
                         | (left; decide +kernel)
                         | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                              first
                                  | with_reducible exact Boxes.cover_S _ _
                                  | with_reducible exact Boxes.cover_Fst _
                                  | with_reducible exact Boxes.cover_NL _
                                  | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_rest_false : pairSameRest (cbpGeom false) (cbpGeom true) 0 = true := by ((
                                                                                        (
                                                                                            simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                                                                                pairRight,
                                                                                              pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                                                                  Bool.or_eq_true,
                                                                                              decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                                                                            repeat' apply And.intro
                                                                                            all_goals first
                                                                                              | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                                                                              | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                                                                              | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                          first
                                                                                                              | with_reducible exact Boxes.cover_S _ _
                                                                                                              | with_reducible exact Boxes.cover_Fst _
                                                                                                              | with_reducible exact Boxes.cover_NL _
                                                                                                              | with_reducible exact Boxes.cover_Lst _)))
                                                                                                  (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                          first
                                                                                                              | with_reducible exact Boxes.cover_S _ _
                                                                                                              | with_reducible exact Boxes.cover_Fst _
                                                                                                              | with_reducible exact Boxes.cover_NL _
                                                                                                              | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                                                                              | with_reducible exact Boxes.nodup_S _ _
                                                                                              | with_reducible exact Boxes.nodup_Fst _
                                                                                              | with_reducible exact Boxes.nodup_NL _
                                                                                              | with_reducible exact Boxes.nodup_Lst _
                                                                                              | with_reducible exact Boxes.boxB_S _ _
                                                                                              | with_reducible exact Boxes.boxB_Fst _
                                                                                              | with_reducible exact Boxes.boxB_NL _
                                                                                              | with_reducible exact Boxes.boxB_Lst _
                                                                                              | (left; decide +kernel)
                                                                                              | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                   first
                                                                                                       | with_reducible exact Boxes.cover_S _ _
                                                                                                       | with_reducible exact Boxes.cover_Fst _
                                                                                                       | with_reducible exact Boxes.cover_NL _
                                                                                                       | with_reducible exact Boxes.cover_Lst _)))
                                                                                                  (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                          first
                                                                                                              | with_reducible exact Boxes.cover_S _ _
                                                                                                              | with_reducible exact Boxes.cover_Fst _
                                                                                                              | with_reducible exact Boxes.cover_NL _
                                                                                                              | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_right_false : pairRight (cbpGeom false) (cbpGeom true) 0 = true := by ((
                                                                                      (
                                                                                          simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                                                                              pairRight,
                                                                                            pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                                                                Bool.or_eq_true,
                                                                                            decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                                                                          repeat' apply And.intro
                                                                                          all_goals first
                                                                                            | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                                                                            | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                                                                            | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                        first
                                                                                                            | with_reducible exact Boxes.cover_S _ _
                                                                                                            | with_reducible exact Boxes.cover_Fst _
                                                                                                            | with_reducible exact Boxes.cover_NL _
                                                                                                            | with_reducible exact Boxes.cover_Lst _)))
                                                                                                (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                        first
                                                                                                            | with_reducible exact Boxes.cover_S _ _
                                                                                                            | with_reducible exact Boxes.cover_Fst _
                                                                                                            | with_reducible exact Boxes.cover_NL _
                                                                                                            | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                                                                            | with_reducible exact Boxes.nodup_S _ _
                                                                                            | with_reducible exact Boxes.nodup_Fst _
                                                                                            | with_reducible exact Boxes.nodup_NL _
                                                                                            | with_reducible exact Boxes.nodup_Lst _
                                                                                            | with_reducible exact Boxes.boxB_S _ _
                                                                                            | with_reducible exact Boxes.boxB_Fst _
                                                                                            | with_reducible exact Boxes.boxB_NL _
                                                                                            | with_reducible exact Boxes.boxB_Lst _
                                                                                            | (left; decide +kernel)
                                                                                            | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                 first
                                                                                                     | with_reducible exact Boxes.cover_S _ _
                                                                                                     | with_reducible exact Boxes.cover_Fst _
                                                                                                     | with_reducible exact Boxes.cover_NL _
                                                                                                     | with_reducible exact Boxes.cover_Lst _)))
                                                                                                (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                        first
                                                                                                            | with_reducible exact Boxes.cover_S _ _
                                                                                                            | with_reducible exact Boxes.cover_Fst _
                                                                                                            | with_reducible exact Boxes.cover_NL _
                                                                                                            | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_left_false : pairLeft (cbpGeom false) (cbpGeom true) 0 = true := by ((
                                                                                    (
                                                                                        simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                                                                            pairRight,
                                                                                          pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                                                              Bool.or_eq_true,
                                                                                          decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                                                                        repeat' apply And.intro
                                                                                        all_goals first
                                                                                          | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                                                                          | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                                                                          | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                      first
                                                                                                          | with_reducible exact Boxes.cover_S _ _
                                                                                                          | with_reducible exact Boxes.cover_Fst _
                                                                                                          | with_reducible exact Boxes.cover_NL _
                                                                                                          | with_reducible exact Boxes.cover_Lst _)))
                                                                                              (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                      first
                                                                                                          | with_reducible exact Boxes.cover_S _ _
                                                                                                          | with_reducible exact Boxes.cover_Fst _
                                                                                                          | with_reducible exact Boxes.cover_NL _
                                                                                                          | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                                                                          | with_reducible exact Boxes.nodup_S _ _
                                                                                          | with_reducible exact Boxes.nodup_Fst _
                                                                                          | with_reducible exact Boxes.nodup_NL _
                                                                                          | with_reducible exact Boxes.nodup_Lst _
                                                                                          | with_reducible exact Boxes.boxB_S _ _
                                                                                          | with_reducible exact Boxes.boxB_Fst _
                                                                                          | with_reducible exact Boxes.boxB_NL _
                                                                                          | with_reducible exact Boxes.boxB_Lst _
                                                                                          | (left; decide +kernel)
                                                                                          | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                               first
                                                                                                   | with_reducible exact Boxes.cover_S _ _
                                                                                                   | with_reducible exact Boxes.cover_Fst _
                                                                                                   | with_reducible exact Boxes.cover_NL _
                                                                                                   | with_reducible exact Boxes.cover_Lst _)))
                                                                                              (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                      first
                                                                                                          | with_reducible exact Boxes.cover_S _ _
                                                                                                          | with_reducible exact Boxes.cover_Fst _
                                                                                                          | with_reducible exact Boxes.cover_NL _
                                                                                                          | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_geom_ok_false : pairOK (cbpGeom false) (cbpGeom true) 0 writeRead = true := by
  refine pairOK_of_parts (fun d hd => ?_) cbp_rest_false cbp_right_false cbp_left_false
  simp only [cbpGeom_dom, cbpDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact cbp_same_false_0
  · exact cbp_same_false_1
  · exact cbp_same_false_2
  · exact cbp_same_false_3

theorem cbp_same_true_0 : pairSameAt (cbpGeom true) (cbpGeom false) 0 writeRead (false, false, 0) =
    true := by ((
                   (
                       simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                           pairRight,
                         pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                             Bool.or_eq_true,
                         decide_eq_true_eq, cbpLevel_dom, cbpDom]
                       repeat' apply And.intro
                       all_goals first
                         | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                         | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                         | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                         | with_reducible exact Boxes.nodup_S _ _
                         | with_reducible exact Boxes.nodup_Fst _
                         | with_reducible exact Boxes.nodup_NL _
                         | with_reducible exact Boxes.nodup_Lst _
                         | with_reducible exact Boxes.boxB_S _ _
                         | with_reducible exact Boxes.boxB_Fst _
                         | with_reducible exact Boxes.boxB_NL _
                         | with_reducible exact Boxes.boxB_Lst _
                         | (left; decide +kernel)
                         | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                              first
                                  | with_reducible exact Boxes.cover_S _ _
                                  | with_reducible exact Boxes.cover_Fst _
                                  | with_reducible exact Boxes.cover_NL _
                                  | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_same_true_1 : pairSameAt (cbpGeom true) (cbpGeom false) 0 writeRead (false, true, 0) =
    true := by ((
                   (
                       simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                           pairRight,
                         pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                             Bool.or_eq_true,
                         decide_eq_true_eq, cbpLevel_dom, cbpDom]
                       repeat' apply And.intro
                       all_goals first
                         | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                         | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                         | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                         | with_reducible exact Boxes.nodup_S _ _
                         | with_reducible exact Boxes.nodup_Fst _
                         | with_reducible exact Boxes.nodup_NL _
                         | with_reducible exact Boxes.nodup_Lst _
                         | with_reducible exact Boxes.boxB_S _ _
                         | with_reducible exact Boxes.boxB_Fst _
                         | with_reducible exact Boxes.boxB_NL _
                         | with_reducible exact Boxes.boxB_Lst _
                         | (left; decide +kernel)
                         | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                              first
                                  | with_reducible exact Boxes.cover_S _ _
                                  | with_reducible exact Boxes.cover_Fst _
                                  | with_reducible exact Boxes.cover_NL _
                                  | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_same_true_2 : pairSameAt (cbpGeom true) (cbpGeom false) 0 writeRead (true, false, 0) =
    true := by ((
                   (
                       simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                           pairRight,
                         pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                             Bool.or_eq_true,
                         decide_eq_true_eq, cbpLevel_dom, cbpDom]
                       repeat' apply And.intro
                       all_goals first
                         | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                         | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                         | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                         | with_reducible exact Boxes.nodup_S _ _
                         | with_reducible exact Boxes.nodup_Fst _
                         | with_reducible exact Boxes.nodup_NL _
                         | with_reducible exact Boxes.nodup_Lst _
                         | with_reducible exact Boxes.boxB_S _ _
                         | with_reducible exact Boxes.boxB_Fst _
                         | with_reducible exact Boxes.boxB_NL _
                         | with_reducible exact Boxes.boxB_Lst _
                         | (left; decide +kernel)
                         | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                              first
                                  | with_reducible exact Boxes.cover_S _ _
                                  | with_reducible exact Boxes.cover_Fst _
                                  | with_reducible exact Boxes.cover_NL _
                                  | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_same_true_3 : pairSameAt (cbpGeom true) (cbpGeom false) 0 writeRead (true, true, 0) =
    true := by ((
                   (
                       simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                           pairRight,
                         pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                             Bool.or_eq_true,
                         decide_eq_true_eq, cbpLevel_dom, cbpDom]
                       repeat' apply And.intro
                       all_goals first
                         | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                         | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                         | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                         | with_reducible exact Boxes.nodup_S _ _
                         | with_reducible exact Boxes.nodup_Fst _
                         | with_reducible exact Boxes.nodup_NL _
                         | with_reducible exact Boxes.nodup_Lst _
                         | with_reducible exact Boxes.boxB_S _ _
                         | with_reducible exact Boxes.boxB_Fst _
                         | with_reducible exact Boxes.boxB_NL _
                         | with_reducible exact Boxes.boxB_Lst _
                         | (left; decide +kernel)
                         | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                              first
                                  | with_reducible exact Boxes.cover_S _ _
                                  | with_reducible exact Boxes.cover_Fst _
                                  | with_reducible exact Boxes.cover_NL _
                                  | with_reducible exact Boxes.cover_Lst _)))
                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                     first
                                         | with_reducible exact Boxes.cover_S _ _
                                         | with_reducible exact Boxes.cover_Fst _
                                         | with_reducible exact Boxes.cover_NL _
                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_rest_true : pairSameRest (cbpGeom true) (cbpGeom false) 0 = true := by ((
                                                                                       (
                                                                                           simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                                                                               pairRight,
                                                                                             pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                                                                 Bool.or_eq_true,
                                                                                             decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                                                                           repeat' apply And.intro
                                                                                           all_goals first
                                                                                             | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                                                                             | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                                                                             | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                         first
                                                                                                             | with_reducible exact Boxes.cover_S _ _
                                                                                                             | with_reducible exact Boxes.cover_Fst _
                                                                                                             | with_reducible exact Boxes.cover_NL _
                                                                                                             | with_reducible exact Boxes.cover_Lst _)))
                                                                                                 (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                         first
                                                                                                             | with_reducible exact Boxes.cover_S _ _
                                                                                                             | with_reducible exact Boxes.cover_Fst _
                                                                                                             | with_reducible exact Boxes.cover_NL _
                                                                                                             | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                                                                             | with_reducible exact Boxes.nodup_S _ _
                                                                                             | with_reducible exact Boxes.nodup_Fst _
                                                                                             | with_reducible exact Boxes.nodup_NL _
                                                                                             | with_reducible exact Boxes.nodup_Lst _
                                                                                             | with_reducible exact Boxes.boxB_S _ _
                                                                                             | with_reducible exact Boxes.boxB_Fst _
                                                                                             | with_reducible exact Boxes.boxB_NL _
                                                                                             | with_reducible exact Boxes.boxB_Lst _
                                                                                             | (left; decide +kernel)
                                                                                             | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                  first
                                                                                                      | with_reducible exact Boxes.cover_S _ _
                                                                                                      | with_reducible exact Boxes.cover_Fst _
                                                                                                      | with_reducible exact Boxes.cover_NL _
                                                                                                      | with_reducible exact Boxes.cover_Lst _)))
                                                                                                 (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                         first
                                                                                                             | with_reducible exact Boxes.cover_S _ _
                                                                                                             | with_reducible exact Boxes.cover_Fst _
                                                                                                             | with_reducible exact Boxes.cover_NL _
                                                                                                             | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_right_true : pairRight (cbpGeom true) (cbpGeom false) 0 = true := by ((
                                                                                     (
                                                                                         simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                                                                             pairRight,
                                                                                           pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                                                               Bool.or_eq_true,
                                                                                           decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                                                                         repeat' apply And.intro
                                                                                         all_goals first
                                                                                           | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                                                                           | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                                                                           | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                       first
                                                                                                           | with_reducible exact Boxes.cover_S _ _
                                                                                                           | with_reducible exact Boxes.cover_Fst _
                                                                                                           | with_reducible exact Boxes.cover_NL _
                                                                                                           | with_reducible exact Boxes.cover_Lst _)))
                                                                                               (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                       first
                                                                                                           | with_reducible exact Boxes.cover_S _ _
                                                                                                           | with_reducible exact Boxes.cover_Fst _
                                                                                                           | with_reducible exact Boxes.cover_NL _
                                                                                                           | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                                                                           | with_reducible exact Boxes.nodup_S _ _
                                                                                           | with_reducible exact Boxes.nodup_Fst _
                                                                                           | with_reducible exact Boxes.nodup_NL _
                                                                                           | with_reducible exact Boxes.nodup_Lst _
                                                                                           | with_reducible exact Boxes.boxB_S _ _
                                                                                           | with_reducible exact Boxes.boxB_Fst _
                                                                                           | with_reducible exact Boxes.boxB_NL _
                                                                                           | with_reducible exact Boxes.boxB_Lst _
                                                                                           | (left; decide +kernel)
                                                                                           | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                first
                                                                                                    | with_reducible exact Boxes.cover_S _ _
                                                                                                    | with_reducible exact Boxes.cover_Fst _
                                                                                                    | with_reducible exact Boxes.cover_NL _
                                                                                                    | with_reducible exact Boxes.cover_Lst _)))
                                                                                               (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                       first
                                                                                                           | with_reducible exact Boxes.cover_S _ _
                                                                                                           | with_reducible exact Boxes.cover_Fst _
                                                                                                           | with_reducible exact Boxes.cover_NL _
                                                                                                           | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_left_true : pairLeft (cbpGeom true) (cbpGeom false) 0 = true := by ((
                                                                                   (
                                                                                       simp only [LevelData.okBase, LevelData.okOwn, LevelData.okCross, pairSameAt, pairSameRest,
                                                                                           pairRight,
                                                                                         pairLeft, cbpGeom_eq, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
                                                                                             Bool.or_eq_true,
                                                                                         decide_eq_true_eq, cbpLevel_dom, cbpDom]
                                                                                       repeat' apply And.intro
                                                                                       all_goals first
                                                                                         | with_reducible exact Boxes.station_disjoint_positive _ _ _ _ _
                                                                                         | with_reducible exact Boxes.station_disjoint_negative _ _ _ _ _
                                                                                         | with_reducible exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                     first
                                                                                                         | with_reducible exact Boxes.cover_S _ _
                                                                                                         | with_reducible exact Boxes.cover_Fst _
                                                                                                         | with_reducible exact Boxes.cover_NL _
                                                                                                         | with_reducible exact Boxes.cover_Lst _)))
                                                                                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                     first
                                                                                                         | with_reducible exact Boxes.cover_S _ _
                                                                                                         | with_reducible exact Boxes.cover_Fst _
                                                                                                         | with_reducible exact Boxes.cover_NL _
                                                                                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))
                                                                                         | with_reducible exact Boxes.nodup_S _ _
                                                                                         | with_reducible exact Boxes.nodup_Fst _
                                                                                         | with_reducible exact Boxes.nodup_NL _
                                                                                         | with_reducible exact Boxes.nodup_Lst _
                                                                                         | with_reducible exact Boxes.boxB_S _ _
                                                                                         | with_reducible exact Boxes.boxB_Fst _
                                                                                         | with_reducible exact Boxes.boxB_NL _
                                                                                         | with_reducible exact Boxes.boxB_Lst _
                                                                                         | (left; decide +kernel)
                                                                                         | (right; exact (Boxes.disjB_of_covers (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                              first
                                                                                                  | with_reducible exact Boxes.cover_S _ _
                                                                                                  | with_reducible exact Boxes.cover_Fst _
                                                                                                  | with_reducible exact Boxes.cover_NL _
                                                                                                  | with_reducible exact Boxes.cover_Lst _)))
                                                                                             (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Cbp Tile.Construction.Passes.Cbp.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Out.OutgoingSource in (
                                                                                                     first
                                                                                                         | with_reducible exact Boxes.cover_S _ _
                                                                                                         | with_reducible exact Boxes.cover_Fst _
                                                                                                         | with_reducible exact Boxes.cover_NL _
                                                                                                         | with_reducible exact Boxes.cover_Lst _))) (by decide +kernel))))))

theorem cbp_geom_ok_true : pairOK (cbpGeom true) (cbpGeom false) 0 writeRead = true := by
  refine pairOK_of_parts (fun d hd => ?_) cbp_rest_true cbp_right_true cbp_left_true
  simp only [cbpGeom_dom, cbpDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact cbp_same_true_0
  · exact cbp_same_true_1
  · exact cbp_same_true_2
  · exact cbp_same_true_3

theorem cbp_cbp_ok_false : pairOK (cbpLevel false) (cbpLevel true) 0 writeRead = true := by
  rw [← cbpGeom_eq, ← cbpGeom_eq]
  exact cbp_geom_ok_false

theorem cbp_cbp_ok_true : pairOK (cbpLevel true) (cbpLevel false) 0 writeRead = true := by
  rw [← cbpGeom_eq, ← cbpGeom_eq]
  exact cbp_geom_ok_true

theorem cbp_cbp_ok (odd : Bool) : pairOK (cbpLevel odd) (cbpLevel (!odd)) 0 writeRead = true := by
  cases odd
  · exact cbp_cbp_ok_false
  · exact cbp_cbp_ok_true

end Tile.Construction.Passes.Cbp.Level



end

-- source: Tile.Construction.Passes.Fup.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt cbpLevel writeRead)

/-- A row shift does not move the cells of a table. -/
theorem entryPts_shiftEntries (n : ℕ) (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    entryPts (Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries n t) = entryPts t := by
  simp only [entryPts, Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries, List.map_map]
  rfl

/-- Nor does it after a column shift. -/
theorem entryPts_shiftX_shiftEntries (dx : ℤ) (n : ℕ)
    (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    entryPts ((Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries n t).map
      (Tile.Construction.Passes.Fup.RouteTables.shiftX dx)) =
      entryPts (t.map (Tile.Construction.Passes.Fup.RouteTables.shiftX dx)) := by
  simp only [entryPts, Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries, List.map_map]
  rfl

theorem stationPts_eq (j : Fin 9) (p b : Bool) :
    entryPts (Tile.Construction.Passes.Fup.Tables.stationTable j p b) = stationPts0 p b := by
  unfold stationPts0
  fin_cases j <;> cases p <;> cases b <;>
    first | exact entryPts_shiftEntries _ _ | rfl

theorem prefixPts_eq (j : Fin 9) (p : Bool) :
    entryPts (Tile.Construction.Passes.Fup.RouteTables.prefixTable j p) = prefixPts0 p := by
  unfold prefixPts0 Tile.Construction.Passes.Fup.RouteTables.prefixTable
  fin_cases j <;> cases p <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

theorem segPts_eq (j : Fin 9) (p east : Bool) :
    entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable j p east) = segPts0 p east := by
  unfold segPts0 Tile.Construction.Passes.Fup.RouteTables.segTable
  fin_cases j <;> cases p <;> cases east <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

theorem headPts_eq (j : Fin 9) (p : Bool) :
    entryPts (Tile.Construction.Passes.Fup.RouteTables.headTable j p) = headPts0 p := by
  unfold headPts0 Tile.Construction.Passes.Fup.RouteTables.headTable
  fin_cases j <;> cases p <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

/-- **Every FUP pass is the pass-`0` level.** -/
theorem fupLevel_eq (j : Fin 9) (p : Bool) : fupLevel j p = fupLevel 0 p := by
  simp only [fupLevel, stationPts_eq, prefixPts_eq, segPts_eq, headPts_eq]

section Covers

open Tile.Geometry.Segments (Covers InReg BoxesShiftApart apart_of_covers)

/-- The cells of a FUP entry table are the entries' cells. -/
theorem entryPts_eq (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    entryPts t = t.map Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell := by
  unfold entryPts
  refine List.map_congr_left fun e _ => ?_
  simp [toPt, Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry]

/-- `disjB` from apart boxes. -/
theorem disjB_of_covers {A B : List Pt} {SA SB : List (Pt × Pt)} {v : Pt} (hA : Covers A SA)
    (hB : Covers B SB) (h : BoxesShiftApart SA SB v.1 v.2.1 v.2.2) : disjB A B v = true := by
  refine disjB_of_forall fun a ha b hb hab => apart_of_covers hA hB h a ha b hb ?_
  rw [hab]
  obtain ⟨x, y, z⟩ := b
  obtain ⟨u, t, r⟩ := v
  simp

/-- `boxB` from a region inside the box. -/
theorem boxB_of_reg {A : List Pt} {x0 x1 y0 y1 z0 z1 : ℤ} (h : ∀ q ∈ A, InReg x0 x1 y0 y1 z0 z1 q)
    (hx : -3 ≤ x0 ∧ x1 ≤ 32) (hy : -1 ≤ y0 ∧ y1 ≤ 25) (hz : -44 ≤ z0 ∧ z1 ≤ 18) :
    boxB A = true := by
  unfold boxB
  rw [List.all_eq_true]
  intro q hq
  have hq' := h q hq
  simp only [InReg] at hq'
  have hb : InBox q := by
    unfold InBox
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  simpa using hb

/-- The pass-`0` level in piece cells. -/
theorem fupLevel_zero (p : Bool) : fupLevel 0 p =
    { dom := fupDom
      S := fun d => (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) d.1
                      d.1).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL
      Lst := Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            Tile.Construction.Passes.Lift.Lift1RouteJ.cellR
      NL := (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR
      Fst := Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR } := by
  simp only [fupLevel, entryPts_eq, Tile.Construction.Passes.Fup.Tables.stationTable_cells0,
    Tile.Construction.Passes.Fup.RouteTables.prefixTable_cells0,
        Tile.Construction.Passes.Fup.RouteTables.segTable_cells0,
    Tile.Construction.Passes.Fup.RouteTables.headTable_cells0]

theorem covLst : Covers (Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
    (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR)
    (Tile.Construction.Passes.Lift.Lift1RouteJ.boxT ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.boxLo true ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.boxW)) :=
  Tile.Construction.Passes.Fup.Cells.coverTR.append (Tile.Construction.Passes.Fup.Cells.coverSeg
      true)

theorem nodupLst : (Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
    (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_append.mp
      Tile.Construction.Passes.Fup.Cells.TR_exit_nodup).1, ?_, ?_⟩
  · rw [← Tile.Construction.Passes.Fup.Cells.cS_eq]
    exact Tile.Construction.Passes.Lift.Lift1RouteJ.geo.nS true
  · intro a ha b hb hab
    exact Tile.Construction.Passes.Fup.Cells.seg_TR_apart true b hb a ha hab.symm

theorem nodupNL :
    ((Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR).Nodup := by
  rw [← Tile.Construction.Passes.Fup.Cells.cS_eq]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.geo.nS false

theorem nodupS (q : Tile.Construction.Passes.Lift.Lift1J.Parity) (b : Bool) :
    ((Tile.Construction.Passes.Lift.Lift1J.stationL q b b).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL).Nodup :=
  (List.nodup_append.mp (Tile.Construction.Passes.Fup.Cells.station_exit_nodup q b b
      (c := (31, 1, 1))
    (Or.inl rfl))).1

theorem boxLst : boxB (Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
    (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR) = true := by
  rw [boxB, List.all_append, Bool.and_eq_true]
  exact ⟨boxB_of_reg Tile.Construction.Passes.Fup.Cells.TR_slab (by decide) (by decide) (by decide),
    boxB_of_reg (Tile.Construction.Passes.Fup.Cells.seg_slab true) (by decide) (by decide)
        (by decide)⟩

theorem boxNL :
    boxB ((Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR) = true :=
  boxB_of_reg (Tile.Construction.Passes.Fup.Cells.seg_slab false) (by decide) (by decide)
      (by decide)

theorem boxF : boxB (Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
    Tile.Construction.Passes.Lift.Lift1RouteJ.cellR) = true :=
  boxB_of_reg Tile.Construction.Passes.Fup.Cells.HR_slab (by decide) (by decide) (by decide)

theorem boxS (q : Tile.Construction.Passes.Lift.Lift1J.Parity) (b : Bool) :
    boxB ((Tile.Construction.Passes.Lift.Lift1J.stationL q b b).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL) = true :=
  boxB_of_reg (Tile.Construction.Passes.Fup.Cells.station_slab q b b) (by decide) (by decide)
      (by decide)

end Covers

theorem fupLevel_ok_0_false : (fupLevel 0 false).ok = true := by
  rw [fupLevel_zero]
  simp only [LevelData.ok, fupDom, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  repeat' apply And.intro
  all_goals ((
                first
                    | with_reducible exact boxLst | with_reducible exact boxNL | with_reducible exact boxF
                    | with_reducible exact boxS _ _
                    | with_reducible exact nodupLst | with_reducible exact nodupNL
                    | with_reducible exact
                                        Tile.Construction.Passes.Fup.Cells.HR_nodup | with_reducible exact nodupS _ _
                    | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level in (
                          (
                              with_reducible apply disjB_of_covers
                              · (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level Tile.Construction.Passes.Fup.Cells in (
                                    first
                                        | with_reducible exact covLst
                                        | with_reducible exact coverSeg false
                                        | with_reducible exact coverHR
                                        | with_reducible exact coverSt _ _ _))
                              · (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level Tile.Construction.Passes.Fup.Cells in (
                                    first
                                        | with_reducible exact covLst
                                        | with_reducible exact coverSeg false
                                        | with_reducible exact coverHR
                                        | with_reducible exact coverSt _ _ _))
                              · decide +kernel)))
                    | (left; decide)
                    | (right; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level in (
                                  (
                                      with_reducible apply disjB_of_covers
                                      · (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level Tile.Construction.Passes.Fup.Cells in (
                                            first
                                                | with_reducible exact covLst
                                                | with_reducible exact coverSeg false
                                                | with_reducible exact coverHR
                                                | with_reducible exact coverSt _ _ _))
                                      · (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level Tile.Construction.Passes.Fup.Cells in (
                                            first
                                                | with_reducible exact covLst
                                                | with_reducible exact coverSeg false
                                                | with_reducible exact coverHR
                                                | with_reducible exact coverSt _ _ _))
                                      · decide +kernel))))
                    | skip))

theorem fupLevel_ok_0_true : (fupLevel 0 true).ok = true := by
  rw [fupLevel_zero]
  simp only [LevelData.ok, fupDom, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, ↓reduceIte]
  repeat' apply And.intro
  all_goals ((
                first
                    | with_reducible exact boxLst | with_reducible exact boxNL | with_reducible exact boxF
                    | with_reducible exact boxS _ _
                    | with_reducible exact nodupLst | with_reducible exact nodupNL
                    | with_reducible exact
                                        Tile.Construction.Passes.Fup.Cells.HR_nodup | with_reducible exact nodupS _ _
                    | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level in (
                          (
                              with_reducible apply disjB_of_covers
                              · (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level Tile.Construction.Passes.Fup.Cells in (
                                    first
                                        | with_reducible exact covLst
                                        | with_reducible exact coverSeg false
                                        | with_reducible exact coverHR
                                        | with_reducible exact coverSt _ _ _))
                              · (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level Tile.Construction.Passes.Fup.Cells in (
                                    first
                                        | with_reducible exact covLst
                                        | with_reducible exact coverSeg false
                                        | with_reducible exact coverHR
                                        | with_reducible exact coverSt _ _ _))
                              · decide +kernel)))
                    | (left; decide)
                    | (right; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level in (
                                  (
                                      with_reducible apply disjB_of_covers
                                      · (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level Tile.Construction.Passes.Fup.Cells in (
                                            first
                                                | with_reducible exact covLst
                                                | with_reducible exact coverSeg false
                                                | with_reducible exact coverHR
                                                | with_reducible exact coverSt _ _ _))
                                      · (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.Level Tile.ATAM Tile.Geometry Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Cbp.Level Tile.Construction.Passes.Fup.Cells in (
                                            first
                                                | with_reducible exact covLst
                                                | with_reducible exact coverSeg false
                                                | with_reducible exact coverHR
                                                | with_reducible exact coverSt _ _ _))
                                      · decide +kernel))))
                    | skip))

theorem fupLevel_ok (j : Fin 9) (p : Bool) : (fupLevel j p).OK := by
  apply LevelData.ok_sound
  rw [fupLevel_eq]
  cases p
  · exact fupLevel_ok_0_false
  · exact fupLevel_ok_0_true

end Tile.Construction.Passes.Fup.Level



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

theorem fupStationOrigin (p : Bool) {L c : ℕ} (hc : c < L) :
    stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver p) L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

theorem routeOrigin (j : Fin 9) (p : Bool) (k : ℕ) :
    (Tile.Construction.Passes.Fup.Route.routeDriver j p).origin k = pos (32 * (k : ℤ)) 0 0 := by
  rw [origin_pos (s := 32) rfl]
  congr 1
  ring

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Fan.Level
section

set_option autoImplicit false

set_option Elab.async false

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

/-- The cells of a station are the source station positions of the transition's written bits
(`Tile.Construction.Passes.Fan.Positions.stationPiece_positions`): the control state enters only
through `output s b`. -/
theorem pts_stationPiece (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    pts (Tile.Construction.Passes.Fan.Station.stationPiece p s b) =
      (Tile.Construction.Passes.Fan.Positions.stationPositions p b
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b)).map toPt := by
  rw [← Tile.Construction.Passes.Fan.Positions.stationPiece_positions, List.map_map]
  rfl

/-- The written bits depend on the state only through its class (the 27-state machine table). -/
theorem output_class : ∀ (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool),
    Tile.Construction.Passes.Fan.StructuralMachine.output s b =
        Tile.Construction.Passes.Fan.StructuralMachine.output (repState (stateClass s)) b := by
  intro s b
  rw [← Tile.Construction.Passes.Fan.StructuralStateCode.stateOfRank_stateRank s]
  generalize Tile.Construction.Passes.Fan.Core.stateRank s = k
  revert k b
  decide

/-- **The station cells depend on the state only through its class.** -/
theorem stationPts_class : ∀ (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool),
    pts (Tile.Construction.Passes.Fan.Station.stationPiece p s b) =
      pts (Tile.Construction.Passes.Fan.Station.stationPiece p (repState (stateClass s)) b) := by
  intro p s b
  rw [pts_stationPiece, pts_stationPiece, output_class]

end Tile.Construction.Passes.Fan.Level

namespace Tile.Construction.Passes.Fan.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

open Tile.Checker.SegmentBoxes (Box Cover inBoxB inBoxB_segBox segBox segBox_left cornerBoxes cover_polyline segsOf apartAllB ne_shift_of_covers)

end Tile.Construction.Passes.Fan.Level.Boxes

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

open Boxes

end Tile.Construction.Passes.Fan.Level



end

-- source: Tile.Construction.Passes.Fan.MiddleSegmentIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleSegmentIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.MiddlePolyline

open Tile.Construction.Passes.Fan.MiddleSteps

open Tile.Construction.Passes.Fan.MiddleWestFullRoute

open Tile.Construction.Passes.Fan.MiddleWestForkJoint

open Tile.Construction.Passes.Fan.LowerWestJoint (westMove)

open Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.LowerPolyline (lowerPosition)

open Tile.Construction.Passes.Fan.LowerSteps (lowerMoveNat lowerMove)

open Tile.Construction.Passes.Fan.LowerWestRoute (lowerWestRoute)

theorem middle_west_piece_shift (p : Parity) (x : Int) :
    westRoutePiece p x =
      (westRoutePiece p 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westRoutePiece]
  · intro i hi hj
    simp [westRoutePiece,translateMove,Position.translate,pos]
    omega

attribute [local irreducible] Tile.Construction.Passes.Fan.MiddleWestFullRoute.middleWestRoute

end Tile.Construction.Passes.Fan.MiddleSegmentIdentity



end

-- source: Tile.Construction.Passes.Fan.SegmentTranslation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SegmentTranslation

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Construction.Passes.Fan.MiddleSegmentIdentity

theorem lower_piece_shift (p : Parity) (first : Bool) (x : Int) :
    lowerPiece p first x =
      (lowerPiece p first 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece,serialPiece,lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints first 31).length := by
      simpa [lowerPiece,serialPiece,lowerPoints_length] using hi
    have hx : (31 : Int) + (x-31) = x := by omega
    have hpoints := lowerPoints_shiftX first 31 (x-31)
    rw [hx] at hpoints
    have hpoint : point (lowerPoints first x) ⟨i,by
        simpa only [lowerPoints_length first x] using hbase⟩ =
        shiftX (x-31) (point (lowerPoints first 31) ⟨i,hbase⟩) := by
      simp [point,hpoints]
    simp only [lowerPiece,serialPiece,List.getElem_map,List.getElem_finRange]
    simp only [translateMove,Prod.mk.injEq]
    constructor
    · simp [hpoint,shiftX,Position.translate,pos]
      omega
    · exact lowerTile_eq p first x ⟨i,by
        simpa only [lowerPoints_length first x] using hbase⟩

theorem segment_piece_shift (p : Parity) (first : Bool) (j : Nat) :
    segmentPiece p first j =
      (segmentPiece p first 1).map
        (translateMove (pos (routeColumn j - 31) 0 0)) := by
  let x := routeColumn j
  have hbase : routeColumn 1 = 31 := by decide
  simp only [segmentPiece,hbase,List.map_append,List.map_cons,List.map_nil]
  rw [lower_piece_shift p first (routeColumn j),
    middle_west_piece_shift p (routeColumn j)]
  congr 1
  simp [translateMove,Position.translate,pos,x]
  omega

end Tile.Construction.Passes.Fan.SegmentTranslation



end

-- source: Tile.Construction.Align.PaceJ
section

set_option autoImplicit false

namespace Tile.Construction.Align.PaceJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

section Sequence

theorem passParity_succ (p₀ : Bool) (i : ℕ) : passParity p₀ (i + 1) = !passParity p₀ i := rfl

end Sequence

namespace BFTableJ

variable (T : BFTable)

end BFTableJ

section Rows

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open BFTableJ

end Rows

section SeamRetRow

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh luEntry luTile toMove tileOf)

open Tile.Construction.Family.SelectKeyedRoute (Port sourceFaces)

end SeamRetRow

end Tile.Construction.Align.PaceJ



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

-- source: Tile.Construction.Transport.TrunkTraces
section

set_option autoImplicit false

namespace Tile.Construction.Transport.TrunkTraces

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.PrefixEffect (SameMachine lift lift_cons lift_nil lift_append bitsF_eq_lift pick_false)

open Tile.Construction.Select.TraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin)

section Generic

variable {σ : Type} [DecidableEq σ]

end Generic

open Tile.Construction.Align.Chain (sideTable phaseT)

section Columns

variable {side : Fin 4} {odd : Bool} {D : Data}

theorem scanExit_output (hM : SameMachine (cbpData side odd) D) (start : Nat)
    (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (h : ScanRun D start word.bits)
    (hlen : 0 < word.bits.length) (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (hkey : D.keyOf (D.tableScan start (lift word.bits)).1 = keyId key) :
    (scanExit hM start word h hlen key hkey).output = (D.tableScan start (lift word.bits)).2 :=
  (scanColumn_last hM start word.bits h ⟨word.bits.length - 1, by omega⟩ (by simp only; omega)).2

end Columns

section Root

variable (root : Root)

/-- The exit writes the next phase word. -/
theorem phaseExit_output (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).output = root.rawPhaseWord (phase.val + 1) := by
  rw [phaseExit, scanExit_output]
  exact (phase_facts root phase).1

theorem phaseExit_output_next (phase next : Fin (root.content.n + 1))
    (hstep : next.val = phase.val + 1) :
    (phaseExit root phase).output = (root.phaseWord next.val).bits := by
  rw [phaseExit_output, hstep]
  rfl

theorem phaseExit_output_fup (phase : Fin (root.content.n + 1))
    (hlast : phase.val = root.content.n) :
    (phaseExit root phase).output = (root.fupWord 0).bits := by
  rw [phaseExit_output, hlast]
  rfl

end Root

end Tile.Construction.Transport.TrunkTraces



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

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

end

end Tile.Construction.Tower.PredSeams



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

-- source: Tile.Construction.Passes.Lift.CopyConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent ents P3 parentC allShapes)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx stations liftSt liftPass)

open Tile.Construction.Passes.Lift.PaintLiftGeom (tabOdd cellOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

noncomputable section

/-- Native placement preserves distinct source positions. -/
theorem placed_positions_nodup (f : NativeFrame) (ms :
    List Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (h : (ms.map Prod.fst).Nodup) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f ms).map Prod.fst).Nodup := by
  have hf : Function.Injective f.place := by
    intro u v h
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
    exact add_left_cancel h
  simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def] using
      h.map hf

end

end Tile.Construction.Passes.Lift.CopyConsistent



end

-- source: Tile.Construction.Intake.DeliveryPrefixParents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixParents

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit SourcePiece)

open Tile.Construction.Intake.DeliveryLinks (Move Serial SLink Linked)

open Tile.Construction.Passes.Fup.Links (Seam)

open Tile.Construction.Passes.Cbp.StationLinks (stationMoves)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Pointwise equality on an exact index list preserves its full concatenated blocks. -/
theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a,a ∈ l → f a=g a) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

end Selection

end

end Tile.Construction.Intake.DeliveryPrefixParents



end

-- source: Tile.Construction.Passes.Out.LiftConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Chain.LiftOutBox

end Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headC cellsM)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermStations

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.Construction.Passes.Out.BtermLiftJ

theorem P3_P (c : Pt) : Tile.Construction.Passes.Lift.Lift1J.P3 (P c) = c := rfl

theorem bodyM_positions (m : Nat) :
    (bodyM m).map (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = bodyCells m := by
  have h : ((bodyM m).map Prod.fst).map Tile.Construction.Passes.Lift.Lift1J.P3 = bodyCells m := by
    simp only [bodyM,bodyCells,List.map_append,map_fst_toMove,segsM_fst,
      List.map_map,Function.comp_def,P3_P,tailC,segC]
    simp only [toMove,P3_P]
    have hid : (segsC m).map (fun x => x) = segsC m := by
      change (segsC m).map id = segsC m
      exact List.map_id _
    rw [hid]
  simpa only [List.map_map,Function.comp_def] using h

end Tile.Construction.Passes.Out.LiftConsistent.BtermStations

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent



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

theorem beta_dom {L : Nat} (rows : Fin L → Tile.Construction.Select.Select.Row) :
    ∀ i, beta rows i ∈ (Tile.Construction.Passes.Cbp.Level.cbpLevel false).dom := by
  intro i
  by_cases hi : i < L
  · simp only [beta,dif_pos hi,Tile.Construction.Passes.Cbp.Level.cbpLevel,
      Tile.Construction.Passes.Cbp.Level.cbpDom]
    cases (rows ⟨i,hi⟩).b <;> cases (rows ⟨i,hi⟩).bp <;> simp
  · simp [beta,hi,Tile.Construction.Passes.Cbp.Level.cbpLevel,
      Tile.Construction.Passes.Cbp.Level.cbpDom]

theorem origin_cell (side : Fin 4) (odd : Bool)
    (L c : Nat) (hc : c < L) (q : Position 3) :
    P3 (Position.translate (cbpStationOrigin side odd L c) q) = P3 q + X c := by
  rw [cbpStationOrigin_eq,Tile.Construction.Dispatch.Cube.columnOrigin_coords L c hc]
  apply Prod.ext
  · simp [P3,X,Position.translate_apply,add_comm]
  · apply Prod.ext <;> simp [P3,X,Position.translate_apply,add_comm]

theorem station_cells {L : Nat} (side : Fin 4) (odd : Bool)
    (rows : Fin L → Tile.Construction.Select.Select.Row) (c : Fin L) :
    cells (stationRaw side odd L c.val (rows c)) =
      ((Tile.Construction.Passes.Cbp.Level.cbpLevel odd).S (beta rows c.val)).map
          (· + X c.val) := by
  have hb : beta rows c.val = ((rows c).b,(rows c).bp,(0 : Fin 3)) := by
    simp [beta,dif_pos c.isLt]
  rw [hb]
  change cells (stationRaw side odd L c.val (rows c)) =
    (Tile.Construction.Passes.Cbp.Level.slotPts 0 odd (rows c).b (rows c).bp).map (· + X c.val)
  rw [← Tile.Construction.Passes.Cbp.Level.slotPts_side side odd (rows c).b (rows c).bp]
  simp only [cells,stationRaw,Tile.Construction.Passes.Cbp.Level.slotPts,
      Tile.Construction.Passes.Cbp.Level.toPt,
    List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro sl hsl
  exact origin_cell side odd L c.val c.isLt sl.1

theorem finRange_flatMap {K : Type} : ∀ (L : Nat) (F : Nat → List K),
    (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

theorem stations_cells {L : Nat} (side : Fin 4) (odd : Bool)
    (rows : Fin L → Tile.Construction.Select.Select.Row) :
    cells ((List.finRange L).flatMap fun c => stationRaw side odd L c.val (rows c)) =
      fam (List.range L) (fun a => (Tile.Construction.Passes.Cbp.Level.cbpLevel odd).S
          (beta rows a)) := by
  simp only [cells,List.map_flatMap]
  change (List.finRange L).flatMap (fun c => cells (stationRaw side odd L c.val (rows c))) = _
  simp_rw [station_cells]
  exact finRange_flatMap L
    (fun a => ((Tile.Construction.Passes.Cbp.Level.cbpLevel odd).S (beta rows a)).map (· + X a))

theorem shift_last (q : Pt) (m : Nat) :
    q + sh (m+1) = (q + ((31,0,0) : Pt)) + X m := by
  rcases q with ⟨x,y,z⟩
  simp [sh,X,Prod.mk_add_mk]
  omega

theorem middle_cells : ∀ m : Nat,
    segsC m = fam (List.range m).reverse (fun _ => Tile.Construction.Passes.Cbp.Level.cbpNL)
  | 0 => rfl
  | m+1 => by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,middle_cells m]
    simp only [fam,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.flatMap_cons]
    congr 1
    · simp only [Tile.Construction.Passes.Cbp.Level.cbpNL,
        Tile.Construction.Passes.Cbp.Level.retShift,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro q hq
      exact shift_last q m

/-- Only list/translation algebra is added to the existing exact body projection. -/
theorem body_cells (m : Nat) :
    cells (bodyM m) = eastLocal.map (· + X m) ++
      (fam (List.range m).reverse (fun _ => Tile.Construction.Passes.Cbp.Level.cbpNL) ++
        Tile.Construction.Passes.Cbp.Level.cbpFst) := by
  rw [show cells (bodyM m) = Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells m
      from
    Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyM_positions m]
  simp only [Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,middle_cells,
      eastLocal,
    Tile.Construction.Passes.Cbp.Level.cbpFst,List.map_append,List.map_map,Function.comp_def]
  simp only [shift_last,show sh 0 = ((-1,0,0) : Pt) from rfl,List.append_assoc]

@[simp] theorem _root_.Tile.Construction.Passes.Lift.Lift1J.pos_apply0 (x y z : ℤ) : Tile.Checker.TreeStock.pos x y z 0 = x := rfl
@[simp] theorem _root_.Tile.Construction.Passes.Lift.Lift1J.pos_apply1 (x y z : ℤ) : Tile.Checker.TreeStock.pos x y z 1 = y := rfl
@[simp] theorem _root_.Tile.Construction.Passes.Lift.Lift1J.pos_apply2 (x y z : ℤ) : Tile.Checker.TreeStock.pos x y z 2 = z := rfl

theorem extra_cells {w : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (ex : CbpExit w side odd start) :
    cells ex.extraMoves = [((31,2,0) : Pt) + X (w.bits.length-1)] := by
  have hlast : w.bits.length-1 < w.bits.length := by have := ex.column.isLt; omega
  have hcol : ex.column.val = w.bits.length-1 := by have := ex.final; omega
  simp only [cells,CbpExit.extraMoves,List.map_singleton]
  rw [hcol,cbpStationOrigin_eq,Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hlast]
  congr 1
  apply Prod.ext
  · simp [P3,X,Position.translate_apply,add_comm]
  · apply Prod.ext <;> simp [P3,X,Position.translate_apply,add_comm]

/-- The arbitrary actual row list uses precisely the existing CBP level. -/
theorem fullRow_cells {w : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (rows : Fin w.bits.length → Tile.Construction.Select.Select.Row)
        (ex : CbpExit w side odd start) :
    cells (fullRow rows ex) = (Tile.Construction.Passes.Cbp.Level.cbpLevel odd).cells (beta rows)
        w.bits.length := by
  have hr : cells ex.returnMoves = cells (bodyM (w.bits.length-1)) := by
    simp only [cells,CbpExit.returnMoves,List.map_map,Function.comp_def]
  simp only [fullRow,cells,List.map_append]
  change cells ((List.finRange w.bits.length).flatMap fun c =>
    stationRaw side odd w.bits.length c.val (rows c)) ++
      (cells ex.extraMoves ++ cells ex.returnMoves) = _
  rw [stations_cells,extra_cells,hr,body_cells]
  simp only [LevelData.cells,Tile.Construction.Passes.Cbp.Level.cbpLevel,
      Tile.Construction.Passes.Cbp.Level.cbpLst,
    Tile.Construction.Passes.Cbp.Level.retShift,eastLocal,List.map_append,List.map_cons,
    List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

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

/-- Written bits agree with the original exit output, including the actual TAKE column. -/
theorem selectedRows_bp (sel : SourceSelection cert x u)
    (c : Fin sel.role.word.bits.length) :
    (selectedRows sel c).bp = sel.exit.output[c.val]'(by
      rw [Tile.Construction.Select.Tail.output_length]; exact c.isLt) := by
  unfold selectedRows
  split_ifs with hc
  · have heq : c = sel.role.column := Fin.ext hc
    subst c
    have hlen : sel.role.trace.writtenPrefix.length = sel.role.column.val := by
      rw [sel.role.trace.path.length,List.length_take]
      exact Nat.min_eq_left (Nat.le_of_lt sel.role.column.isLt)
    have hp := congrArg (fun bits : List Bool => bits[sel.role.column.val]?)
      (Tile.Construction.Select.Tail.take_prefix sel)
    rw [List.getElem?_append_right (by omega),hlen,Nat.sub_self] at hp
    simp only [List.getElem?_cons_zero] at hp
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self _),
      List.getElem?_eq_getElem (by
        rw [Tile.Construction.Select.Tail.output_length]; exact sel.role.column.isLt)] at hp
    exact Option.some.inj hp
  · exact Tile.Construction.Select.Tail.colTrace_bp sel.exit c.val c.isLt

/-- The selected exit and actual dispatch root retain the same original word length. -/
theorem selected_root_length (sel : SourceSelection cert x u) :
    sel.root.word.bits.length = sel.role.word.bits.length := by
  rw [sel.root_word,Tile.Construction.Select.Tail.output_length]

/-- Root-word coupling uses the existing root output identity, with no extra hypothesis. -/
theorem selectedRows_bp_root (sel : SourceSelection cert x u)
    (c : Fin sel.role.word.bits.length) :
    (selectedRows sel c).bp = sel.root.word.bits.getD c.val false := by
  rw [sel.root_word,List.getD_eq_getElem _ _ (by
    rw [Tile.Construction.Select.Tail.output_length]; exact c.isLt)]
  exact selectedRows_bp sel c

/-- The level-zero bits are the actual input/read and root/output/write column bits. -/
theorem selected_beta_column (sel : SourceSelection cert x u)
    (c : Fin sel.role.word.bits.length) :
    beta (selectedRows sel) c.val =
      (sel.role.word.bits[c.val]'c.isLt,sel.root.word.bits.getD c.val false,0) := by
  simp only [beta,dif_pos c.isLt]
  rw [selectedRows_b,selectedRows_bp_root]

/-- Original SELECT full-row projection, ready for symbolic level composition. -/
theorem selected_fullRow_cells (sel : SourceSelection cert x u) :
    cells (fullRow (selectedRows sel) sel.exit) =
      (Tile.Construction.Passes.Cbp.Level.cbpLevel sel.role.odd).cells
        (beta (selectedRows sel)) sel.role.word.bits.length :=
  fullRow_cells (selectedRows sel) sel.exit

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

-- source: Tile.Construction.Passes.Fup.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Intake.DeliveryMoves Tile.Construction.Select.ContinuationConsistent

open Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Fup.Level

noncomputable section

/-- The original FUP word is nonempty. -/
theorem fupWord_pos (root : Root) (pass : Fin 9) : 0 < (root.fupWord pass).bits.length := by
  change 0 < (true :: _).length
  simp

/-- The exact original placed full-tile list, not a reference schedule. -/
theorem fupMoves_eq (root : Root) (pass : Fin 9) :
    Tile.Construction.Intake.DeliveryMoves.fupMoves root pass =
        placed (root.fupFrame pass) (sourceRow root pass) := by
  simp only [Tile.Construction.Intake.DeliveryMoves.fupMoves,pieceMoves,Dispatch.SourcePiece.frame,
      sourceRow,
    placed,List.map_append,List.map_flatMap]

theorem fupBeta_dom (root : Root) (pass : Fin 9) :
    ∀ a, fupBeta root pass a ∈ (fupLevel pass (root.fupParity pass)).dom := by
  intro a
  simp only [fupBeta,fupLevel,fupDom]
  cases (root.fupWord pass).bits.getD a false <;> simp

theorem entries_cells (side : Fin 4) (a : Nat)
    (es : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    cells (Dispatch.fupMoves side (Tile.Checker.TreeStock.pos (32*(a:Int)) 0 0) es) =
      (entryPts es).map (· + X a) := by
  simp only [cells,Dispatch.fupMoves,entryPts,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  apply Prod.ext
  · simp [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Passes.Cbp.Level.toPt,
      Position.translate,Tile.Checker.TreeStock.pos,X,add_comm]
  · apply Prod.ext <;>
      simp [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Passes.Cbp.Level.toPt,
          Position.translate,Tile.Checker.TreeStock.pos,X]

theorem finRange_flatMap {K : Type} : ∀ (L : Nat) (F : Nat → List K),
    (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

theorem reverse_family (A : List Pt) : ∀ m : Nat,
    (List.range m).flatMap (fun s => A.map (· + X (m-1-s))) =
      fam (List.range m).reverse (fun _ => A)
  | 0 => by simp [fam]
  | m+1 => by
    conv_lhs => rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have he : (fun s => A.map (· + X (m+1-1-(s+1)))) =
        (fun s => A.map (· + X (m-1-s))) := by
      funext s
      have he : m+1-1-(s+1) = m-1-s := by omega
      rw [he]
    rw [he,reverse_family A m]
    simp only [fam,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Nat.add_sub_cancel_right,Nat.sub_zero]

theorem segments_cells (pass : Fin 9) (odd : Bool) (L : Nat) (hL : 0 < L) :
    (List.range L).flatMap (fun s =>
      (entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable pass odd (decide (s=0)))).map
        (· + X (L-1-s))) =
    (entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable pass odd true)).map
        (· + X (L-1)) ++
      fam (List.range (L-1)).reverse
        (fun _ => entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable pass odd false)) := by
  cases L with
  | zero => omega
  | succ m =>
    conv_lhs => rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [Nat.add_sub_cancel_right,Nat.sub_zero,decide_true]
    congr 1
    have he : (fun s =>
        (entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable pass odd (decide (s+1=0)))).map
          (· + X (m-(s+1)))) =
        (fun s => (entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable pass odd false)).map
          (· + X (m-1-s))) := by
      funext s
      simp only [Nat.add_one_ne_zero,decide_false]
      have he : m-(s+1) = m-1-s := by omega
      rw [he]
    rw [he]
    exact reverse_family _ m

/-- Exact source-position projection onto the existing checked FUP level. -/
theorem sourceRow_cells (root : Root) (pass : Fin 9) :
    cells (sourceRow root pass) = (fupLevel pass (root.fupParity pass)).cells
      (fupBeta root pass) (root.fupWord pass).bits.length := by
  let L := (root.fupWord pass).bits.length
  have hL : 0 < L := fupWord_pos root pass
  have hs (c : Fin L) :
      cells (Dispatch.SourcePiece.fupStation root pass c).moves =
      ((fupLevel pass (root.fupParity pass)).S (fupBeta root pass c.val)).map (· + X c.val) := by
    simp only [Dispatch.SourcePiece.moves]
    have ho : stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
        (root.fupWord pass).bits.length c.val =
        Tile.Checker.TreeStock.pos (32*(c.val:Int)) 0 0 :=
      Tile.Construction.Passes.Fup.Links.fupStationOrigin (root.fupParity pass) c.isLt
    rw [ho,entries_cells]
    simp only [fupLevel,fupBeta,List.getD_eq_getElem _ _ c.isLt]
  have hp : cells (Dispatch.SourcePiece.fupPrefix root pass).moves =
      (entryPts (Tile.Construction.Passes.Fup.RouteTables.prefixTable pass
          (root.fupParity pass))).map (· + X (L-1)) := by
    simp only [Dispatch.SourcePiece.moves]
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega),entries_cells]
  have hr (s : Fin L) : cells (Dispatch.SourcePiece.fupSegment root pass s).moves =
      (entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable pass (root.fupParity pass)
        (decide (s.val=0)))).map (· + X (L-1-s.val)) := by
    simp only [Dispatch.SourcePiece.moves,Tile.Construction.Passes.Fup.Links.routeOrigin,
        entries_cells]
    rfl
  have hh : cells (Dispatch.SourcePiece.fupHead root pass).moves =
      entryPts (Tile.Construction.Passes.Fup.RouteTables.headTable pass (root.fupParity pass)) := by
    have he : (0 : Position 3) = Tile.Checker.TreeStock.pos (32*((0:Nat):Int)) 0 0 := by
      funext axis
      fin_cases axis <;> rfl
    simp only [Dispatch.SourcePiece.moves,he,entries_cells,X_zero,List.map_id',add_zero]
  simp only [sourceRow,cells,List.map_append,List.map_flatMap]
  change (List.finRange L).flatMap (fun c => cells (Dispatch.SourcePiece.fupStation root pass
      c).moves) ++
    cells (Dispatch.SourcePiece.fupPrefix root pass).moves ++
    (List.finRange L).flatMap (fun s => cells (Dispatch.SourcePiece.fupSegment root pass
        s).moves) ++
    cells (Dispatch.SourcePiece.fupHead root pass).moves = _
  simp_rw [hs,hr]
  rw [hp,hh,
    finRange_flatMap L (fun a => ((fupLevel pass (root.fupParity pass)).S (fupBeta root pass a)).map
        (· + X a)),
    finRange_flatMap L (fun s => (entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable pass
      (root.fupParity pass) (decide (s=0)))).map (· + X (L-1-s))),
    segments_cells pass (root.fupParity pass) L hL]
  simp only [LevelData.cells,fupLevel,fam,List.map_append,List.append_assoc]
  rfl

end

end Tile.Construction.Passes.Fup.Consistent



end

-- source: Tile.Construction.Passes.Fan.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Intake.DeliveryMoves Tile.Construction.Select.ContinuationConsistent

open Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Fan.Level

noncomputable section

/-- Actual FAN placement, without a caller-supplied final-state premise. -/
theorem fanMoves_eq (root : Root) (bay : Fin 3) :
    Tile.Construction.Intake.DeliveryMoves.fanMoves root bay =
        placed root.fanFrame (sourceRow root bay) := by
  simp only [Tile.Construction.Intake.DeliveryMoves.fanMoves,sourceRow,pieceMoves,
      Dispatch.SourcePiece.frame,
    Dispatch.SourcePiece.moves,placed,List.map_append,List.map_flatMap,List.map_take]

theorem fanWord_pos (root : Root) : 0 < root.fanWord.bits.length := by
  change 0 < (true :: _).length
  simp

theorem fanBeta_dom (root : Root) (bay : Fin 3) :
    ∀ a, fanBeta root a ∈ (fanLevel root.fanParity bay).dom := by
  intro a
  by_cases h : a < root.fanWord.bits.length
  · simp only [fanBeta,dif_pos h,fanLevel,fanDom]
    generalize root.fanWord.bits[a]'h = b
    generalize stateClass (root.fanStateAt a) = c
    cases b <;> fin_cases c <;> simp
  · simp [fanBeta,h,fanLevel,fanDom]

theorem serial_pts (xs : List Pt) (pr : Pt)
    (incoming : Tile.Construction.Passes.Fan.Core.Label)
        (edge : Nat → Tile.Construction.Passes.Fan.Core.Label)
    (fp : Option (Direction 3 × Tile.Construction.Passes.Fan.Core.Label)) :
    pts (Tile.Construction.Passes.Fan.Route.serialPiece xs pr incoming edge fp) = xs := by
  apply List.ext_getElem
  · simp [pts,Tile.Construction.Passes.Fan.Route.serialPiece]
  · intro i hi hj
    simp [pts,Tile.Construction.Passes.Fan.Route.serialPiece,
        Tile.Construction.Passes.Fan.Route.point,Tile.Construction.Passes.Cbp.Level.toPt,
      Tile.Checker.TreeStock.pos]

theorem translate_cells {K : Type} (xs : List
    (Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 K)) (a : Nat) :
    cells (xs.map fun m =>
      (Position.translate (Tile.Checker.TreeStock.pos (32*(a:Int)) 0 0) m.1,m.2)) =
      (pts xs).map (· + X a) := by
  simp only [cells,pts,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro m _
  apply Prod.ext
  · simp [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Passes.Cbp.Level.toPt,
      Position.translate,Tile.Checker.TreeStock.pos,X,add_comm]
  · apply Prod.ext <;> simp [Tile.Construction.Passes.Lift.Lift1J.P3,
      Tile.Construction.Passes.Cbp.Level.toPt,Position.translate,Tile.Checker.TreeStock.pos,X]

theorem tail_cells (p : Bool) (a : Nat) :
    pts (Tile.Construction.Passes.Fan.Route.tailPiece p (32*(a:Int)+31)) =
      (pts (Tile.Construction.Passes.Fan.Route.tailPiece p 31)).map (· + X a) := by
  simp only [Tile.Construction.Passes.Fan.Route.tailPiece,serial_pts]
  rw [show 32*(a:Int)+31 = 31+32*(a:Int) by omega,
      Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_shiftX]
  apply List.map_congr_left
  intro q _
  rcases q with ⟨x,y,z⟩
  simp [Tile.Construction.Passes.Fan.StructuralTranslate.shiftX,X]

theorem segment_cells (p : Bool) (first : Bool) (a : Nat) :
    pts (Tile.Construction.Passes.Fan.Route.segmentPiece p first (a+1)) =
      (pts (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1)).map (· + X a) := by
  rw [Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift]
  have hv : Tile.Checker.TreeStock.pos (Tile.Construction.Passes.Fan.Route.routeColumn (a+1)-31) 0
      0 =
      Tile.Checker.TreeStock.pos (32*(a:Int)) 0 0 := by
    congr 1
    simp [Tile.Construction.Passes.Fan.Route.routeColumn]
    omega
  simp only [Tile.Checker.FiniteSingletonTrace.translateMove,hv]
  exact translate_cells _ a

theorem reset_cells (side : Fin 4) (p : Bool) (L : Nat) (hL : 0 < L) :
    cells (Dispatch.fanReset side p L) =
      (pts (Dispatch.fanReset 0 p 1)).map (· + X (L-1)) ++
      fam (List.range (L-1)).reverse (fun _ => pts (Tile.Construction.Passes.Fan.Route.segmentPiece
          p false 1)) := by
  cases L with
  | zero => omega
  | succ m =>
    have hm : (List.range m).reverse.flatMap (fun i =>
        pts (Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (i+1=m+1)) (i+1))) =
        fam (List.range m).reverse (fun _ => pts (Tile.Construction.Passes.Fan.Route.segmentPiece p
            false 1)) := by
      unfold fam
      apply Tile.Construction.Intake.DeliveryPrefixParents.flatMap_congr_mem
      intro i hi
      have hi' : i < m := List.mem_range.mp (List.mem_reverse.mp hi)
      have hn : i+1 ≠ m+1 := by omega
      simp only [hn,decide_false]
      exact segment_cells p false i
    have hbase : pts (Dispatch.fanReset 0 p 1) =
        (pts (Tile.Construction.Passes.Fan.Route.tailPiece p 31) ++ [(31,8,5)]) ++
        pts (Tile.Construction.Passes.Fan.Route.segmentPiece p true 1) := by
      simp only [Dispatch.fanReset,pts,List.map_map,Function.comp_def,List.map_append,
        List.map_flatMap,List.map_singleton,List.range_one,List.reverse_singleton,
        List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    conv_lhs => simp only [Dispatch.fanReset,cells,List.map_map,Function.comp_def,List.map_append,
      List.map_flatMap,List.map_singleton,Nat.add_sub_cancel_right,Nat.sub_zero,
      List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.flatMap_cons,decide_true]
    change (pts (Tile.Construction.Passes.Fan.Route.tailPiece p (32*(m:Int)+31)) ++
      [(32*(m:Int)+31,8,5)]) ++
      (pts (Tile.Construction.Passes.Fan.Route.segmentPiece p true (m+1)) ++
        (List.range m).reverse.flatMap (fun i =>
          pts (Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (i+1=m+1)) (i+1)))) = _
    rw [tail_cells,segment_cells,hm,hbase]
    simp only [List.map_append,List.map_singleton,List.append_assoc]
    have hf : ((32*(m:Int)+31,8,5):Pt) = ((31,8,5):Pt)+X m := by
      simp [X,add_comm]
    rw [hf]
    simp only [Nat.add_sub_cancel_right]

theorem finRange_flatMap {K : Type} : ∀ (L : Nat) (F : Nat → List K),
    (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

/-- Exact FAN source-position projection including the actual bay head and gate. -/
theorem sourceRow_cells (root : Root) (bay : Fin 3) :
    cells (sourceRow root bay) = (fanLevel root.fanParity bay).cells
      (fanBeta root) root.fanWord.bits.length := by
  have hs (c : Fin root.fanWord.bits.length) :
      cells (Dispatch.SourcePiece.fanStation root c).moves =
      ((fanLevel root.fanParity bay).S (fanBeta root c.val)).map (· + X c.val) := by
    have ho : stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity)
        root.fanWord.bits.length c.val = Tile.Checker.TreeStock.pos (32*(c.val:Int)) 0 0 :=
      Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl c.isLt
    have hc := translate_cells (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity
      (root.fanStateAt c.val) (root.fanWord.bits[c.val]'c.isLt)) c.val
    have hx : cells (Dispatch.SourcePiece.fanStation root c).moves =
        (pts (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity
            (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt))).map (· + X c.val) := by
      simpa only [Dispatch.SourcePiece.moves,ho,cells,List.map_map,Function.comp_def] using hc
    rw [hx,stationPts_class]
    simp only [fanLevel,fanBeta,dif_pos c.isLt]
  have hh : cells ((Dispatch.fanHead root.side root.fanParity).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay+1)) =
      pts ((Dispatch.fanHead 0 root.fanParity).take
          (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay+1)) := by
    simp only [cells,pts,Dispatch.fanHead,List.map_take,List.map_map,Function.comp_def]
    rfl
  simp only [sourceRow,cells,List.map_append,List.map_flatMap]
  change (List.finRange root.fanWord.bits.length).flatMap (fun c =>
      cells (Dispatch.SourcePiece.fanStation root c).moves) ++
    cells (Dispatch.fanReset root.side root.fanParity root.fanWord.bits.length) ++
    cells ((Dispatch.fanHead root.side root.fanParity).take
        (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay+1)) ++
    cells (Dispatch.SourcePiece.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done
        root) bay).moves = _
  simp_rw [hs]
  rw [reset_cells root.side root.fanParity _ (fanWord_pos root),hh,
    finRange_flatMap root.fanWord.bits.length
      (fun a => ((fanLevel root.fanParity bay).S (fanBeta root a)).map (· + X a))]
  simp only [LevelData.cells,fanLevel,fam,Dispatch.SourcePiece.moves,cells,List.map_singleton,
      List.append_assoc]
  rfl

end

end Tile.Construction.Passes.Fan.Consistent



end

-- source: Tile.Construction.Select.TrunkConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Select.TrunkConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Intake.DeliveryMoves Tile.Construction.Select.ContinuationConsistent

noncomputable section

/-- The source list is exactly one placed original full row, including all tiles. -/
theorem phaseMoves_eq (root : Root) (phase : Fin (root.content.n+1)) :
    phaseMoves root phase = placed (root.phaseFrame phase.val)
      (fullRow (phaseRows root phase) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase)) := by
  simp only [phaseMoves,pieceMoves,Dispatch.SourcePiece.frame,Dispatch.SourcePiece.moves,
    fullRow,phaseRows,stationRaw,placed,List.map_append,List.map_flatMap,List.append_assoc]

/-- Original unplaced phase geometry is the already checked CBP level. -/
theorem phaseRow_cells (root : Root) (phase : Fin (root.content.n+1)) :
    cells (fullRow (phaseRows root phase) (Tile.Construction.Transport.TrunkTraces.phaseExit root
        phase)) =
      (Tile.Construction.Passes.Cbp.Level.cbpLevel (root.phaseParity phase.val)).cells
        (phaseBeta root phase) (root.phaseWord phase.val).bits.length :=
  fullRow_cells _ _

/-- The actual phase row reads its original input word. -/
theorem phaseRows_b (root : Root) (phase : Fin (root.content.n+1))
    (c : Fin (root.phaseWord phase.val).bits.length) :
    (phaseRows root phase c).b = (root.phaseWord phase.val).bits[c.val]'c.isLt :=
  (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).read_eq

/-- Prefix/suffix scan composition identifies the actual emitted bit at a column. -/
theorem scanColumn_get {side : Fin 4} {odd : Bool}
    {D : Tile.Construction.Select.Select.Data}
    (hM : Tile.Construction.Passes.Out.PrefixEffect.SameMachine (cbpData side odd) D) (start : Nat)
    (word : List Bool) (h : Tile.Construction.Transport.TrunkTraces.ScanRun D start word)
        (c : Fin word.length) :
    (D.tableScan start (Tile.Construction.Passes.Out.PrefixEffect.lift word)).2[c.val]? =
      some (Tile.Construction.Transport.TrunkTraces.scanColumn hM start word h c).row.bp := by
  let tr := Tile.Construction.Transport.TrunkTraces.scanColumn hM start word h c
  have hlen : tr.writtenPrefix.length = c.val := by
    rw [tr.path.length,List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt c.isLt)
  have hp := congrArg Prod.snd
    (D.tableScan_append start (Tile.Construction.Passes.Out.PrefixEffect.lift (word.take (c.val+1)))
      (Tile.Construction.Passes.Out.PrefixEffect.lift (word.drop (c.val+1))))
  rw [← Tile.Construction.Passes.Out.PrefixEffect.lift_append,List.take_append_drop] at hp
  simp only [Tile.Construction.Transport.TrunkTraces.scan_take_succ] at hp
  change (D.tableScan start (Tile.Construction.Passes.Out.PrefixEffect.lift word)).2 =
    (tr.writtenPrefix ++ [tr.row.bp]) ++ _ at hp
  rw [hp,List.getElem?_append_left (by simp [hlen]),
    List.getElem?_append_right (by omega),hlen,Nat.sub_self]
  rfl

/-- Each actual phase write is the corresponding original exit-output bit. -/
theorem phaseRows_bp (root : Root) (phase : Fin (root.content.n+1))
    (c : Fin (root.phaseWord phase.val).bits.length) :
    (phaseRows root phase c).bp = (Tile.Construction.Transport.TrunkTraces.phaseExit root
        phase).output[c.val]'(by
      rw [Tile.Construction.Select.Tail.output_length]; exact c.isLt) := by
  have hp := scanColumn_get
    (Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
        (root.phaseParity phase.val))
    (root.phaseStart phase.val) (root.phaseWord phase.val).bits
    (Tile.Construction.Transport.TrunkTraces.phase_run root phase) c
  have hout := Tile.Construction.Transport.TrunkTraces.scanExit_output
    (Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
        (root.phaseParity phase.val))
    (root.phaseStart phase.val) (root.phaseWord phase.val)
    (Tile.Construction.Transport.TrunkTraces.phase_run root phase)
    (Tile.Construction.Transport.TrunkTraces.phaseWord_pos root phase.val) (root.phaseKey phase.val)
    (Tile.Construction.Transport.TrunkTraces.phase_facts root phase).2
  change (Tile.Construction.Transport.TrunkTraces.phaseExit root phase).output = _ at hout
  rw [← hout,List.getElem?_eq_getElem (by
    rw [Tile.Construction.Select.Tail.output_length]; exact c.isLt)] at hp
  exact Option.some.inj hp.symm

/-- Consecutive original phase words have the same column domain. -/
theorem phase_word_length_next (root : Root) (phase next : Fin (root.content.n+1))
    (hstep : next.val = phase.val+1) :
    (root.phaseWord next.val).bits.length = (root.phaseWord phase.val).bits.length := by
  rw [← Tile.Construction.Transport.TrunkTraces.phaseExit_output_next root phase next hstep,
    Tile.Construction.Select.Tail.output_length]

/-- Existing phase-exit output supplies next-phase read/write coupling. -/
theorem phaseRows_bp_next (root : Root) (phase next : Fin (root.content.n+1))
    (hstep : next.val = phase.val+1) (c : Fin (root.phaseWord phase.val).bits.length) :
    (phaseRows root phase c).bp = (root.phaseWord next.val).bits.getD c.val false := by
  rw [← Tile.Construction.Transport.TrunkTraces.phaseExit_output_next root phase next hstep,
    List.getD_eq_getElem _ _ (by rw [Tile.Construction.Select.Tail.output_length]; exact c.isLt)]
  exact phaseRows_bp root phase c

open Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Intake.SourceSelection

/-- All installed CBP phases preserve the original root word length. -/
theorem phase_word_length (root : Root) (phase : Fin (root.content.n+1)) :
    (root.phaseWord phase.val).bits.length = root.word.bits.length := by
  have all : ∀ i, i < root.content.n+1 →
      (root.phaseWord i).bits.length = root.word.bits.length := by
    intro i
    induction i with
    | zero => intro _; exact congrArg List.length root.word_eq.symm
    | succ i ih =>
      intro hi
      exact (phase_word_length_next root ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl).trans (ih (by omega))
  exact all phase.val phase.isLt

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
      {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
      {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem rowCells (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) :
    cells (rowMoves sel k) = (Tile.Construction.Passes.Cbp.Level.cbpLevel (rowOdd sel k)).cells
      (rowBeta sel k) sel.role.word.bits.length := by
  by_cases h : k.val = 0
  · simp only [rowMoves,rowOdd,rowBeta,dif_pos h,if_pos h]; exact selected_fullRow_cells sel
  · simp only [rowMoves,rowOdd,rowBeta,dif_neg h,if_neg h]
    rw [phaseRow_cells,phase_word_length,selected_root_length]

theorem rowBeta_dom (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) :
    ∀ a, rowBeta sel k a ∈ (Tile.Construction.Passes.Cbp.Level.cbpLevel (rowOdd sel k)).dom := by
  by_cases h : k.val = 0
  · simpa only [rowBeta,rowOdd,dif_pos h,if_pos h,Tile.Construction.Passes.Cbp.Level.cbpLevel] using
      beta_dom (selectedRows sel)
  · simpa only [rowBeta,rowOdd,dif_neg h,if_neg h,phaseBeta,
      Tile.Construction.Passes.Cbp.Level.cbpLevel] using
      beta_dom (phaseRows sel.root ⟨k.val-1,by omega⟩)

theorem rowOdd_next (sel : SourceSelection cert x u)
    (k l : Fin (sel.root.content.n+2)) (h : l.val = k.val+1) : rowOdd sel l = !(rowOdd sel k) := by
  by_cases hk : k.val = 0
  · have hl : l.val = 1 := by omega
    simp only [rowOdd,hl,hk,if_pos,show (1:Nat) ≠ 0 by omega,if_neg,if_false,Nat.sub_self]
    change (!sel.root.parity) = (!sel.role.odd)
    rw [sel.root_parity]
  · have hl : l.val ≠ 0 := by omega
    simp only [rowOdd,if_neg hk,if_neg hl]
    have he : l.val-1 = (k.val-1)+1 := by omega
    rw [he,Root.phaseParity,Tile.Construction.Align.PaceJ.passParity_succ]
    rfl

theorem rowCouple (sel : SourceSelection cert x u)
    (k l : Fin (sel.root.content.n+2)) (h : l.val = k.val+1) :
    ∀ a, Tile.Construction.Passes.Cbp.Level.writeRead (rowBeta sel k a) (rowBeta sel l a) =
        true := by
  intro a
  have hl : l.val ≠ 0 := by omega
  have lenl : (sel.root.phaseWord (l.val-1)).bits.length = sel.role.word.bits.length :=
    (phase_word_length sel.root ⟨l.val-1,by omega⟩).trans (selected_root_length sel)
  by_cases ha : a < sel.role.word.bits.length
  · have hal : a < (sel.root.phaseWord (l.val-1)).bits.length := by omega
    by_cases hk : k.val = 0
    · have he : l.val-1 = 0 := by omega
      simp only [rowBeta,dif_pos hk,dif_neg hl]
      rw [selected_beta_column sel ⟨a,ha⟩]
      simp only [phaseBeta,beta,dif_pos hal,Tile.Construction.Passes.Cbp.Level.writeRead]
      rw [phaseRows_b]
      have hw : (sel.root.phaseWord (l.val-1)).bits = sel.root.word.bits := by
        rw [he]; exact sel.root.word_eq.symm
      simp only [hw]
      rw [List.getD_eq_getElem _ _ (by rw [selected_root_length]; exact ha)]
      simp
    · have lenk : (sel.root.phaseWord (k.val-1)).bits.length = sel.role.word.bits.length :=
        (phase_word_length sel.root ⟨k.val-1,by omega⟩).trans (selected_root_length sel)
      have hak : a < (sel.root.phaseWord (k.val-1)).bits.length := by omega
      have he : l.val-1 = (k.val-1)+1 := by omega
      simp only [rowBeta,dif_neg hk,dif_neg hl,phaseBeta,beta,dif_pos hak,dif_pos hal,
        Tile.Construction.Passes.Cbp.Level.writeRead]
      rw [phaseRows_bp_next sel.root ⟨k.val-1,by omega⟩ ⟨l.val-1,by omega⟩ he,
        phaseRows_b,List.getD_eq_getElem _ _ hal]
      simp
  · by_cases hk : k.val = 0
    · have hal : ¬a < (sel.root.phaseWord (l.val-1)).bits.length := by omega
      simp [rowBeta,hk,hl,beta,phaseBeta,ha,hal,Tile.Construction.Passes.Cbp.Level.writeRead]
    · have lenk : (sel.root.phaseWord (k.val-1)).bits.length = sel.role.word.bits.length :=
        (phase_word_length sel.root ⟨k.val-1,by omega⟩).trans (selected_root_length sel)
      have hak : ¬a < (sel.root.phaseWord (k.val-1)).bits.length := by omega
      have hal : ¬a < (sel.root.phaseWord (l.val-1)).bits.length := by omega
      simp [rowBeta,hk,hl,beta,phaseBeta,hak,hal,Tile.Construction.Passes.Cbp.Level.writeRead]

/-- Every actual SELECT-continuation or CBP-phase move is in the original full-row chain. -/
theorem select_phases_subset (sel : SourceSelection cert x u) :
    ∀ m ∈ selectContinuation sel ++
      (List.finRange (sel.root.content.n+1)).flatMap (phaseMoves sel.root),
    m ∈ placed sel.role.frame ((List.finRange (sel.root.content.n+2)).flatMap
        (levelMoves sel)) := by
  intro m hm
  rcases List.mem_append.mp hm with hs | hp
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (continuation_subset sel m hs)
    apply List.mem_map.mpr
    refine ⟨q, List.mem_flatMap.mpr ⟨0,List.mem_finRange _,?_⟩,rfl⟩
    simp only [levelMoves]
    apply List.mem_map.mpr
    refine ⟨q,by simpa [rowMoves] using hq,?_⟩
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [Position.translate,Tile.Construction.Select.Select.pos]
    · rfl
  · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hp
    rw [phaseMoves_eq] at hm
    obtain ⟨q,hq,heq⟩ := List.mem_map.mp hm
    let k : Fin (sel.root.content.n+2) := ⟨p.val+1,by have := p.isLt; omega⟩
    apply List.mem_map.mpr
    refine ⟨(Position.translate (Tile.Construction.Select.Select.pos 0 (17*(k.val:Int)) 0) q.1,q.2),
      List.mem_flatMap.mpr ⟨k,List.mem_finRange _,?_⟩,?_⟩
    · apply List.mem_map.mpr
      refine ⟨q,?_,rfl⟩
      simpa [rowMoves,k] using hq
    · rw [← heq]
      apply Prod.ext
      · simp only [Root.phaseFrame,Tile.Construction.Tower.PredSeams.frame_shift_place,
          sel.root_frame,k]
        rfl
      · rfl

open Tile.Construction.Passes.Fup.Consistent Tile.Construction.Passes.Fup.Level

open Tile.Construction.Passes.Fup.Consistent

theorem parAt_succ (p : Bool) : ∀ j : Nat,
    Tile.Construction.Passes.Fup.Stage.parAt p (j+1) =
        !(Tile.Construction.Passes.Fup.Stage.parAt p j) := by
  intro j
  induction j generalizing p with
  | zero => rfl
  | succ j ih => simpa only [Tile.Construction.Passes.Fup.Stage.parAt] using ih (!p)

theorem passParity_parAt (p : Bool) : ∀ j : Nat,
    Tile.Construction.Align.PaceJ.passParity p j = Tile.Construction.Passes.Fup.Stage.parAt p (j+1)
  | 0 => rfl
  | j+1 => by rw [Tile.Construction.Align.PaceJ.passParity_succ,parAt_succ,passParity_parAt p j]

/-- Every original FUP pass retains the common column domain of the root. -/
theorem fup_word_length (root : Root) (j : Fin 9) :
    (root.fupWord j).bits.length = root.word.bits.length := by
  have ho := Tile.Construction.Transport.TrunkTraces.phaseExit_output_fup root
      ⟨root.content.n,by omega⟩ rfl
  have hl := congrArg List.length ho
  rw [Tile.Construction.Select.Tail.output_length,phase_word_length] at hl
  exact hl.symm

theorem cbp_fup_parity (root : Root) :
    root.fupParity 0 = !(root.phaseParity root.content.n) := by
  change Tile.Construction.Passes.Fup.Stage.parAt root.parity (root.content.n+2) =
    !(Tile.Construction.Align.PaceJ.passParity root.parity root.content.n)
  rw [passParity_parAt,show root.content.n+2 = (root.content.n+1)+1 from rfl,parAt_succ]

theorem fup_pair_parity (root : Root) (j j' : Fin 9) (h : j'.val = j.val+1) :
    root.fupParity j' = !(root.fupParity j) := by
  simp only [Root.fupParity,h,parAt_succ]

theorem cbp_fup_couple (root : Root) : ∀ a,
    Tile.Construction.Passes.Cbp.Level.writeRead (phaseBeta root ⟨root.content.n,by omega⟩ a)
      (fupBeta root 0 a) = true := by
  intro a
  have hl : (root.phaseWord root.content.n).bits.length = (root.fupWord 0).bits.length :=
    (phase_word_length root ⟨root.content.n,by omega⟩).trans (fup_word_length root 0).symm
  by_cases ha : a < (root.phaseWord root.content.n).bits.length
  · have hb : a < (root.fupWord 0).bits.length := by omega
    simp only [phaseBeta,beta,dif_pos ha,fupBeta,Tile.Construction.Passes.Cbp.Level.writeRead]
    rw [phaseRows_bp,List.getD_eq_getElem _ _ hb]
    have he := Tile.Construction.Transport.TrunkTraces.phaseExit_output_fup root
        ⟨root.content.n,by omega⟩ rfl
    simp only [he]
    simp
  · have hb : ¬a < (root.fupWord 0).bits.length := by omega
    simp only [phaseBeta,beta,dif_neg ha,fupBeta,Tile.Construction.Passes.Cbp.Level.writeRead]
    rw [List.getD_eq_default _ false (Nat.le_of_not_gt hb)]
    rfl

theorem cbp_fup_disjoint (sel : SourceSelection cert x u) :
    List.Disjoint
      ((Tile.Construction.Passes.Cbp.Level.cbpLevel (sel.root.phaseParity sel.root.content.n)).cells
        (phaseBeta sel.root ⟨sel.root.content.n,by omega⟩) sel.role.word.bits.length)
      (((fupLevel 0 (sel.root.fupParity 0)).cells (fupBeta sel.root 0)
        sel.role.word.bits.length).map (· + up 0)) := by
  rw [cbp_fup_parity]
  exact pair_disjoint (β := phaseBeta sel.root ⟨sel.root.content.n,by omega⟩)
    (β' := fupBeta sel.root 0) (cbp_fup_ok _) (Tile.Construction.Passes.Cbp.Level.cbpLevel_ok _)
        (fupLevel_ok _ _)
    (by simpa only [phaseBeta,Tile.Construction.Passes.Cbp.Level.cbpLevel] using
      beta_dom (phaseRows sel.root ⟨sel.root.content.n,by omega⟩))
    (by simpa only [cbp_fup_parity] using fupBeta_dom sel.root 0)
    (cbp_fup_couple (code := code) sel.root) _

theorem fup_pair_disjoint (sel : SourceSelection cert x u)
    (j j' : Fin 9) (h : j'.val = j.val+1) :
    List.Disjoint ((fupLevel j (sel.root.fupParity j)).cells (fupBeta sel.root j)
        sel.role.word.bits.length)
      (((fupLevel j' (sel.root.fupParity j')).cells (fupBeta sel.root j')
        sel.role.word.bits.length).map (· + up 7)) := by
  have hj : j.val < 8 := by have := j'.isLt; omega
  have he : j' = j+1 := by
    apply Fin.ext
    change j'.val = (j.val+1)%9
    omega
  rw [fup_pair_parity sel.root j j' h,he]
  exact pair_disjoint (fup_fup_ok j hj _) (fupLevel_ok _ _) (fupLevel_ok _ _)
    (fupBeta_dom sel.root j)
    (by simpa only [← he,← fup_pair_parity sel.root j j' h] using fupBeta_dom sel.root j')
    (by intro a; change (_ == _) = true; simp only [fupBeta,Root.fupWord]; simp) _

theorem ofsAt_eq (v : Position 3) : ∀ j : Nat,
    Tile.Construction.Passes.Fup.Stage.ofsAt v j =
      Position.translate (Tile.Construction.Select.Select.pos 0 (17*(j:Int)) (7*(j:Int))) v := by
  intro j
  induction j generalizing v with
  | zero => funext axis; fin_cases axis <;> simp [Tile.Construction.Passes.Fup.Stage.ofsAt,
      Position.translate,Tile.Construction.Select.Select.pos]
  | succ j ih =>
    rw [Tile.Construction.Passes.Fup.Stage.ofsAt,ih]
    funext axis
    fin_cases axis <;> simp [Position.translate,Tile.Construction.Select.Select.pos,
        Tile.Construction.Passes.Fup.Seam.V,
      Tile.Construction.Passes.Fup.PieceGenerated.pos,Tile.Checker.TreeStock.pos,Matrix.vecHead,
          Matrix.vecTail] <;> omega

/-- Exact placement of original FUP passes in the original SELECT/root frame. -/
theorem fup_frame_place (root : Root) (j : Fin 9) (q : Position 3) :
    (root.fupFrame j).place q = root.frame.place
      (Position.translate (Tile.Construction.Select.Select.pos 0
          (17*((root.content.n+2+j.val:Nat):Int))
        (7*(j.val:Int))) q) := by
  simp only [Root.fupFrame,Root.fupFirstFrame,Tile.Construction.Tower.PredSeams.frame_shift_place,
      ofsAt_eq]
  apply congrArg root.frame.place
  funext axis
  fin_cases axis <;> simp [Position.translate,Tile.Construction.Select.Select.pos,
                      Tile.Checker.TreeStock.pos,Matrix.vecHead,Matrix.vecTail] <;> omega

theorem allData_ok (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) :
    (allData sel k).OK := by
  unfold allData
  split
  · exact Tile.Construction.Passes.Cbp.Level.cbpLevel_ok _
  · exact fupLevel_ok _ _

theorem allBeta_dom (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) :
    ∀ a, allBeta sel k a ∈ (allData sel k).dom := by
  unfold allBeta allData
  split
  · exact rowBeta_dom sel _
  · exact fupBeta_dom sel.root _

theorem allCells (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) :
    cells (allLevelMoves sel k) = ((allData sel k).cells (allBeta sel k)
      sel.role.word.bits.length).map (· + allOffset sel k) := by
  have ht : cells (allLevelMoves sel k) = (cells (allRows sel k)).map (· + allOffset sel k) := by
    simp only [allLevelMoves,cells,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro m _
    apply Prod.ext
    · simp [Tile.Construction.Passes.Lift.Lift1J.P3,allOffset,Position.translate,
        Tile.Construction.Select.Select.pos,add_comm]
    · apply Prod.ext <;> simp [Tile.Construction.Passes.Lift.Lift1J.P3,allOffset,Position.translate,
        Tile.Construction.Select.Select.pos,add_comm]
  rw [ht]
  congr 1
  by_cases h : k.val < sel.root.content.n+2
  · simp only [allRows,allData,allBeta,dif_pos h]; exact rowCells sel _
  · simp only [allRows,allData,allBeta,dif_neg h]
    rw [Tile.Construction.Passes.Fup.Consistent.sourceRow_cells,fup_word_length,
        selected_root_length]

theorem shifted_disjoint {A B : List Pt} {v w : Pt} {dz : Int}
    (h : List.Disjoint A (B.map (· + up dz))) (hw : w = v + up dz) :
    List.Disjoint (A.map (· + v)) (B.map (· + w)) := by
  intro p hp hp'
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,eb⟩ := List.mem_map.mp hp'
  apply h ha
  apply List.mem_map.mpr
  refine ⟨b,hb,?_⟩
  have ee : (b+up dz)+v = a+v := by
    calc (b+up dz)+v = b+w := by rw [hw]; abel
         _ = a+v := eb.trans ea.symm
  exact add_right_cancel ee

theorem allPair (sel : SourceSelection cert x u)
    (k l : Fin (sel.root.content.n+11)) (hs : l.val = k.val+1) :
    List.Disjoint (cells (allLevelMoves sel k)) (cells (allLevelMoves sel l)) := by
  rw [allCells,allCells]
  by_cases hl : l.val < sel.root.content.n+2
  · have hk : k.val < sel.root.content.n+2 := by omega
    apply shifted_disjoint (dz := 0)
    · simp only [allData,allBeta,dif_pos hk,dif_pos hl]
      have dis := pair_disjoint (Tile.Construction.Passes.Cbp.Level.cbp_cbp_ok
          (rowOdd sel ⟨k.val,hk⟩))
        (Tile.Construction.Passes.Cbp.Level.cbpLevel_ok _)
            (Tile.Construction.Passes.Cbp.Level.cbpLevel_ok _)
        (rowBeta_dom sel ⟨k.val,hk⟩)
        (by simpa only [rowOdd_next sel ⟨k.val,hk⟩ ⟨l.val,hl⟩ hs] using rowBeta_dom sel ⟨l.val,hl⟩)
        (rowCouple sel ⟨k.val,hk⟩ ⟨l.val,hl⟩ hs) sel.role.word.bits.length
      simpa only [rowOdd_next sel ⟨k.val,hk⟩ ⟨l.val,hl⟩ hs] using dis
    · apply Prod.ext
      · rfl
      · apply Prod.ext <;> simp [allOffset,up] <;> omega
  · by_cases hk : k.val < sel.root.content.n+2
    · have hk' : k.val = sel.root.content.n+1 := by omega
      have hl' : l.val = sel.root.content.n+2 := by omega
      apply shifted_disjoint (dz := 0)
      · simpa [allData,allBeta,rowOdd,rowBeta,hk',hl'] using cbp_fup_disjoint sel
      · apply Prod.ext
        · rfl
        · apply Prod.ext <;> simp [allOffset,up] <;> omega
    · let j : Fin 9 := ⟨k.val-(sel.root.content.n+2),by omega⟩
      let j' : Fin 9 := ⟨l.val-(sel.root.content.n+2),by omega⟩
      have hj : j'.val = j.val+1 := by dsimp [j,j']; omega
      apply shifted_disjoint (dz := 7)
      · simpa only [allData,allBeta,dif_neg hk,dif_neg hl] using fup_pair_disjoint sel j j' hj
      · apply Prod.ext
        · rfl
        · apply Prod.ext <;> simp [allOffset,up] <;> omega

/-- Actual original SELECT/CBP/FUP moves lie in the same full-row chain. -/
theorem select_cbp_fup_subset (sel : SourceSelection cert x u) :
    ∀ m ∈ (selectContinuation sel ++
      (List.finRange (sel.root.content.n+1)).flatMap (phaseMoves sel.root)) ++
      (List.finRange 9).flatMap (Tile.Construction.Intake.DeliveryMoves.fupMoves sel.root),
    m ∈ placed sel.role.frame ((List.finRange (sel.root.content.n+11)).flatMap
        (allLevelMoves sel)) := by
  intro m hm
  rcases List.mem_append.mp hm with hcbp | hfup
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (select_phases_subset sel m hcbp)
    obtain ⟨k,hk,hq⟩ := List.mem_flatMap.mp hq
    apply List.mem_map.mpr
    refine ⟨q,List.mem_flatMap.mpr ⟨⟨k.val,by have := k.isLt; omega⟩,List.mem_finRange _,?_⟩,rfl⟩
    have hk' : k.val < sel.root.content.n+2 := k.isLt
    have hz : k.val-(sel.root.content.n+2) = 0 := by omega
    simpa only [allLevelMoves,allRows,dif_pos hk',hz,Nat.cast_zero,mul_zero,levelMoves] using hq
  · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hfup
    rw [Tile.Construction.Passes.Fup.Consistent.fupMoves_eq] at hm
    obtain ⟨q,hq,heq⟩ := List.mem_map.mp hm
    let k : Fin (sel.root.content.n+11) := ⟨sel.root.content.n+2+j.val,by have := j.isLt; omega⟩
    have hk : ¬k.val < sel.root.content.n+2 := by dsimp [k]; omega
    have hjk : k.val-(sel.root.content.n+2) = j.val := by dsimp [k]; omega
    apply List.mem_map.mpr
    refine ⟨(Position.translate (Tile.Construction.Select.Select.pos 0 (17*(k.val:Int))
        (7*(j.val:Int))) q.1,q.2),
      List.mem_flatMap.mpr ⟨k,List.mem_finRange _,?_⟩,?_⟩
    · simp only [allLevelMoves,allRows,dif_neg hk,hjk]
      apply List.mem_map.mpr
      exact ⟨q,hq,rfl⟩
    · rw [← heq]
      apply Prod.ext
      · rw [fup_frame_place,sel.root_frame]
      · rfl

open Tile.Construction.Passes.Fan.Level

theorem fan_word_length (root : Root) : root.fanWord.bits.length = root.word.bits.length :=
  fup_word_length root 8

theorem fan_frame_place (root : Root) (q : Position 3) :
    root.fanFrame.place q = root.frame.place
      (Position.translate (Tile.Construction.Select.Select.pos 0 (17*((root.content.n+11:Nat):Int))
          63) q) := by
  simp only [Root.fanFrame,Root.fupFirstFrame,Tile.Construction.Tower.PredSeams.frame_shift_place,
      ofsAt_eq]
  apply congrArg root.frame.place
  funext axis
  fin_cases axis <;> simp [Position.translate,Tile.Construction.Select.Select.pos,
      Tile.Checker.TreeStock.pos,
    Matrix.vecHead,Matrix.vecTail] <;> omega

theorem fan_parity (root : Root) : root.fanParity = !(root.fupParity 8) := by
  change Tile.Construction.Passes.Fup.Stage.parAt root.fupFirstParity 9 =
    !(Tile.Construction.Passes.Fup.Stage.parAt root.fupFirstParity 8)
  exact parAt_succ _ 8

theorem fup_fan_couple (root : Root) : ∀ a,
    Tile.Construction.Passes.Fup.Level.readRead (fupBeta root 8 a)
        (Tile.Construction.Passes.Fan.Consistent.fanBeta root a) = true := by
  intro a
  by_cases ha : a < root.fanWord.bits.length
  · simp only [Tile.Construction.Passes.Fup.Level.readRead,fupBeta,
      Tile.Construction.Passes.Fan.Consistent.fanBeta,dif_pos ha]
    have hb : a < (root.fupWord 8).bits.length := ha
    rw [List.getD_eq_getElem _ _ hb]
    simp only [Root.fupWord,Root.fanWord,beq_self_eq_true]
  · simp only [Tile.Construction.Passes.Fup.Level.readRead,fupBeta,
      Tile.Construction.Passes.Fan.Consistent.fanBeta,dif_neg ha]
    have hb : ¬a < (root.fupWord 8).bits.length := ha
    rw [List.getD_eq_default _ false (Nat.le_of_not_gt hb)]
    rfl

theorem fup_fan_disjoint (sel : SourceSelection cert x u) (bay : Fin 3) :
    List.Disjoint ((fupLevel 8 (sel.root.fupParity 8)).cells (fupBeta sel.root 8)
      sel.role.word.bits.length)
      (((fanLevel sel.root.fanParity bay).cells (Tile.Construction.Passes.Fan.Consistent.fanBeta
          sel.root)
        sel.role.word.bits.length).map (· + up 7)) := by
  rw [fan_parity]
  exact pair_disjoint (β := fupBeta sel.root 8) (β' :=
      Tile.Construction.Passes.Fan.Consistent.fanBeta sel.root)
    (fup_fan_ok _ bay) (fupLevel_ok _ _) (fanLevel_ok _ _)
    (fupBeta_dom sel.root 8)
    (by simpa only [fan_parity] using Tile.Construction.Passes.Fan.Consistent.fanBeta_dom sel.root
            bay)
    (fup_fan_couple sel.root) _

theorem deliveryData_ok (sel : SourceSelection cert x u) (bay : Fin 3)
    (k : Fin (sel.root.content.n+12)) : (deliveryData sel bay k).OK := by
  unfold deliveryData
  split
  · exact allData_ok sel _
  · exact fanLevel_ok _ _

theorem deliveryBeta_dom (sel : SourceSelection cert x u) (bay : Fin 3)
    (k : Fin (sel.root.content.n+12)) :
    ∀ a, deliveryBeta sel k a ∈ (deliveryData sel bay k).dom := by
  unfold deliveryBeta deliveryData
  split
  · exact allBeta_dom sel _
  · exact Tile.Construction.Passes.Fan.Consistent.fanBeta_dom sel.root bay

theorem deliveryCells (sel : SourceSelection cert x u) (bay : Fin 3)
    (k : Fin (sel.root.content.n+12)) :
    cells (deliveryLevelMoves sel bay k) =
      ((deliveryData sel bay k).cells (deliveryBeta sel k) sel.role.word.bits.length).map
        (· + deliveryOffset sel k) := by
  by_cases h : k.val < sel.root.content.n+11
  · simp only [deliveryLevelMoves,deliveryData,deliveryBeta,deliveryOffset,dif_pos h]
    exact allCells sel _
  · simp only [deliveryLevelMoves,deliveryData,deliveryBeta,deliveryOffset,dif_neg h]
    have ht : cells ((Tile.Construction.Passes.Fan.Consistent.sourceRow sel.root bay).map fun m =>
        (Position.translate (Tile.Construction.Select.Select.pos 0 (17*(k.val:Int)) 63) m.1,m.2)) =
        (cells (Tile.Construction.Passes.Fan.Consistent.sourceRow sel.root bay)).map
            (· + ((0,17*(k.val:Int),63):Pt)) := by
      simp only [cells,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro m _
      apply Prod.ext
      · simp [Tile.Construction.Passes.Lift.Lift1J.P3,Position.translate,
          Tile.Construction.Select.Select.pos,add_comm]
      · apply Prod.ext <;> simp [Tile.Construction.Passes.Lift.Lift1J.P3,Position.translate,
          Tile.Construction.Select.Select.pos,add_comm]
    rw [ht,Tile.Construction.Passes.Fan.Consistent.sourceRow_cells,fan_word_length,
        selected_root_length]

theorem deliveryPair (sel : SourceSelection cert x u) (bay : Fin 3)
    (k l : Fin (sel.root.content.n+12)) (hs : l.val=k.val+1) :
    List.Disjoint (cells (deliveryLevelMoves sel bay k))
        (cells (deliveryLevelMoves sel bay l)) := by
  by_cases hl : l.val < sel.root.content.n+11
  · have hk : k.val < sel.root.content.n+11 := by omega
    simp only [deliveryLevelMoves,dif_pos hk,dif_pos hl]
    exact allPair sel _ _ hs
  · have hk : k.val < sel.root.content.n+11 := by have := l.isLt; omega
    have hk' : k.val = sel.root.content.n+10 := by have := l.isLt; omega
    have hl' : l.val = sel.root.content.n+11 := by have := l.isLt; omega
    rw [deliveryCells,deliveryCells]
    apply shifted_disjoint (dz := 7)
    · simpa [deliveryData,deliveryBeta,allData,allBeta,hk',hl'] using fup_fan_disjoint sel bay
    · apply Prod.ext
      · simp [deliveryOffset,hk,hl,allOffset,up]
      · apply Prod.ext <;> simp [deliveryOffset,hk,hl,allOffset,up] <;> omega

theorem delivery_levels_nodup (sel : SourceSelection cert x u) (bay : Fin 3) :
    ((List.finRange (sel.root.content.n+12)).flatMap fun k =>
        cells (deliveryLevelMoves sel bay k)).Nodup := by
  let ls := (List.finRange (sel.root.content.n+12)).map fun k =>
      (k.val,cells (deliveryLevelMoves sel bay k))
  have each : ∀ v ∈ ls, v.2.Nodup ∧ ∀ p ∈ v.2, InLevel v.1 p := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    rw [deliveryCells]
    refine ⟨(LevelData.cells_nodup (deliveryData_ok sel bay k) (deliveryBeta_dom sel bay k) _).map
        ?_,?_⟩
    · intro a b hab; exact add_right_cancel hab
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have hL : 1 ≤ sel.role.word.bits.length := by have := sel.role.column.isLt; omega
      obtain ⟨a,ha,r,hr,rfl⟩ := LevelData.cells_box (deliveryData_ok sel bay k)
        (deliveryBeta_dom sel bay k) hL hq
      rcases hr with ⟨_,_,hylo,hyhi,_⟩
      by_cases hh : k.val < sel.root.content.n+11
      · simp only [InLevel,deliveryOffset,dif_pos hh,allOffset,X]
        dsimp
        omega
      · simp only [InLevel,deliveryOffset,dif_neg hh,X]
        dsimp
        omega
  have chain : List.IsChain (fun v w => w.1=v.1+1 ∧ List.Disjoint v.2 w.2) ls := by
    refine List.isChain_iff_getElem.mpr fun i hi => ?_
    simp only [ls,List.length_map,List.length_finRange] at hi
    simp only [ls,List.getElem_map,List.getElem_finRange]
    exact ⟨rfl,deliveryPair sel bay ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl⟩
  simpa only [ls,List.flatMap_map,Function.comp_def] using (nodup_levels ls each chain).1

/-- The original full SELECT and dispatch row chain toward a bay has distinct positions. -/
theorem delivery_full_positions_nodup (sel : SourceSelection cert x u) (bay : Fin 3) :
    ((placed sel.role.frame ((List.finRange (sel.root.content.n+12)).flatMap
      (deliveryLevelMoves sel bay))).map Prod.fst).Nodup := by
  apply Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup
  have hc : (cells ((List.finRange (sel.root.content.n+12)).flatMap
      (deliveryLevelMoves sel bay))).Nodup := by
    simpa only [cells,List.map_flatMap] using delivery_levels_nodup sel bay
  have hp : ((((List.finRange (sel.root.content.n+12)).flatMap (deliveryLevelMoves sel bay)).map
      Prod.fst).map
      Tile.Construction.Passes.Lift.Lift1J.P3).Nodup := by
          simpa only [cells,List.map_map,Function.comp_def] using hc
  exact hp.of_map

/-- Every move of the actual original delivery belongs to that unchanged full-tile chain. -/
theorem delivery_subset (sel : SourceSelection cert x u) (bay : Fin 3) :
    ∀ m ∈ delivery sel bay,
    m ∈ placed sel.role.frame ((List.finRange (sel.root.content.n+12)).flatMap
        (deliveryLevelMoves sel bay)) := by
  intro m hm
  have hm' : m ∈ (selectContinuation sel ++
      (List.finRange (sel.root.content.n+1)).flatMap (phaseMoves sel.root)) ++
      (List.finRange 9).flatMap (Tile.Construction.Intake.DeliveryMoves.fupMoves sel.root) ∨
      m ∈ Tile.Construction.Intake.DeliveryMoves.fanMoves sel.root bay := by
    simpa only [delivery,trunkMoves,List.mem_append,or_assoc] using hm
  rcases hm' with hbefore | hfan
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (select_cbp_fup_subset sel m hbefore)
    obtain ⟨k,hk,hq⟩ := List.mem_flatMap.mp hq
    apply List.mem_map.mpr
    refine ⟨q,List.mem_flatMap.mpr ⟨⟨k.val,by have := k.isLt; omega⟩,List.mem_finRange _,?_⟩,rfl⟩
    simpa only [deliveryLevelMoves,dif_pos k.isLt] using hq
  · rw [Tile.Construction.Passes.Fan.Consistent.fanMoves_eq] at hfan
    obtain ⟨q,hq,heq⟩ := List.mem_map.mp hfan
    let k : Fin (sel.root.content.n+12) := ⟨sel.root.content.n+11,by omega⟩
    have hk : ¬k.val < sel.root.content.n+11 := by dsimp [k]; omega
    apply List.mem_map.mpr
    refine ⟨(Position.translate (Tile.Construction.Select.Select.pos 0 (17*(k.val:Int)) 63) q.1,
        q.2),
      List.mem_flatMap.mpr ⟨k,List.mem_finRange _,?_⟩,?_⟩
    · simp only [deliveryLevelMoves,dif_neg hk]
      apply List.mem_map.mpr
      exact ⟨q,hq,rfl⟩
    · rw [← heq]
      apply Prod.ext
      · rw [fan_frame_place,sel.root_frame]
      · rfl

end

end Tile.Construction.Select.TrunkConsistent



end

-- source: Tile.Construction.Select.StationSite
section

set_option autoImplicit false

namespace Tile.Construction.Select.StationSite

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData CbpColumn)

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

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

end Selection

/-- **Same-site identity on the SELECT/dispatch delivery.** An old owner-`x` SELECT station at
the site of a move of `delivery sel bay` is that move. -/
theorem station_delivery_site (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryMoves.delivery sel bay, r.position = a.1 →
        (r.position, r.tile) = a := by
  intro a ha hpos
  exact List.inj_on_of_nodup_map
      (Tile.Construction.Select.TrunkConsistent.delivery_full_positions_nodup sel bay)
    (station_chain_mem cert sel bay hreg hsender)
        (Tile.Construction.Select.TrunkConsistent.delivery_subset sel bay a ha)
    hpos

/-- The same in membership form for the delivery prefix. -/
theorem station_mem_pre_of_delivery (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) (a : Tile.Construction.Intake.DeliveryLinks.Move)
    (ha : a ∈ Tile.Construction.Intake.DeliveryMoves.delivery sel bay) (hpos : r.position = a.1) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  rw [station_delivery_site cert sel bay hreg hsender a ha hpos]
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre
  exact List.mem_append_left _ ha

end

end Tile.Construction.Select.StationSite



end

-- source: Tile.Construction.Select.StationOnPre
section

set_option autoImplicit false

namespace Tile.Construction.Select.StationOnPre

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

open Tile.Construction.Model.ServiceInstallLayout (rotSide)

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

/-- **An owner-`x` SELECT station at a site of the delivery prefix has its move in it.** -/
theorem station_pre_site (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (a : Tile.Construction.Intake.DeliveryLinks.Move) (ha : a ∈
        Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)
    (hpos : r.position = a.1) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre at ha
  rcases List.mem_append.mp ha with hd | harm
  · exact Tile.Construction.Select.StationSite.station_mem_pre_of_delivery cert sel bay fork hreg
      hsender a hd hpos
  · exact absurd hpos.symm (arm_ne_station cert sel bay fork hreg hsender a harm)

/-- **AMB-PA (SELECT stations), assembler form.** Every actual old occurrence whose registered
source is an owner-`x` SELECT station and whose site is a site of `pre sel bay fork` has its
placed move in `pre sel bay fork`. -/
theorem selectStation_mem_pre_proof (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hown : (cert.ancestry.registration o).source.owner = x)
    (a : Tile.Construction.Intake.DeliveryLinks.Move) (ha : a ∈
        Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)
    (hsite : (cert.history.placement o).position = a.1) :
    ((cert.history.placement o).position, (cert.history.placement o).tile) ∈
      Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  have hsender : r.word.sender = x := by rw [hreg] at hown; exact hown
  have hnode := (cert.ancestry.registration o).node_eq
  rw [hreg] at hnode
  change (r.position, r.tile) = _ at hnode
  rw [← hnode]
  have hpos : r.position = a.1 := (congrArg Prod.fst hnode).trans hsite
  exact station_pre_site cert sel bay fork hreg hsender a ha hpos

end

end Tile.Construction.Select.StationOnPre



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.StationOnPre in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef) in
open Tile.Construction.Model.ServiceInstallLayout (rotSide) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hown : (cert.ancestry.registration o).source.owner = x)
    (a : Tile.Construction.Intake.DeliveryLinks.Move) (ha : a ∈
        Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)
    (hsite : (cert.history.placement o).position = a.1),
    ((cert.history.placement o).position, (cert.history.placement o).tile) ∈
      Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork :=
  @Tile.Construction.Select.StationOnPre.selectStation_mem_pre_proof
end
