-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.OutLevel.fan_out_ok_false_0_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:17:28.366402+00:00
-- url     : https://prove2.me/submissions/cde76790-29b6-4bbf-b603-995574a3c3d0

import Definitions.hex_9b.hex_b6.Def_Tile_Construction_Passes_Fan_Level
import Definitions.hex_a4.hex_40.Def_Tile_Construction_Passes_Fan_OutLevel
import Mathlib.Tactic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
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
import Mathlib.Data.String.Basic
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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Result
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Internal.Linear
import Init.Data.String.Lemmas.Splits
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.System.IO
import Init.Util
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.List.Monad
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- The polyline through `a, b, …`: `a`, the segment to `b`, then the polyline from `b` without
its first cell (the recursive form of the source geometries' `polyline`). -/
theorem polyline_cons_cons (a b : Pt) (rest : List Pt) :
    polyline (a :: b :: rest) = a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 := rfl

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Passes.Cbp.GridNodup
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.GridNodup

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

theorem mem_dropWhile_or {p : Pt3 → Bool} :
    ∀ (l : List Pt3) (c : Pt3), c ∈ l → p c = true ∨ c ∈ l.dropWhile p
  | [], _, h => by simp at h
  | a :: l, c, h => by
    cases ha : p a with
    | false =>
      simp only [List.dropWhile, ha]
      exact Or.inr h
    | true =>
      simp only [List.dropWhile, ha]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ha
      · exact mem_dropWhile_or l c h

/-- **Soundness of the cover check.** -/
theorem coverB_sound : ∀ (bs : List Box) (cs : List Pt3), coverB bs cs = true →
    ∀ c ∈ cs, ∃ b ∈ bs, inBoxB b c = true
  | [], cs, h, c, hc => by
    cases cs with
    | nil => simp at hc
    | cons _ _ => simp [coverB] at h
  | b :: bs, cs, h, c, hc => by
    simp only [coverB] at h
    rcases mem_dropWhile_or cs c hc with hb | hd
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨b', hb', hc'⟩ := coverB_sound bs _ h c hd
      exact ⟨b', by simp [hb'], hc'⟩

theorem cover_of_coverB {S : List Box} {L : List Pt3} (h : coverB S L = true) : Cover L S :=
  coverB_sound S L h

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

/-- The cover of a list by its own straight runs, checked. -/
theorem cover_segsOf {L : List Pt3} (h : coverB (segsOf L) L = true) : Cover L (segsOf L) :=
  cover_of_coverB h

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

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline cover_polyline)

open Tile.Geometry.Segments (axisSegment polyFrom)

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

-- source: Tile.Construction.Passes.Fan.Level
section

set_option autoImplicit false

set_option Elab.async false

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

/-- The cells of a station are the source station positions of the transition's written bits
(`Tile.Construction.Passes.Fan.Positions.stationPiece_positions`): the control state enters only
through `output s b`. -/
theorem pts_stationPiece (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    pts (Tile.Construction.Passes.Fan.Station.stationPiece p s b) =
      (Tile.Construction.Passes.Fan.Positions.stationPositions p b
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b)).map toPt := by
  rw [← Tile.Construction.Passes.Fan.Positions.stationPiece_positions, List.map_map]
  rfl

end Tile.Construction.Passes.Fan.Level

namespace Tile.Construction.Passes.Fan.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Tile.Checker.SegmentBoxes (Box Cover inBoxB inBoxB_segBox segBox segBox_left cornerBoxes cover_polyline segsOf cover_segsOf apartAllB ne_shift_of_covers)

theorem disjB_of_covers {A B : List Pt} {S T : List Box} {v : Pt} (hA : Cover A S) (hB : Cover B T)
    (h : apartAllB S T v = true) : disjB A B v = true :=
  Tile.Construction.Passes.Cbp.GridNodup.disjB_of_forall fun _ ha _ hb => ne_shift_of_covers hA hB
    h ha hb

/-- The FAN geometry's `axisSegment` is the library one (same body). -/
theorem axisSegment_eq (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b =
        Tile.Checker.SegmentBoxes.axisSegment
      a b := rfl

/-- The FAN geometry's `polyline` is the library one. -/
theorem polyline_eq : ∀ xs : List Pt,
    Tile.Construction.Passes.Fan.StructuralGuide.polyline xs = Tile.Checker.SegmentBoxes.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [Tile.Geometry.Segments.polyline_cons_cons]
    simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
    rw [axisSegment_eq, polyline_eq (b :: rest)]

/-- **A FAN polyline lies in the boxes of its corner segments.** -/
theorem cover_fpolyline (xs : List Pt) :
    Cover (Tile.Construction.Passes.Fan.StructuralGuide.polyline xs) (cornerBoxes xs) := by
  rw [polyline_eq]
  exact cover_polyline xs

/-- A single cell in its point box. -/
theorem inBoxB_of_eq {a c : Pt} (h : c = a) : inBoxB (segBox a a) c = true := by
  rw [h]
  exact segBox_left a a

theorem toPt_pos (q : Pt) : toPt (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2) = q := by
  obtain ⟨x, y, z⟩ := q
  simp [toPt, Tile.Checker.TreeStock.pos]

theorem mem_pts {α : Type} {l : List (Position 3 × α)} {q : Pt} :
    q ∈ pts l ↔ ∃ m ∈ l, toPt m.1 = q := by
  simp [pts]

/-- The cells of a serial piece are its points. -/
theorem serial_sub (xs : List Pt) (pr : Pt) (inc : _) (edge : _) (fp : _)
    (m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 _) (hm : m ∈
      Tile.Construction.Passes.Fan.Route.serialPiece xs pr inc edge fp) :
    toPt m.1 ∈ xs := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  simp only
  rw [toPt_pos]
  exact List.getElem_mem _

/-- **The head prefix and the bay gate lie in the head's corner boxes**, for every bay at once. -/
theorem cover_Fst (p : Bool) (bay : Fin 3) : Cover (fanLevel p bay).Fst (segsFst bay) := by
  intro q hq
  simp only [fanLevel, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · obtain ⟨m, hm, rfl⟩ := mem_pts.mp hq
    have hm' := List.mem_of_mem_take hm
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead, List.mem_map] at hm'
    obtain ⟨i, -, rfl⟩ := hm'
    simp only
    rw [toPt_pos]
    have hmem : Tile.Construction.Passes.Fan.Route.point
      (Tile.Construction.Passes.Fan.Route.headPoints (-1)) i ∈
        Tile.Construction.Passes.Fan.StructuralGuide.polyline headCs := List.getElem_mem _
    obtain ⟨s, hs, hin⟩ := cover_fpolyline headCs _ hmem
    exact ⟨s, List.mem_append_left _ hs, hin⟩
  · exact ⟨segBox (gate bay) (gate bay), List.mem_append_right _ (List.mem_singleton.mpr rfl),
      segBox_left _ _⟩

/-- The west run of a route segment at column `x`: 30 cells `(x - 2 - i, 8, 5)`. -/
theorem west_cover (p : Bool) (x : ℤ) (m : Position 3 ×
  Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 _)
    (hm : m ∈ Tile.Construction.Passes.Fan.Route.westRoutePiece p x) :
    inBoxB (segBox (x - 2, 8, 5) (x - 31, 8, 5)) (toPt m.1) = true := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  have hi := i.isLt
  have e : toPt (Tile.Checker.TreeStock.pos (x - 2 - (i.val : Int)) 8 5) = (x - 2 - (i.val :
    Int), 8, 5) :=
    toPt_pos (x - 2 - (i.val : Int), 8, 5)
  change inBoxB _ (toPt (Tile.Checker.TreeStock.pos (x - 2 - (i.val : Int)) 8 5)) = true
  rw [e]
  apply inBoxB_segBox
  · change (x - 2 ≤ x - 2 - (i.val : Int) ∧ x - 2 - (i.val : Int) ≤ x - 31) ∨
      (x - 31 ≤ x - 2 - (i.val : Int) ∧ x - 2 - (i.val : Int) ≤ x - 2)
    omega
  · exact Tile.Checker.SegmentBoxes.between_left _ _
  · exact Tile.Checker.SegmentBoxes.between_left _ _

theorem cover_segment (p first : Bool) :
    Cover (pts (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1)) (segsSeg first) := by
  intro q hq
  obtain ⟨m, hm, rfl⟩ := mem_pts.mp hq
  simp only [Tile.Construction.Passes.Fan.Route.segmentPiece, List.mem_append,
    List.mem_singleton] at hm
  have hx : Tile.Construction.Passes.Fan.Route.routeColumn 1 = 31 := by
    simp [Tile.Construction.Passes.Fan.Route.routeColumn]
  rcases hm with (hm | hm) | rfl
  · simp only [Tile.Construction.Passes.Fan.Route.lowerPiece] at hm
    have h := serial_sub _ _ _ _ _ m hm
    rw [hx] at h
    obtain ⟨s, hs, hin⟩ := cover_fpolyline _ _ h
    exact ⟨s, List.mem_append_left _ hs, hin⟩
  · have h := west_cover p _ m hm
    rw [hx] at h
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, h⟩
  · refine ⟨segBox (31 - 32, 8, 5) (31 - 32, 8, 5),
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)),
        inBoxB_of_eq ?_⟩
    rw [hx]
    exact toPt_pos (31 - 32, 8, 5)

theorem cover_NL (p : Bool) (bay : Fin 3) : Cover (fanLevel p bay).NL (segsSeg false) := by
  simpa only [fanLevel] using cover_segment p false

theorem cover_Lst (p : Bool) (bay : Fin 3) : Cover (fanLevel p bay).Lst segsLst := by
  intro q hq
  obtain ⟨m, hm, rfl⟩ := mem_pts.mp hq
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset, List.mem_map] at hm
  obtain ⟨m0, hm0, rfl⟩ := hm
  simp only [List.mem_append, List.mem_singleton] at hm0
  rcases hm0 with (hm0 | rfl) | hm0
  · simp only [Tile.Construction.Passes.Fan.Route.tailPiece] at hm0
    have h := List.mem_of_mem_dropLast (serial_sub _ _ _ _ _ m0 hm0)
    obtain ⟨s, hs, hin⟩ := cover_fpolyline tailCs _ (by simpa [tailCs] using h)
    exact ⟨s, List.mem_append_left _ (List.mem_append_left _ hs), hin⟩
  · exact ⟨segBox (31, 8, 5) (31, 8, 5),
      List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
      inBoxB_of_eq (by
        exact toPt_pos (31, 8, 5))⟩
  · obtain ⟨s, hs, hin⟩ := cover_segment p true (toPt m0.1) (mem_pts.mpr ⟨m0, by simpa using
    hm0, rfl⟩)
    exact ⟨s, List.mem_append_right _ hs, hin⟩

/-- The straight-run boxes of the readers, stores and returns (short literal lists, one `coverB`
check per case). -/
theorem cover_readers (b : Bool) :
    Cover ((Tile.Construction.Passes.Fan.Positions.readerPositions b).map toPt)
      (segsOf ((Tile.Construction.Passes.Fan.Positions.readerPositions b).map toPt)) := by
  cases b <;> exact cover_segsOf (by decide +kernel)

theorem cover_stores (p b w : Bool) :
    Cover ((Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b w).map toPt)
      (segsOf ((Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b w).map toPt)) := by
  cases p <;> cases b <;> cases w <;> exact cover_segsOf (by decide +kernel)

theorem cover_returns (p w : Bool) :
    Cover ((Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p w).map toPt)
      (segsOf ((Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p w).map toPt)) := by
  cases p <;> cases w <;> exact cover_segsOf (by decide +kernel)

theorem guidePoints_eq : Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
    Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCs := rfl

/-- **A station lies in the boxes of its excursion and guide corners and of its short literal
parts.** -/
theorem cover_S (p : Bool) (bay : Fin 3) (d : Bits) : Cover ((fanLevel p bay).S d) (segsS p d) := by
  intro q hq
  have hq' : q ∈ (Tile.Construction.Passes.Fan.Positions.stationPositions p d.1
      (Tile.Construction.Passes.Fan.StructuralMachine.output (repState d.2.2) d.1)).map toPt := by
    rw [← pts_stationPiece]
    exact hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq'
  simp only [Tile.Construction.Passes.Fan.Positions.stationPositions, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | rfl
  · obtain ⟨s, hs, hin⟩ := cover_readers _ (toPt x) (List.mem_map_of_mem hx)
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_append_left _ <| List.mem_append_left _ hs, hin⟩
  · obtain ⟨s, hs, hin⟩ := cover_stores _ _ _ (toPt x) (List.mem_map_of_mem hx)
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_append_left _ (List.mem_append_right _ hs), hin⟩
  · simp only [Tile.Construction.Passes.Fan.Positions.excursionPositions, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rw [toPt_pos]
    have hmem : Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint _ i ∈
        Tile.Construction.Passes.Fan.StructuralGuide.polyline
          (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners _) :=
      List.getElem_mem _
    obtain ⟨s, hs, hin⟩ := cover_fpolyline _ _ hmem
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _
      (List.mem_append_right _ hs), hin⟩
  · obtain ⟨s, hs, hin⟩ := cover_returns _ _ (toPt x) (List.mem_map_of_mem hx)
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ (List.mem_append_right _ hs), hin⟩
  · simp only [Tile.Construction.Passes.Fan.Positions.guidePositions, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rw [toPt_pos]
    have hmem : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i ∈
        Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCs := by
      rw [← guidePoints_eq]
      exact List.getElem_mem _
    obtain ⟨s, hs, hin⟩ := cover_fpolyline _ _ hmem
    exact ⟨s, List.mem_append_left _ (List.mem_append_right _ hs), hin⟩
  · exact ⟨segBox (31, 1, 0) (31, 1, 0), List.mem_append_right _ (List.mem_singleton.mpr rfl),
      inBoxB_of_eq (by
        exact toPt_pos (31, 1, 0))⟩

/-- `fanLevel p bay` has the domain `fanDom` (a dependency named only inside the macro `fan_out_close`). -/
theorem fanLevel_dom (p : Bool) (bay : Fin 3) : (fanLevel p bay).dom = fanDom := rfl

end Tile.Construction.Passes.Fan.Level.Boxes

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Cbp.Level (toPt)

open Boxes

end Tile.Construction.Passes.Fan.Level



end

-- source: Tile.Construction.Passes.Fan.OutLevel
section

set_option autoImplicit false

set_option Elab.async false

namespace Tile.Construction.Passes.Fan.OutLevel

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Fan.Level (fanLevel)

open Tile.Construction.Passes.Cbp.Level (cbpLevel cbpGeom)

open Tile.Construction.Passes.Fan.Level.Boxes renaming
  cover_S → fanCoverS, cover_Fst → fanCoverFst,
  cover_NL → fanCoverNL, cover_Lst → fanCoverLst 
open Tile.Construction.Passes.Cbp.Level.Boxes renaming
  cover_S → cbpCoverS, cover_Fst → cbpCoverFst,
  cover_NL → cbpCoverNL, cover_Lst → cbpCoverLst 

theorem pairLeft_of {D D' : LevelData} {dz : ℤ}
    (hA : (D.dom.all fun d => D'.dom.all fun d' => disjB (D.S d) (D'.S d') (V (-1) dz)) = true)
    (hB : (D.dom.all fun d => disjB (D.S d) D'.NL (V (-1) dz) && disjB (D.S d) D'.Fst (V (-1) dz)) =
        true)
    (hC : (D'.dom.all fun d' => disjB D.Lst (D'.S d') (V (-1) dz) &&
        disjB D.NL (D'.S d') (V (-1) dz)) = true)
    (hX : (disjB D.Lst D'.NL (V (-1) dz) && disjB D.Lst D'.Fst (V (-1) dz) &&
        disjB D.NL D'.NL (V (-1) dz) &&
      disjB D.NL D'.Fst (V (-1) dz)) = true) :
    pairLeft D D' dz = true := by
  unfold pairLeft
  rw [hA, hB, hC]
  exact hX

theorem all_fanDom {P : Bits → Bool} (h0 : P (false, false, 0) = true)
    (h1 : P (false, false, 1) = true)
    (h2 : P (false, false, 2) = true) (h3 : P (true, false, 0) = true)
        (h4 : P (true, false, 1) = true)
    (h5 : P (true, false, 2) = true) : Tile.Construction.Passes.Fan.Level.fanDom.all P = true := by
  unfold Tile.Construction.Passes.Fan.Level.fanDom
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_true]

theorem all_cbpDom {P : Bits → Bool} (h0 : P (false, false, 0) = true)
    (h1 : P (false, true, 0) = true)
    (h2 : P (true, false, 0) = true) (h3 : P (true, true, 0) = true) :
        Tile.Construction.Passes.Cbp.Level.cbpDom.all P = true := by
  unfold Tile.Construction.Passes.Cbp.Level.cbpDom
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, Bool.and_true]

theorem fan_out_ok_false_0_2_same_0 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 0) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_same_1 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 1) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_same_2 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 2) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_same_3 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 0) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_same_4 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 1) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_same_5 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 2) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_rest :
    pairSameRest (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_right :
    pairRight (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftA_0 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftA_1 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftA_2 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftA_3 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftA_4 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftA_5 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftB_0 :
    (disjB ((fanLevel false 0).S (false, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (false, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftB_1 :
    (disjB ((fanLevel false 0).S (false, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (false, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftB_2 :
    (disjB ((fanLevel false 0).S (false, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (false, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftB_3 :
    (disjB ((fanLevel false 0).S (true, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (true, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftB_4 :
    (disjB ((fanLevel false 0).S (true, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (true, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftB_5 :
    (disjB ((fanLevel false 0).S (true, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (true, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftC_0 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftC_1 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftC_2 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftC_3 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_leftX :
    (disjB (fanLevel false 0).Lst (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
        disjB (fanLevel false 0).Lst (cbpGeom (!false)).Fst
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 0).NL (cbpGeom (!false)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 2)) && disjB (fanLevel false 0).NL
          (cbpGeom (!false)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  (simp only [pairSameAt, pairSameRest, pairRight, pairLeft, Tile.Construction.Passes.Cbp.Level.cbpGeom_eq, Bool.and_eq_true, List.all_cons,
     List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Tile.Construction.Passes.Fan.Level.Boxes.fanLevel_dom, Tile.Construction.Passes.Fan.Level.fanDom,
     Tile.Construction.Passes.Cbp.Level.cbpLevel_dom, Tile.Construction.Passes.Cbp.Level.cbpDom]
   repeat' apply And.intro
   all_goals first
     | exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)
     | (left; decide +kernel)
     | (right; exact Tile.Construction.Passes.Fan.Level.Boxes.disjB_of_covers (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by first | with_reducible exact fanCoverS _ _ _ | with_reducible exact fanCoverFst _ _ | with_reducible exact fanCoverNL _ _ | with_reducible exact fanCoverLst _ _ | with_reducible exact cbpCoverS _ _ | with_reducible exact cbpCoverFst _ | with_reducible exact cbpCoverNL _ | with_reducible exact cbpCoverLst _) (by decide +kernel)))

theorem fan_out_ok_false_0_2_left :
    pairLeft (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true :=
  pairLeft_of (D := (fanLevel false 0)) (D' := (cbpGeom (!false)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 2)
    (all_fanDom fan_out_ok_false_0_2_leftA_0 fan_out_ok_false_0_2_leftA_1
      fan_out_ok_false_0_2_leftA_2 fan_out_ok_false_0_2_leftA_3 fan_out_ok_false_0_2_leftA_4
      fan_out_ok_false_0_2_leftA_5)
    (all_fanDom fan_out_ok_false_0_2_leftB_0 fan_out_ok_false_0_2_leftB_1
      fan_out_ok_false_0_2_leftB_2 fan_out_ok_false_0_2_leftB_3 fan_out_ok_false_0_2_leftB_4
      fan_out_ok_false_0_2_leftB_5)
    (all_cbpDom fan_out_ok_false_0_2_leftC_0 fan_out_ok_false_0_2_leftC_1
      fan_out_ok_false_0_2_leftC_2 fan_out_ok_false_0_2_leftC_3)
    fan_out_ok_false_0_2_leftX

theorem fan_out_ok_false_0_2_proof :
    pairOK (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_0_2_rest
    fan_out_ok_false_0_2_right fan_out_ok_false_0_2_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_0_2_same_0, fan_out_ok_false_0_2_same_1, fan_out_ok_false_0_2_same_2,
    fan_out_ok_false_0_2_same_3, fan_out_ok_false_0_2_same_4, fan_out_ok_false_0_2_same_5]

end Tile.Construction.Passes.Fan.OutLevel



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.OutLevel in
open Tile.Construction.Passes.Cbp.GridNodup in
open Tile.Construction.Passes.Fan.Level (fanLevel) in
open Tile.Construction.Passes.Cbp.Level (cbpLevel cbpGeom) in
theorem solution :
    pairOK (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
    (couple 2) = true :=
  @Tile.Construction.Passes.Fan.OutLevel.fan_out_ok_false_0_2_proof
end
