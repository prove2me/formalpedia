-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.PrefixIndexed.source_nodup
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-24T14:16:04.050854+00:00
-- url     : https://prove2.me/submissions/8a91eb61-dde7-4256-bbdd-b43891ef5894

import Definitions.hex_0c.hex_58.Def_Tile_Construction_Passes_Delay_StageGeometry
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
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Chain

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

theorem prefixPiece_positions (μ : Mode) (p : Parity) (k : DKey) :
    (prefixPiece μ p k 31 0).map Prod.fst = serialPrefixPositions k := by
  simp [prefixPiece,serialPrefixPositions,pointPosition,List.map_map,Function.comp_def]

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

-- source: Tile.Construction.Passes.Delay.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (cleanAfter cleanCorners)

/-- An interpolated axis segment never repeats a point: its varying
coordinate is an injective affine function of the range index. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  simp only [axisSegment]
  split_ifs <;> apply List.Nodup.map _ List.nodup_range <;>
    intro i j h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem natAbs_nonpos (z : Int) (hz : z ≤ 0) :
    (z.natAbs : Int) = -z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]

/-- A signed unit-step index lies in its source-open integer interval. -/
theorem step_mem (a b : Int) (i : Nat) (hi : i < (b-a).natAbs) :
    InSegment a b (a + (if 0 < b-a then 1 else -1) * ((i+1 : Nat) : Int)) := by
  have hiZ : (i : Int) < ((b-a).natAbs : Int) := by omega
  by_cases hp : 0 < b-a
  · rw [Int.natAbs_of_nonneg (show 0 ≤ b-a by omega)] at hiZ
    simp only [if_pos hp, one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inl ⟨by omega, by omega⟩
  · rw [natAbs_nonpos (b-a) (by omega)] at hiZ
    simp only [if_neg hp, neg_one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inr ⟨by omega, by omega⟩

/-- Membership is bounded on the varying coordinate, with the other two
coordinates fixed. The source endpoint is excluded even on descending runs. -/
theorem axisSegment_mem (a b q : Pt) (hq : q ∈ axisSegment a b) :
    if a.1 ≠ b.1 then q.2 = a.2 ∧ InSegment a.1 b.1 q.1
    else if a.2.1 ≠ b.2.1 then
      q.1 = a.1 ∧ q.2.2 = a.2.2 ∧ InSegment a.2.1 b.2.1 q.2.1
    else q.1 = a.1 ∧ q.2.1 = a.2.1 ∧ InSegment a.2.2 b.2.2 q.2.2 := by
  by_cases hx : a.1 = b.1
  · by_cases hy : a.2.1 = b.2.1
    · simp only [axisSegment, ← hx, ← hy, sub_self, ne_eq, not_true_eq_false,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.2 b.2.2 i (List.mem_range.mp hi)
    · have hy' : b.2.1 - a.2.1 ≠ 0 := by omega
      simp only [axisSegment, ← hx, sub_self, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hq
      rw [if_pos hy'] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.1 b.2.1 i (List.mem_range.mp hi)
  · have hx' : b.1 - a.1 ≠ 0 := by omega
    simp only [axisSegment, bne_iff_ne] at hq
    rw [if_pos hx'] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    simpa [hx] using step_mem a.1 b.1 i (List.mem_range.mp hi)

/-- The common reset tail is simple for either permitted starting height.
The proof compares the three symbolic segment interiors. -/
theorem tail_nodup (x y z : Int) (hz : 0 ≤ z ∧ z ≤ 1) :
    (polyline [(x,y+2,z), (x,y+2,5), (x+1,y+2,5), (x+1,y+8,5)]).Nodup := by
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, List.disjoint_append_left, true_and]
  repeat' constructor
  all_goals first
  | (intro hm
     have hb := axisSegment_mem _ _ _ hm
     simp_all [InSegment] <;> omega)

  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hb := axisSegment_mem _ _ _ hq
     have hc := axisSegment_mem _ _ _ hr
     simp_all [InSegment] <;> omega)

/-- The final excursion is simple for every permitted deposit height.
The final-key invariant has already fixed its bit and first-pass flags. -/
theorem final_excursion_nodup (v : Int) (hv : 1 ≤ v ∧ v ≤ 17) :
    (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v true
        false true)).Nodup := by
  dsimp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners]
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, List.disjoint_append_left, true_and]
  repeat' constructor
  all_goals first
  | (intro hm
     have hb := axisSegment_mem _ _ _ hm
     clear hm
     norm_num at hb <;>
     (try split_ifs at hb) <;> simp only [InSegment, Prod.ext_iff]
                                 at hb <;> norm_num at * <;> omega)
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hb := axisSegment_mem _ _ _ hq
     have hc := axisSegment_mem _ _ _ hr
     clear hq hr
     norm_num at hb hc <;>
     (try split_ifs at hb hc) <;> simp only [InSegment, Prod.ext_iff] at hb hc <;>
       norm_num at * <;> omega)

/-- Away from the first-pass detour, a continuing excursion followed by
the common tail is simple. The bit enters only through a bounded integer
coordinate; no bit-specific path is expanded. -/
theorem continuing_plain_nodup (v : Int) (bit : Bool) (hv : 1 ≤ v ∧ v ≤ 17) :
    (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v bit
        false false) ++
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints 31 0 true).drop
          1).Nodup := by
  have hb : 0 ≤ (if bit then (0 : Int) else 1) ∧
      (if bit then (0 : Int) else 1) ≤ 1 := by split_ifs <;> norm_num
  dsimp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints]
  generalize he : (if bit then (0 : Int) else 1) = b at hb ⊢
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, List.disjoint_append_left, true_and]
  repeat' constructor
  all_goals first
  | (intro hm
     have hc := axisSegment_mem _ _ _ hm
     clear hm
     norm_num at hc <;>
     (try split_ifs at hc) <;> simp only [InSegment, Prod.ext_iff] at hc <;>
       omega)
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_mem _ _ _ hq
     have hd := axisSegment_mem _ _ _ hr
     clear hq hr
     norm_num at hc hd <;>
     (try split_ifs at hc hd) <;> simp only [InSegment, Prod.ext_iff] at hc hd <;>
       omega)

/-- The first-pass detour is simple at its controller-mandated height 17.
Its held bit is still represented by one bounded integer coordinate. -/
theorem continuing_first_nodup (bit : Bool) :
    (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 17 bit
        true false) ++
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints 31 0 true).drop
          1).Nodup := by
  have hb : 0 ≤ (if bit then (0 : Int) else 1) ∧
      (if bit then (0 : Int) else 1) ≤ 1 := by split_ifs <;> norm_num
  dsimp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints]
  generalize he : (if bit then (0 : Int) else 1) = b at hb ⊢
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, List.disjoint_append_left, true_and]
  repeat' constructor
  all_goals first
  | (intro hm
     have hc := axisSegment_mem _ _ _ hm
     clear hm
     norm_num at hc <;>
     (try split_ifs at hc) <;> simp only [InSegment, Prod.ext_iff] at hc <;>
       omega)
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_mem _ _ _ hq
     have hd := axisSegment_mem _ _ _ hr
     clear hq hr
     norm_num at hc hd <;>
     (try split_ifs at hc hd) <;> simp only [InSegment, Prod.ext_iff] at hc hd <;>
       omega)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (prefixPoints tailPoints excursionPoints depositOffset)

/-- Every controller-produced prefix is simple. The proof follows the
source's idle, continuing and final constructors; phase offsets remain
symbolic and the held bit is never enumerated. -/
theorem prefixPoints_nodup (s : Tile.Construction.Passes.Delay.Control.DState) :
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0
        (Tile.Construction.Passes.Delay.Control.keyOf s)).Nodup := by
  cases hk : keyOf s with
  | dormant => simp [prefixPoints]
  | idle ph =>
    simpa [prefixPoints, tailPoints] using tail_nodup 31 0 0 (by omega)
  | deposit ph bit first final =>
    have hc := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions s ph bit first
        final hk
    by_cases hf : final = true
    · obtain ⟨hb,hfirst⟩ := hc.2.2.2 hf
      subst final; subst bit; subst first
      simpa only [prefixPoints, ↓reduceIte, excursionPoints, polyline_cleanCorners] using
        final_excursion_nodup (depositOffset ph) ⟨hc.1,hc.2.1⟩
    · have hf' : final = false := Bool.eq_false_iff.mpr hf
      subst final
      by_cases hfirst : first = true
      · have hv := hc.2.2.1 hfirst
        subst first
        simpa only [prefixPoints, Bool.false_eq_true, ↓reduceIte, excursionPoints,
          polyline_cleanCorners, hv] using continuing_first_nodup bit
      · have hfirst' : first = false := Bool.eq_false_iff.mpr hfirst
        subst first
        simpa only [prefixPoints, Bool.false_eq_true, ↓reduceIte, excursionPoints,
          polyline_cleanCorners] using continuing_plain_nodup (depositOffset ph) bit ⟨hc.1,hc.2.1⟩

end Tile.Construction.Passes.Delay.PrefixGeometry



end

-- source: Tile.Construction.Passes.Delay.PrefixIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Delay.IndexedRoute

theorem pointPosition_injective : Function.Injective pointPosition := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp [pointPosition,pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

/-- No actual prefix placement repeats a physical location. -/
theorem source_nodup_proof (μ : Mode) (p : Parity) (s : DState) :
    ((prefixPiece μ p (keyOf s) 31 0).map Prod.fst).Nodup := by
  rw [prefixPiece_positions]
  apply List.Nodup.map _ (List.nodup_finRange _)
  intro i j he
  apply Fin.ext
  exact (prefixPoints_nodup s).getElem_inj_iff.mp (pointPosition_injective he)

end Tile.Construction.Passes.Delay.PrefixIndexed



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.PrefixIndexed in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
open Tile.Construction.Passes.Delay.StructuralRoutePrefix in
open Tile.Construction.Passes.Fan.StructuralGuide in
theorem solution :
    ∀ (μ : Mode) (p : Parity) (s : DState),
    ((prefixPiece μ p (keyOf s) 31 0).map Prod.fst).Nodup :=
  @Tile.Construction.Passes.Delay.PrefixIndexed.source_nodup_proof
end
