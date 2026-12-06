-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.Stage.apart_st_st
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:46:41.902724+00:00
-- url     : https://prove2.me/submissions/5b8cfa3c-4dfe-4eb0-8c57-7d056d3d58ab

import Definitions.hex_7d.hex_f4.Def_Tile_Construction_Passes_Delay_Stage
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
import Init.Core
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Prelude
import Mathlib.Tactic.IntervalCases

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

theorem reader_bound (b : Bool) : Bounded (-1) (readerPositions b) := by
  unfold Bounded
  cases b <;> decide

theorem store_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (nativeStorePositions p b w) := by
  unfold Bounded
  cases p <;> cases b <;> cases w <;> decide

theorem return_bound (p : Parity) (w : Bool) :
    Bounded (-1) (nativeReturnPositions p w) := by
  unfold Bounded
  cases p <;> cases w <;> decide

theorem guide_bound : Bounded (-1) guidePositions := by
  unfold Bounded
  decide

/-- The station rectangle follows componentwise from its source paths.
Parity and bit cases are confined to each small coordinate component. -/
theorem station_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_bound b q hr
  · exact store_bound p b w q hs
  · exact return_bound p w q ht
  · exact guide_bound q hg
  · subst q; decide

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.StageNear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StageNear

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

open Tile.Construction.Passes.Delay.StageGeometry

/-- Bounds restrict a possible consecutive-generation intersection to two
small coordinate bands.  The reduction is independent of tile labels. -/
theorem adjacent_of_bands (A B : List (Position 3))
    (hA : Bounded (-1) A) (hB : Bounded (-1) B)
    (hband : NearApart (upperBand A) (lowerBand B) 0 (-1)) :
    NearApart A B 0 (-1) := by
  intro q hq r hr heq
  have hy := congrFun heq 1
  simp [Position.translate_apply,pos] at hy
  have ha := hA q hq
  have hb := hB r hr
  apply hband q (List.mem_filter.mpr ⟨hq,?_⟩) r (List.mem_filter.mpr ⟨hr,?_⟩) heq
  · simp only [decide_eq_true_eq]
    omega
  · simp only [decide_eq_true_eq]
    omega

theorem reader_upper_empty (b : Bool) : upperBand (readerPositions b) = [] := by
  cases b <;> decide

theorem guide_upper_empty : upperBand guidePositions = [] := by decide

theorem upper_station (p : Parity) (b w : Bool) :
    upperBand (stationPositions p b w) =
      upperBand (nativeStorePositions p b w) ++ upperBand (nativeReturnPositions p w) := by
  simp only [stationPositions,upperBand,List.filter_append]
  change upperBand (readerPositions b) ++ upperBand (nativeStorePositions p b w) ++
    upperBand (nativeReturnPositions p w) ++ upperBand guidePositions ++ [] = _
  rw [reader_upper_empty,guide_upper_empty]
  simp [upperBand]

theorem store_reader_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeStorePositions p b bp)) (lowerBand (readerPositions bp)) 0
        (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

theorem store_store_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeStorePositions p b bp))
        (lowerBand (nativeStorePositions p.flip bp bq)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

theorem store_return_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeStorePositions p b bp))
        (lowerBand (nativeReturnPositions p.flip bq)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

theorem store_guide_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeStorePositions p b bp)) (lowerBand (guidePositions)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

theorem store_fork_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeStorePositions p b bp)) (lowerBand ([pos 31 1 0])) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

theorem return_reader_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeReturnPositions p bp)) (lowerBand (readerPositions bp)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

theorem return_store_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeReturnPositions p bp))
        (lowerBand (nativeStorePositions p.flip bp bq)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

theorem return_return_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeReturnPositions p bp)) (lowerBand (nativeReturnPositions p.flip bq))
        0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

theorem return_guide_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeReturnPositions p bp)) (lowerBand (guidePositions)) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

theorem return_fork_band (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (nativeReturnPositions p bp)) (lowerBand ([pos 31 1 0])) 0 (-1) := by
  unfold NearApart
  cases p <;> cases b <;> cases bp <;> cases bq <;> decide

theorem station_bands_apart (p : Parity) (b bp bq : Bool) :
    NearApart (upperBand (stationPositions p b bp))
      (lowerBand (stationPositions p.flip bp bq)) 0 (-1) := by
  rw [upper_station]
  intro q hq r hr
  simp only [List.mem_append] at hq
  simp only [lowerBand,stationPositions,List.filter_append,List.mem_append] at hr
  rcases hq with hs | ht <;> rcases hr with (((hr | hr) | hr) | hr) | hr
  · exact store_reader_band p b bp bq q hs r hr
  · exact store_store_band p b bp bq q hs r hr
  · exact store_return_band p b bp bq q hs r hr
  · exact store_guide_band p b bp bq q hs r hr
  · exact store_fork_band p b bp bq q hs r hr
  · exact return_reader_band p b bp bq q ht r hr
  · exact return_store_band p b bp bq q ht r hr
  · exact return_return_band p b bp bq q ht r hr
  · exact return_guide_band p b bp bq q ht r hr
  · exact return_fork_band p b bp bq q ht r hr

/-- The next generation reads precisely the bit written by this station.
Only the intersecting source-coordinate bands enter the finite check. -/
theorem station_next_generation_apart (p : Parity) (b bp bq : Bool) :
    NearApart (stationPositions p b bp) (stationPositions p.flip bp bq) 0 (-1) :=
  adjacent_of_bands _ _ (station_bound p b bp) (station_bound p.flip bp bq)
    (station_bands_apart p b bp bq)

end Tile.Construction.Passes.Delay.StageNear



end

-- source: Tile.Construction.Passes.Delay.StageBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StageBoxes

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Positions

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageNear

/-- A collision belongs to both clipped lists. -/
theorem apart_of_clip (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B)
    (h : NearApart (clip RB m n A) (clip RA (-m) (-n) B) m n) :
    NearApart A B m n := by
  intro q hq r hr heq
  apply h q (List.mem_filter.mpr ⟨hq,?_⟩) r (List.mem_filter.mpr ⟨hr,?_⟩) heq
  · simp only [decide_eq_true_eq]
    rw [heq]
    exact hB r hr
  · simp only [decide_eq_true_eq]
    have hback : Position.translate (pos (32 * -m) (17 * -n) 0) r = q := by
      rw [← heq]
      funext i
      fin_cases i <;> simp [Position.translate_apply,pos] <;> ring
    rw [hback]
    exact hA q hq

theorem reader_rect (b : Bool) : Encloses stationRect (readerPositions b) := by
  unfold Encloses
  cases b <;> decide

theorem store_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (nativeStorePositions p b w) := by
  unfold Encloses
  cases p <;> cases b <;> cases w <;> decide

theorem return_rect (p : Parity) (w : Bool) :
    Encloses stationRect (nativeReturnPositions p w) := by
  unfold Encloses
  cases p <;> cases w <;> decide

theorem guide_rect : Encloses stationRect guidePositions := by
  unfold Encloses
  decide

/-- The station occupies y≤20; the reset segment and head begin at y=8.
This rules out their forward-generation contact without a pair census. -/
theorem station_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_rect b q hr
  · exact store_rect p b w q hs
  · exact return_rect p w q ht
  · exact guide_rect q hg
  · subst q; decide

theorem reader_y_low (b : Bool) : ∀ q ∈ readerPositions b, q 1 ≤ 9 := by
  cases b <;> decide

theorem guide_y_low : ∀ q ∈ guidePositions, q 1 ≤ 9 := by decide

theorem store_reader_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeStorePositions p b w) (readerPositions br) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (store_rect p b w) (reader_rect br)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases b <;> cases w <;> cases br <;> decide

theorem store_store_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeStorePositions p b w) (nativeStorePositions pr br wr) m
        (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (store_rect p b w) (store_rect pr br wr)
  unfold NearApart
  rcases hm with
      rfl | rfl <;> cases
                      p <;> cases pr <;> cases b <;> cases w <;> cases br <;> cases wr <;> decide

theorem store_return_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeStorePositions p b w) (nativeReturnPositions pr wr) m
        (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (store_rect p b w) (return_rect pr wr)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases pr <;> cases b <;> cases w <;> cases wr <;> decide

theorem store_guide_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeStorePositions p b w) (guidePositions) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (store_rect p b w) (guide_rect)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases b <;> cases w <;> decide

theorem store_fork_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeStorePositions p b w) ([pos 31 1 0]) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (store_rect p b w)
      ((by unfold Encloses; decide))
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases b <;> cases w <;> decide

theorem return_reader_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeReturnPositions p w) (readerPositions br) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (return_rect p w) (reader_rect br)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases w <;> cases br <;> decide

theorem return_store_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeReturnPositions p w) (nativeStorePositions pr br wr) m
        (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (return_rect p w) (store_rect pr br wr)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases pr <;> cases w <;> cases br <;> cases wr <;> decide

theorem return_return_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeReturnPositions p w) (nativeReturnPositions pr wr) m
        (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (return_rect p w) (return_rect pr wr)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases pr <;> cases w <;> cases wr <;> decide

theorem return_guide_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeReturnPositions p w) (guidePositions) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (return_rect p w) (guide_rect)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases w <;> decide

theorem return_fork_cross (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) : NearApart (nativeReturnPositions p w) ([pos 31 1 0]) m (-1) := by
  apply apart_of_clip _ _ stationRect stationRect _ _ (return_rect p w)
      ((by unfold Encloses; decide))
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases w <;> decide

/-- Adjacent columns in consecutive generations are separated regardless
of their data bits. Same-column separation uses the matched write/read bit. -/
theorem station_cross_generation_apart (p pr : Parity) (b w br wr : Bool) (m : Int)
    (hm : m = -1 ∨ m = 1) :
    NearApart (stationPositions p b w) (stationPositions pr br wr) m (-1) := by
  intro q hq r hr heq
  have hlo := (station_rect pr br wr r hr).2.2.1
  have hy := congrFun heq 1
  simp [Position.translate_apply,pos] at hy
  have hu : 16 ≤ q 1 := by change -1 ≤ r 1 at hlo; omega
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hread | hstore | hret | hguide | hfork
  · have := reader_y_low b q hread; omega
  · simp only [stationPositions,List.mem_append,or_assoc] at hr
    rcases hr with h | h | h | h | h
    · exact store_reader_cross p pr b w br wr m hm q hstore r h heq
    · exact store_store_cross p pr b w br wr m hm q hstore r h heq
    · exact store_return_cross p pr b w br wr m hm q hstore r h heq
    · exact store_guide_cross p pr b w br wr m hm q hstore r h heq
    · exact store_fork_cross p pr b w br wr m hm q hstore r h heq
  · simp only [stationPositions,List.mem_append,or_assoc] at hr
    rcases hr with h | h | h | h | h
    · exact return_reader_cross p pr b w br wr m hm q hret r h heq
    · exact return_store_cross p pr b w br wr m hm q hret r h heq
    · exact return_return_cross p pr b w br wr m hm q hret r h heq
    · exact return_guide_cross p pr b w br wr m hm q hret r h heq
    · exact return_fork_cross p pr b w br wr m hm q hret r h heq
  · have := guide_y_low q hguide; omega
  · subst q; norm_num [pos] at hu

end Tile.Construction.Passes.Delay.StageBoxes



end

-- source: Tile.Construction.Passes.Delay.Stage
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Construction.Passes.Delay.StageBoxes

open Tile.Construction.Passes.Delay.StageNear

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey isOutPhase)

theorem flip_flip (p : Parity) : p.flip.flip = p := by cases p <;> rfl

theorem par_succ (p0 : Parity) (g : ℕ) : par p0 (g + 1) = (par p0 g).flip := by
  unfold par
  rcases Nat.mod_two_eq_zero_or_one g with h | h
  · have h1 : ¬ (g + 1) % 2 = 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (g + 1) % 2 = 0 := by omega
    have h2 : ¬ g % 2 = 0 := by omega
    rw [if_pos h1, if_neg h2, flip_flip]

/-- The cells of a pattern placed at `x`-index `k` in generation `g`. -/
theorem translate_eq_iff (a b c d : ℤ) (q q' : Position 3) :
    Position.translate (ofs a b) q = Position.translate (ofs c d) q' ↔
      Position.translate (ofs (a - c) (b - d)) q = q' := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    fin_cases i <;> simp [Position.translate_apply, pos] at this ⊢ <;> linarith
  · intro h
    subst h
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> ring

/-- A source-relative separation certificate gives separation after placement. -/
theorem inst_apart {CA CB : List (Position 3)} (kA gA kB gB : ℕ)
    (h : NearApart CA CB ((kB : ℤ) - kA) ((gA : ℤ) - gB)) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  intro qA hqA qB hqB heq
  apply h qA hqA qB hqB
  rw [translate_eq_iff] at heq
  convert heq using 1 <;> congr 1 <;> funext i
  all_goals fin_cases i <;> simp [pos] <;> ring

/-- **Far patterns are disjoint**: two or more pitches apart along `x`, or two
or more generations apart when the upper pattern starts at `y ≥ -1`. -/
theorem inst_far {CA CB : List (Position 3)} {yA yB : ℤ}
    (hA : Bounded yA CA) (hB : Bounded yB CB) (kA gA kB gB : ℕ)
    (hfar : kA + 2 ≤ kB ∨ kB + 2 ≤ kA ∨ (gA + 2 ≤ gB ∧ -1 ≤ yB) ∨ (gB + 2 ≤ gA ∧ -1 ≤ yA)) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  intro qA hqA qB hqB heq
  obtain ⟨ax1, ax2, ay1, ay2⟩ := hA qA hqA
  obtain ⟨bx1, bx2, by1, by2⟩ := hB qB hqB
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  simp [Position.translate_apply, pos] at hx hy
  rcases hfar with h | h | ⟨h, hy'⟩ | ⟨h, hy'⟩
  · have : ((kA : ℤ) + 2 ≤ kB) := by exact_mod_cast h
    linarith
  · have : ((kB : ℤ) + 2 ≤ kA) := by exact_mod_cast h
    linarith
  · have : ((gA : ℤ) + 2 ≤ gB) := by exact_mod_cast h
    linarith
  · have : ((gB : ℤ) + 2 ≤ gA) := by exact_mod_cast h
    linarith

/-- Near offsets use source-family exclusions; far offsets use rectangles. -/
theorem pattern_apart {CA CB : List (Position 3)} {yA yB : ℤ}
    (bA : Bounded yA CA) (bB : Bounded yB CB) (kA gA kB gB : ℕ)
    (hyA : gB + 2 ≤ gA → -1 ≤ yA) (hyB : gA + 2 ≤ gB → -1 ≤ yB)
    (hnearSource : ∀ m n : ℤ, -1 ≤ m → m ≤ 1 → -1 ≤ n → n ≤ 1 → m = (kB : ℤ) - kA →
      n = (gA : ℤ) - gB → NearApart CA CB m n) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  by_cases hnear : kB ≤ kA + 1 ∧ kA ≤ kB + 1 ∧ gB ≤ gA + 1 ∧ gA ≤ gB + 1
  · exact inst_apart kA gA kB gB
      (hnearSource _ _ (by omega) (by omega) (by omega) (by omega) rfl rfl)
  · apply inst_far bA bB kA gA kB gB
    by_cases h1 : kA + 2 ≤ kB
    · exact Or.inl h1
    by_cases h2 : kB + 2 ≤ kA
    · exact Or.inr (Or.inl h2)
    by_cases h3 : gA + 2 ≤ gB
    · exact Or.inr (Or.inr (Or.inl ⟨h3, hyB h3⟩))
    have h4 : gB + 2 ≤ gA := by omega
    exact Or.inr (Or.inr (Or.inr ⟨h4, hyA h4⟩))

section Keys

variable {w : List Bool}

end Keys

section Cells

variable (p0 : Parity) (w : List Bool)

end Cells

theorem st_bound (p : Parity) (b bp : Bool) : Bounded (-1) (geom p b bp) :=
  station_bound p b bp

section Apart

variable {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

omit hw hL in
theorem apart_st_st_proof (hlt : g < g') (hA : StCell p0 w g c)
    (hB : StCell p0 w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  refine pattern_apart (st_bound (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA))
      (st_bound (par p0 g') (rowBit w g' kB) (rowBit w (g'+1) kB))
    kA g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 := by omega
  rw [hn0]
  by_cases hm0 : m = 0
  · rw [hm0]
    have hk : kB = kA := by omega
    have hg : g' = g + 1 := by omega
    subst kB; subst g'
    rw [par_succ]
    exact station_next_generation_apart _ _ _ _
  · exact station_cross_generation_apart _ _ _ _ _ _ m (by omega)

end Apart

end Tile.Construction.Passes.Delay.Stage



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.Stage in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Driver in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.StageGeometry in
open Tile.Construction.Passes.Delay.StagePrefixBoundary in
open Tile.Construction.Passes.Delay.StageBoxes in
open Tile.Construction.Passes.Delay.StageNear in
open Tile.Construction.Passes.Delay.SegmentGeometry in
open Tile.Construction.Passes.Delay.Delay in
open Tile.Construction.Passes.Delay.RouteForcing in
open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey isOutPhase) in
theorem solution :
    ∀ {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ} (hlt : g < g') (hA : StCell p0 w g c)
    (hB : StCell p0 w g' c),
    False :=
  @Tile.Construction.Passes.Delay.Stage.apart_st_st_proof
end
