-- Prove2me | solution 1 for Tile.Construction.Prefix.PrefixReader.stationSides_parts
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:43:00.344047+00:00
-- url     : https://prove2.me/submissions/27a602a8-bafa-4df3-8ce3-162427d629df

import Definitions.hex_79.hex_a8.Def_Tile_Construction_Prefix_ReaderStationSides
import Theorems.hex_97.hex_3f.Thm_Tile_Construction_Prefix_GuideFork_station_postReader_routeOK

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.Transition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.State

theorem trigger_iff (s : State) (b : Bool) :
    isTrigger s b = true ↔
      ∃ p : Prefix bodyWords, s = .body p ∧ p.1 = [false, false] ∧ b = false := by
  cases s <;> simp [isTrigger]

end Tile.Construction.Prefix.Transition



end

-- source: Tile.Construction.Prefix.SourceStateClass
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Transition

theorem sourceState_stationClass (q : QState) (b : Bool) :
    stationClass (sourceState q) b = qcls q b := by
  cases q <;> cases b <;> rfl

theorem symbolStep_written (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).1 =
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (output w).getD p.1.length b := by
  unfold symbolStep
  cases h : (options.filter fun w => p.1 ++ [b] <+: w).head? with
  | none => simp [h]
  | some w => simp [h]; split_ifs <;> rfl

theorem step_body_written (p : Prefix bodyWords) (b : Bool) :
    (step (.body p) b).1 =
      match (bodyOptions.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (bodyOutput w).getD p.1.length b := by
  exact symbolStep_written bodyWords bodyOptions p b bodyOutput State.body
    (fun w => if w == separatorWord false then .probe emptyProbe else .body emptyBody)

theorem step_written_eq (s : State) (b : Bool) :
    (step s b).1 = sourceWritten s b := by
  cases s with
  | head => cases b <;> rfl
  | bad => cases b <;> rfl
  | done => cases b <;> rfl
  | d0 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | d1 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | mark p => exact (symbolStep_written separatorWords separatorOptions p b
      (fun _ => separatorWord false) _ _)
  | a i saved p => exact (symbolStep_written bitWords bitOptions p b
      (fun _ => bitWord saved) _ _)
  | b i p => exact (symbolStep_written (counterWords i) (counterOptions i) p b
      (fun w => if isBit w then w else separatorWord false) _ _)
  | body p => exact step_body_written p b
  | probe p => exact (symbolStep_written bitOrZeroSeparator
      bitOrZeroSeparatorOptions p b id _ _)
  | ending p => exact symbolStep_written endWords [endWord] p b id _ _

theorem sourceState_writtenBit (q : QState) (b : Bool) :
    (step (sourceState q) b).1 = (qdelta q b).1 := by
  rw [step_written_eq]
  cases q <;> cases b <;> decide +kernel

end Tile.Construction.Prefix.StationTemplateAgreement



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

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.FiniteSingletonRouteNodup
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : Nat} {Label : Type*} [DecidableEq Label]

/-- Every cell after the first avoids the initial occupied region. The first
cell is deliberately excluded because RouteOK specifies only outgoing edges. -/
theorem routeOK_tail_avoids (S : System d Label) (index : PortIndex d Label)
    (moves : List (PhysicalMove d Label)) (occupied : Finset (Position d))
    (h : RouteOK S index occupied moves) :
    ∀ m ∈ moves.tail, m.1 ∉ occupied := by
  induction moves generalizing occupied with
  | nil => simp
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons next tail =>
      obtain ⟨⟨e,hl⟩,hr⟩ := h
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hl.2.1
      · exact fun ho => ih (insert first.1 occupied) hr m hm (Finset.mem_insert_of_mem ho)

/-- RouteOK implies that no two listed positions coincide. This theorem uses
only local freshness and signed unit adjacency; stock and strength play no role. -/
theorem routeOK_positions_nodup (S : System d Label) (index : PortIndex d Label)
    (moves : List (PhysicalMove d Label)) (occupied : Finset (Position d))
    (h : RouteOK S index occupied moves) : (moves.map Prod.fst).Nodup := by
  induction moves generalizing occupied with
  | nil => simp
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons next tail =>
      obtain ⟨⟨e,hl⟩,hr⟩ := h
      apply List.nodup_cons.mpr
      refine ⟨?_, ih (insert first.1 occupied) hr⟩
      intro hm
      obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
      rcases List.mem_cons.mp hm with rfl | hm
      · have hh : e.step + first.1 = first.1 := hl.1.trans he
        exact e.step_ne_zero (add_right_cancel (show e.step + first.1 = 0 + first.1 by
          simpa using hh))
      · have hf := routeOK_tail_avoids S index (next :: tail)
          (insert first.1 occupied) hr m hm
        exact hf (by rw [he]; exact Finset.mem_insert_self _ _)

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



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

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Checker.ReaderStock
section

set_option autoImplicit false

namespace Tile.Checker.ReaderStock

open Tile.Geometry TreeStock

/-- Geometry lookup agrees with the typed alternative by seven constructor
cases, not by a proof for each generated state or station. -/
theorem GeometryCatalog.at_ordinal (catalog : GeometryCatalog) {bit : Bool}
    (kind : GeometryKind bit) : catalog.at kind.ordinal = kind.coordinates catalog := by
  cases kind <;> rfl

namespace Reader

end Reader

end Tile.Checker.ReaderStock



end

-- source: Tile.Construction.Prefix.Backwrite
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Backwrite

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- The bounds of every source segment. -/
theorem segBounds_of_mem {ab : Pt × Pt} (h : ab ∈ waypoints.zip waypoints.tail) :
    max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 ∧
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).1 ab.2.1 ≤ 8 ∧
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 ≤ 25 ∧
      -98 ≤ min (Tile.Geometry.Segments.firstStep ab.1 ab.2).1 ab.2.1 ∧
      ∀ c ∈ offCells, boxOff (Tile.Geometry.Segments.firstStep ab.1 ab.2) ab.2 c = true := by
  have h0 := profile_ok
  simp only [profile, Bool.and_eq_true, List.all_eq_true] at h0
  have hs := h0.1 ab h
  simp only [segBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  exact ⟨hs.1.1.1.1.1, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2⟩

end Tile.Construction.Prefix.Backwrite



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Exact marker source identity, retaining all ninety roles. Only the new
one-cell LO-to-role-zero segment is reduced; the other segments stay opaque. -/
theorem marker_source_segments :
    Tile.Construction.Prefix.Tail.markerPoints =
      (markerCorners.zip markerCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  rfl

/-- The sixty-three guide roles and their fork are exactly the half-open source
segments after LO. This identity leaves the segment interpolator opaque. -/
theorem guide_source_segments :
    Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
      (guideCorners.zip guideCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  exact polyline_drop_one_eq_pairSegments guideCorners

/-- The eight original BACKWRITE pieces meet at shared source waypoints. Their
concatenation is the single seventy-eight-segment source path, not a cell table. -/
theorem backwrite_source_segments :
    Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
  unfold Tile.Construction.Prefix.Backwrite.backwritePoints
  simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
    Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
    Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
    Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
    Tile.Construction.Prefix.Backwrite.part, polyline_drop_one_eq_pairSegments]
  simp only [← List.flatMap_append]
  congr 1

/-- The double source stays in its fixed x/z rectangle. Its three arithmetic
runs and three explicit turning cells establish this without role enumeration. -/
theorem doublePoints_rectangle (y : Int) (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Tail.doublePoints y) :
    2 ≤ q.1 ∧ q.1 ≤ 4 ∧ -14 ≤ q.2.2 ∧ q.2.2 ≤ -1 := by
  simp only [Tile.Construction.Prefix.Tail.doublePoints, List.mem_append] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := List.mem_range.mp hk
    dsimp
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := List.mem_range.mp hk
    dsimp
    omega
  · simp only [List.mem_singleton] at hq
    subst q
    norm_num
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := List.mem_range.mp hk
    dsimp
    omega

/-- Every marker cell is below the plane occupied by the preceding native
return and the non-double station prefix. -/
theorem marker_z_neg (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) : q.2.2 <
    0 := by
  have hb : ∀ ab ∈ markerCorners.zip markerCorners.tail,
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 := by decide
  rw [marker_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact lt_of_le_of_lt hr.2.2.2.2.2 (hb ab hab)

/-- Every trigger-detour source cell has negative z. The trigger's no-tail
transition removes the double rectangle from its incoming occupied prefix. -/
theorem backwrite_z_neg (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    q.2.2 < 0 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.Backwrite.waypoints.zip
      Tile.Construction.Prefix.Backwrite.waypoints.tail,
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 :=
    fun _ hab => (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).1
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact lt_of_le_of_lt hr.2.2.2.2.2 (hb ab hab)

/-- The marker turns across the double path's x range only below its z range.
This separates all ninety marker cells from either written-bit double path. -/
theorem marker_avoids_double_rectangle (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) :
    q.1 < 2 ∨ 4 < q.1 ∨ q.2.2 < -14 ∨ -1 < q.2.2 := by
  have hb : ∀ ab ∈ markerCorners.zip markerCorners.tail,
      max (firstStep ab.1 ab.2).1 ab.2.1 < 2 ∨
      4 < min (firstStep ab.1 ab.2).1 ab.2.1 ∨
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < -14 ∨
      -1 < min (firstStep ab.1 ab.2).2.2 ab.2.2.2 := by decide
  rw [marker_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hb := hb ab hab
  simp only [InBox, Tile.Geometry.Segments.InBox] at hr
  rcases hb with hb | hb | hb | hb <;> omega

/-- All guide cells and the fork lie at x at least eight and nonnegative z.
These bounds separate them from native return and either negative-z detour. -/
theorem guide_bounds (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints.drop 1) :
    8 ≤ q.1 ∧ 0 ≤ q.2.2 := by
  have hb : ∀ ab ∈ guideCorners.zip guideCorners.tail,
      8 ≤ min (firstStep ab.1 ab.2).1 ab.2.1 ∧
      0 ≤ min (firstStep ab.1 ab.2).2.2 ab.2.2.2 := by decide
  rw [guide_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact ⟨le_trans (hb ab hab).1 hr.1, le_trans (hb ab hab).2 hr.2.2.2.2.1⟩

/-- Every marker cell lies at x between -4 and 8. Checked on the ten source
corners: each segment box, from its first step to its end, is in that range. -/
theorem marker_x_bounds (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) :
    -4 ≤ q.1 ∧ q.1 ≤ 8 := by
  have hb : ∀ ab ∈ markerCorners.zip markerCorners.tail,
      -4 ≤ min (firstStep ab.1 ab.2).1 ab.2.1 ∧ max (firstStep ab.1 ab.2).1 ab.2.1 ≤ 8 := by
    decide
  rw [marker_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact ⟨le_trans (hb ab hab).1 hr.1, le_trans hr.2.1 (hb ab hab).2⟩

/-- Every BACKWRITE cell lies at x at most 8, by its seventy-eight source corners. -/
theorem backwrite_x_le (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    q.1 ≤ 8 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.Backwrite.waypoints.zip
      Tile.Construction.Prefix.Backwrite.waypoints.tail,
      max (firstStep ab.1 ab.2).1 ab.2.1 ≤ 8 :=
    fun _ hab => (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).2.1
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact le_trans hr.2.1 (hb ab hab)

/-- The guide stays at x at most 31, and on the plane x = 31 it is either at
height at least six or at the fork row y = 1, z = 0. Checked on the twelve
source segments. -/
theorem guide_east (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints.drop 1) :
    q.1 ≤ 31 ∧ (q.1 = 31 → 6 ≤ q.2.2 ∨ (q.2.1 = 1 ∧ q.2.2 = 0)) := by
  have hb : ∀ ab ∈ guideCorners.zip guideCorners.tail,
      max (firstStep ab.1 ab.2).1 ab.2.1 ≤ 31 ∧
      (max (firstStep ab.1 ab.2).1 ab.2.1 < 31 ∨
        6 ≤ min (firstStep ab.1 ab.2).2.2 ab.2.2.2 ∨
        ((firstStep ab.1 ab.2).2.1 = 1 ∧ ab.2.2.1 = 1 ∧
          (firstStep ab.1 ab.2).2.2 = 0 ∧ ab.2.2.2 = 0)) := by decide
  rw [guide_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  obtain ⟨hmax, hcase⟩ := hb ab hab
  simp only [InBox, Tile.Geometry.Segments.InBox] at hr
  refine ⟨by omega, fun hx => ?_⟩
  rcases hcase with h | h | ⟨h1, h2, h3, h4⟩
  · omega
  · left; omega
  · right; constructor <;> omega

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Passes.Lift.StationGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Station

/-- A station's cells are the reader prefix of its read bit followed by its suffix. -/
theorem positions_eq (b w tail trigger : Bool) :
    positions b w tail trigger = Tile.Checker.ReaderStock.readerPrefix b ++
        suffix b w tail trigger := by
  cases b <;>
  first
  | (simp only [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]; done)
  | rfl
  | (simp [positions, suffix, Tile.Checker.ReaderStock.readerPrefix, readerPos, branchY]; done)

theorem rawStore_positions (s : State) (b : Bool) :
    (rawStorePiece true s b).map Prod.fst = rawStore b (step s b).1 := by
  simp [rawStorePiece, rawStore, oddTerminal, storeX, List.map_append,
    List.map_map, Function.comp_def]

theorem store_positions (s : State) (b : Bool) :
    (shiftedStorePiece true s b).map Prod.fst = store b (step s b).1 := by
  rw [store, ← rawStore_positions s b]
  simp only [shiftedStorePiece, List.map_flatMap, List.flatMap_map]
  congr 1
  funext m
  simp only [storeX, Bool.true_eq, ↓reduceIte]
  split_ifs <;> simp only [List.map_cons, List.map_nil, storeBridge, storeX,
    Bool.true_eq, ↓reduceIte]

theorem return_positions (s : State) (b : Bool) :
    (shiftedReturnPiece true s b).map Prod.fst = returning (step s b).1 := by
  simp only [shiftedReturnPiece, returning, List.map_flatMap]
  congr 1
  funext i
  split_ifs <;> simp only [List.map_cons, List.map_nil, returnBridge,
    Bool.true_eq, ↓reduceIte]

/-- Exact source erasure, including the inserted north-shift bridges and
the full BACKWRITE order. There is no geometric or stock premise. -/
theorem station_positions (s : State) (b : Bool) :
    (stationPiece true s b).map Prod.fst =
      positions b (step s b).1 (hasTail s) (isTrigger s b) := by
  cases ht : hasTail s <;> cases hi : isTrigger s b <;>
    simp only [stationPiece, nativePiece, ht, hi, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, List.map_append, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, List.append_nil, positions,
      store_positions, return_positions, readerPiece, doublePiece,
      markerPiece, backwritePiece, patchedGuidePiece, guidePiece,
      shiftedLoTail, oddLoTail, double, marker, backwrite, guide,
      List.map_map, Function.comp_def, List.map_cons, List.map_nil,
      Bool.true_eq, ↓reduceIte]

end Tile.Construction.Passes.Lift.SemanticGeometry



end

-- source: Tile.Construction.Prefix.ResetReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ResetReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label GuidePort)

open Tile.Construction.Prefix.Backwrite

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.WorkingReset (resetEntry headTile)

open Tile.Construction.Prefix.Return (ym)

/-- Each constructor is a real rawStorePiece role, before any shift. -/
theorem rawStoreRole_mem (r : StorePathRole) :
    rawStoreRoleCell r ∈ Tile.Construction.Prefix.Store.rawStorePiece true r.1.1 r.1.2 := by
  obtain ⟨sb,a⟩ := r
  cases a with
  | inl a =>
      cases a <;> simp [Tile.Construction.Prefix.Store.rawStorePiece, rawStoreRoleCell,
          storeInitialCell]
  | inr a =>
      cases a with
      | inl i =>
          unfold Tile.Construction.Prefix.Store.rawStorePiece
          apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨i, by simp, rfl⟩
      | inr a =>
          unfold Tile.Construction.Prefix.Store.rawStorePiece
          apply List.mem_append_right
          exact List.getElem_mem (storeTerminalIndex a).isLt

/-- Source membership preserves the store bridge insertion predicate. -/
theorem shiftedStoreRole_mem (r : ShiftedStoreRole) :
    shiftedStoreRoleCell r ∈ Tile.Construction.Prefix.StationShift.shiftedStorePiece true
      (storeRoleInput r).1 (storeRoleInput r).2 := by
  cases r with
  | inl r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r, rawStoreRole_mem r, ?_⟩
      cases hc : rawStoreRoleCell r with
      | mk q t =>
          dsimp only
          split_ifs <;> simp [shiftedStoreRoleCell, storeRoleInput, hc]
  | inr r =>
      apply List.mem_flatMap.mpr
      refine ⟨rawStoreRoleCell r.val, rawStoreRole_mem r.val, ?_⟩
      simp only [storeRoleInput, r.property, if_true, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl rfl

end Tile.Construction.Prefix.ResetReceivers



end

-- source: Tile.Construction.Prefix.OddCoverage
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.Spelling

/-- Every raw odd store source occurrence has a semantic role with the same
state/input and the same position and physical tile. -/
theorem rawStore_source_role (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Tile.Construction.Prefix.Store.rawStorePiece true s b) :
    ∃ a : StoreAtom (s,b), rawStoreRoleCell ⟨(s,b),a⟩ = (q,t) := by
  unfold Tile.Construction.Prefix.Store.rawStorePiece at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((h | h) | (h | h))
      · exact ⟨.inl .start, h.symm⟩
      · exact ⟨.inl .second, h.symm⟩
      · exact ⟨.inl .bridgeStart, h.symm⟩
      · exact ⟨.inl .northCorner, h.symm⟩
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact ⟨.inr (.inl i),he⟩
  · simp only [if_true, Tile.Construction.Prefix.Store.oddTerminal,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · exact ⟨.inr (.inr .topDrop),h.symm⟩
    · exact ⟨.inr (.inr .lowerTurn),h.symm⟩
    · exact ⟨.inr (.inr .eastZero),h.symm⟩
    · exact ⟨.inr (.inr .eastOne),h.symm⟩
    · exact ⟨.inr (.inr .eastDrop),h.symm⟩
    · exact ⟨.inr (.inr .returnPort),h.symm⟩

end Tile.Construction.Prefix.OddCoverage



end

-- source: Tile.Construction.Prefix.StationRouteReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRouteReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem wrap_noLN (s : State) (t : PhysicalTile 3 Label)
    (h : NoLN t) : NoLN (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, lnKey] using h e
  · exact h e

theorem rawStore_noLN (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoLN (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro e
  cases a with
  | inl a =>
    cases a <;>
      simp only [rawStoreRoleCell, storeInitialCell, startTile, startSecondTile,
        bridgeStartTile, northCornerTile, Bool.true_eq, ↓reduceIte, tile2] <;>
      split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i =>
      simp only [rawStoreRoleCell, northRunTile, tile2]
      split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, List.getElem_cons_zero, List.getElem_cons_succ, tile2] <;>
        dsimp <;>
        simp only [tile2] <;>
        split_ifs <;> rfl

theorem shiftedStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (shiftedStoreTile true s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

theorem nativeStoreTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeStoreTile true s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedStore_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoLN (nativeStoreTile true s b q t) := by
  apply nativeStoreTile_noLN
  obtain ⟨⟨q₀,t₀⟩,hm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q₀ t₀ hm
  have ht : NoLN t₀ := by
    have hh := rawStore_noLN s b a
    rw [ha] at hh
    exact hh
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [storeBridge, tile2]
      split_ifs <;> rfl
    · rcases h with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noLN s b q₀ t₀ ht
  · rcases h with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noLN s b q₀ t₀ ht

theorem returnTile_noLN (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoLN (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedReturn_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoLN (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noLN
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noLN s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noLN s b i

theorem nativeLoTile_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLN t) :
    NoLN (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noLN s t h e

theorem shiftedLo_source_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoLN (nativeLoTile true s b q t) := by
  apply nativeLoTile_noLN
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noLN (s : State) (b : Bool) (i : Fin 30) :
    NoLN (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noLN (s : State) (i : Fin 90) :
    NoLN (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noLN (i : Fin 534) :
    NoLN (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noLN (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoLN (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noLN (s : State) (b : Bool) :
    NoLN (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoLN t := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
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

/-- Every actual station source tile is a reader role or avoids the LN
namespace on all faces. Used by targeted physical spelling transport. -/
theorem station_reader_or_noLN (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoLN t := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_reader_or_noLN s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noLN (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noLN i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noLN s b _ i
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    exact fork_noLN s b

theorem lnPort_key (s : State) : lnKey (lnPort s) = some (true,s,0) := by
  unfold lnPort
  split_ifs <;> rfl

/-- The source reader xm face carries only the LN0 or LN1 reader keys. -/
theorem reader_xm_key (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xm).bind lnKey =
      match r with
      | .ln => some (true,s,0)
      | .pb => some (true,s,1)
      | _ => none := by
  cases r <;> cases b <;> by_cases ht : hasTail s = true <;>
    simp [readerTile, rawTile, ht, lnKey, xm, xp, ym, yp, zm, zp]

theorem reader_ln_unique (s s' : State) (b b' : Bool) (r : Role)
    (h : readerTile true s' b' r xm = some (lnPort s)) :
    readerTile true s' b' r = readerTile true s b .ln := by
  have hk := congrArg (fun p : Option Label => p.bind lnKey) h
  rw [reader_xm_key] at hk
  simp only [Option.bind_some, lnPort_key] at hk
  cases r <;> simp only [Option.some.injEq, Prod.mk.injEq, true_and,
    reduceCtorEq] at hk
  all_goals first
    | contradiction
    | (obtain ⟨rfl,hi⟩ := hk; rfl)
    | (obtain ⟨hs,hi⟩ := hk; contradiction)

/-- Every source station tile receiving the LU port on xm is the LN tile.
Non-reader source components are eliminated by a namespace projection;
reader roles are classified structurally, preserving physical aliases. -/
theorem station_ln_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm = some (lnPort s)) : t = readerTile true s b .ln := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noLN s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_ln_unique s s' b b' r hf
  · have hh := hn xm
    rw [hf] at hh
    simp [lnPort_key] at hh

/-- Exact first-edge receiving fibre in the entire canonical typed odd
station family. There is no cross-family containment premise. -/
theorem station_ln_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm (some (lnPort s)) =
      {readerTile true s b .ln} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_ln_receiver_unique s b t ht hf
  · intro he
    subst t
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .ln,?_⟩
      simp [stationPiece, nativePiece, readerPiece]
    · unfold readerTile rawTile lnPort
      split_ifs <;> simp_all [xm, xp, zm]

theorem pbPort_key (s : State) : lnKey (pbPort s) = some (true,s,1) := by
  unfold pbPort
  split_ifs <;> rfl

theorem reader_pb_unique (s s' : State) (b b' : Bool) (r : Role)
    (h : readerTile true s' b' r xm = some (pbPort s)) :
    readerTile true s' b' r = readerTile true s b .pb := by
  have hk := congrArg (fun p : Option Label => p.bind lnKey) h
  rw [reader_xm_key] at hk
  simp only [Option.bind_some, pbPort_key] at hk
  cases r <;> simp only [Option.some.injEq, Prod.mk.injEq, true_and,
    reduceCtorEq] at hk
  all_goals first
    | contradiction
    | (obtain ⟨rfl,hi⟩ := hk; rfl)
    | (obtain ⟨hs,hi⟩ := hk; contradiction)

/-- The LN-to-PB receiver is unique throughout the original typed station
family, using the same source-component exclusion as the first reader edge. -/
theorem station_pb_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xm = some (pbPort s)) : t = readerTile true s b .pb := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noLN s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_pb_unique s s' b b' r hf
  · have hh := hn xm
    rw [hf] at hh
    simp [pbPort_key] at hh

/-- Exact second-edge receiving fibre, scoped to the canonical typed odd
station stock rather than any extended runtime inventory. -/
theorem station_pb_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm (some (pbPort s)) =
      {readerTile true s b .pb} := by
  apply Finset.ext
  intro t
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_pb_receiver_unique s b t ht hf
  · intro he
    subst t
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,b,readerPos b .pb,?_⟩
      simp [stationPiece, nativePiece, readerPiece]
    · unfold readerTile rawTile pbPort
      split_ifs <;> simp_all [xm, xp, zm]

end Tile.Construction.Prefix.StationRouteReceivers



end

-- source: Tile.Construction.Prefix.ReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem wrap_noInput (s : State) (t : PhysicalTile 3 Label)
    (h : NoInput t) : NoInput (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, inputKey] using h e
  · exact h e

theorem rawStore_noInput (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoInput (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro e
  cases a with
  | inl a =>
    cases a <;>
      simp only [rawStoreRoleCell, storeInitialCell, startTile, startSecondTile,
        bridgeStartTile, northCornerTile, Bool.true_eq, ↓reduceIte, tile2] <;>
      split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i =>
      simp only [rawStoreRoleCell, northRunTile, tile2]
      split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, List.getElem_cons_zero, List.getElem_cons_succ, tile2] <;>
        dsimp <;>
        simp only [tile2] <;>
        split_ifs <;> rfl

theorem shiftedStoreTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (shiftedStoreTile true s b q t) := by
  intro e
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h e

theorem nativeStoreTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeStoreTile true s b q t) := by
  intro e
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

theorem shiftedStore_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoInput (nativeStoreTile true s b q t) := by
  apply nativeStoreTile_noInput
  obtain ⟨⟨q₀,t₀⟩,hm,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q₀ t₀ hm
  have ht : NoInput t₀ := by
    have hh := rawStore_noInput s b a
    rw [ha] at hh
    exact hh
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [storeBridge, tile2]
      split_ifs <;> rfl
    · rcases h with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noInput s b q₀ t₀ ht
  · rcases h with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noInput s b q₀ t₀ ht

theorem returnTile_noInput (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoInput (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

theorem shiftedReturn_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoInput (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noInput
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noInput s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noInput s b i

theorem nativeLoTile_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoInput t) :
    NoInput (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noInput s t h e

theorem shiftedLo_source_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoInput (nativeLoTile true s b q t) := by
  apply nativeLoTile_noInput
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noInput (s : State) (b : Bool) (i : Fin 30) :
    NoInput (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noInput (s : State) (i : Fin 90) :
    NoInput (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noInput (i : Fin 534) :
    NoInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noInput (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noInput (s : State) (b : Bool) :
    NoInput (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_reader_or_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoInput t := by
  simp only [nativePiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedStore_source_noInput s b q0 t0 hm
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noInput s b i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noInput s b q0 t0 hm
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noInput s b q0 t0 hm

/-- Every actual station source tile is a reader role or avoids the BI/CP/BRANCH/Q/D
namespaces on all faces. Used by targeted physical spelling transport. -/
theorem station_reader_or_noInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ NoInput t := by
  simp only [stationPiece, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_reader_or_noInput s b q t h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noInput (step s b).2 i
    · simp at h
  · right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noInput i
    · simp at h
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noInput s b _ i
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases h
    exact fork_noInput s b

theorem inputLabel_key (s : State) (k : Input) :
    inputKey (inputLabel s k) = some (true,s,k) := by
  cases k <;> unfold inputLabel <;> split_ifs <;> rfl

/-- Tail wrapping preserves this namespace projection. -/
theorem reader_key_raw (s : State) (b : Bool) (r : Role) (e : Direction 3) :
    (readerTile true s b r e).bind inputKey = (rawTile true s b r e).bind inputKey := by
  simp only [readerTile,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  split_ifs
  · cases h : rawTile true s b r e <;> simp [h,inputKey]
  · rfl

theorem reader_bl_unique (s s' : State) (b' : Bool) (r : Role)
    (hf : readerTile true s' b' r zp = some (inputLabel s .bl)) :
    readerTile true s' b' r = receiver s .bl := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> simp [rawTile,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_en_unique (s s' : State) (b' : Bool) (r : Role)
    (hf : readerTile true s' b' r (xm) = some (inputLabel s (.en))) :
    readerTile true s' b' r = receiver s (.en) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b'  <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_branch_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (inputFace (.branch b)) = some (inputLabel s (.branch b))) :
    readerTile true s' b' r = receiver s (.branch b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_back_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (xp) = some (inputLabel s (.back b))) :
    readerTile true s' b' r = receiver s (.back b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_low_unique (s s' : State) (b' : Bool) (b : Bool) (r : Role)
    (hf : readerTile true s' b' r (inputFace (.low b)) = some (inputLabel s (.low b))) :
    readerTile true s' b' r = receiver s (.low b) := by
  have hk := congrArg (fun v : Option Label => v.bind inputKey) hf
  rw [reader_key_raw] at hk
  simp only [Option.bind_some,inputLabel_key] at hk
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile,inputFace,inputKey,xm,xp,ym,yp,zm,zp] at hk
  all_goals subst s'; rfl

theorem reader_receiver_unique (s s' : State) (b' : Bool) (k : Input) (r : Role)
    (hf : readerTile true s' b' r (inputFace k) = some (inputLabel s k)) :
    readerTile true s' b' r = receiver s k := by
  cases k with
  | bl => exact reader_bl_unique s s' b' r hf
  | en => exact reader_en_unique s s' b' r hf
  | branch b => exact reader_branch_unique s s' b' b r hf
  | back b => exact reader_back_unique s s' b' b r hf
  | low b => exact reader_low_unique s s' b' b r hf

/-- Every semantic reader input receives only its source reader role, over the
entire original odd station stock. Each namespace is classified separately. -/
theorem station_reader_receiver_unique (s : State) (k : Input)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t (inputFace k) = some (inputLabel s k)) : t=receiver s k := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_reader_or_noInput s' b' q t hm with hr | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_receiver_unique s s' b' k r hf
  · have hh := hn (inputFace k)
    rw [hf] at hh
    simp [inputLabel_key] at hh

theorem receiver_input (s : State) (k : Input) :
    receiver s k (inputFace k) = some (inputLabel s k) := by
  cases k with
  | bl | en =>
    by_cases hs : hasTail s=true <;>
      simp [receiver,readerTile,rawTile,inputRole,inputBit,inputFace,inputLabel,
        rawInput,hs,xm,xp,ym,yp,zm,zp]
  | branch b | back b | low b =>
    cases b <;> by_cases hs : hasTail s=true <;>
      simp [receiver,readerTile,rawTile,inputRole,inputBit,inputFace,inputLabel,
        rawInput,hs,xm,xp,ym,yp,zm,zp]

/-- Complete typed odd-source fibres for the remaining five reader inputs. -/
theorem station_reader_fibre (s : State) (k : Input) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (inputFace k) (some (inputLabel s k)) =
      {receiver s k} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_reader_receiver_unique s k t ht hf
  · rintro rfl
    constructor
    · apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
      refine ⟨s,inputBit k,readerPos (inputBit k) (inputRole k),?_⟩
      cases k <;> simp [receiver,stationPiece,nativePiece,readerPiece,inputRole]
    · exact receiver_input s k

end Tile.Construction.Prefix.ReaderRoute



end

-- source: Tile.Construction.Prefix.ReaderSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.ReaderRoute

open Tile.Construction.Prefix.Transition (hasTail)

theorem output_face (s : State) (b : Bool) (k : Edge) :
    readerTile true s b (sourceRole k) (out b k) = some (port s b k) := by
  cases k <;> cases b <;> by_cases hs : Tile.Construction.Prefix.Transition.hasTail s=true <;>
    simp [readerTile,rawTile,sourceRole,out,port,lnPort,pbPort,inputLabel,
      rawInput,hs,xm,xp,ym,yp,zm,zp]

theorem receiving_fibre (s : State) (b : Bool) (k : Edge) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out b k).opposite (some (port s b k)) =
      {readerTile true s b (targetRole k)} := by
  cases k with
  | lu => exact station_ln_fibre s b
  | ln => exact station_pb_fibre s b
  | pb => exact station_reader_fibre s .bl
  | bl => exact station_reader_fibre s .en
  | en =>
    cases b with
    | false =>
      have hop : ym.opposite=yp := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.branch false)
    | true =>
      have hop : yp.opposite=ym := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.branch true)
  | branch => exact station_reader_fibre s (.back b)
  | back =>
    cases b with
    | false =>
      have hop : ym.opposite=yp := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.low false)
    | true =>
      have hop : yp.opposite=ym := by decide
      simpa [out,port,targetRole,receiver,inputFace,inputBit,inputRole,hop] using
          station_reader_fibre s (.low true)

theorem next_position (b : Bool) (k : Edge) :
    nbr (readerPos b (sourceRole k)) (out b k) = readerPos b (targetRole k) := by
  cases k <;> cases b <;> decide

theorem next_fresh (b final : Bool) (k : Edge) :
    readerPos b (targetRole k) ∉ occupied b final k := by
  cases k <;> cases b <;> cases final <;> decide

theorem other_faces (s : State) (b final : Bool) (k : Edge)
    (e : Direction 3) (hne : e ≠ out b k) :
    nbr (readerPos b (sourceRole k)) e ∈ occupied b final k ∨
      readerTile true s b (sourceRole k) e = none := by
  rcases e with ⟨axis,sign⟩
  cases k <;> cases b <;> cases final <;> fin_cases axis <;> cases sign
  all_goals first
    | exact False.elim (hne rfl)
    | exact Or.inl (by decide)
    | (right; simp [sourceRole,readerTile,rawTile,xm,xp,ym,yp,zm,zp])

/-- Every edge in the reader prefix satisfies LocalStepOK, including the
read-guard-blocked alternate EN branch, in the entire typed odd station stock. -/
theorem reader_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (k : Edge)
    (hstrength : 0 < S.glue.strength (port s b k)) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied b final k)
      ⟨(readerPos b (sourceRole k),readerTile true s b (sourceRole k)),out b k,
        (readerPos b (targetRole k),readerTile true s b (targetRole k))⟩ := by
  refine ⟨next_position b k,next_fresh b final k,?_,?_⟩
  · change indexedIncoming S _ (readerTile true s b (sourceRole k)) (out b k) = _
    simp only [indexedIncoming,output_face,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup ((out b k).opposite,some (port s b k)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre (out b k).opposite
            (some (port s b k)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hi,receiving_fibre]
  · intro e he
    rcases other_faces s b final k e he with ho | hb
    · exact Or.inl ho
    · right
      change indexedIncoming S _ (readerTile true s b (sourceRole k)) e = ∅
      rw [indexedIncoming,hb]

/-- RouteOK for the first eight actual station moves, for both exit guards.
The continuation from branchLow into the store remains the next clause. -/
theorem reader_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ k,0 < S.glue.strength (port s b k)) :
    RouteOK S (canonicalIndex S.tileSet) (initialOccupied b final) (readerPiece true s b) := by
  refine ⟨⟨_,reader_localStep S hstock s b final .lu (hstrength .lu)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .ln (hstrength .ln)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .pb (hstrength .pb)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .bl (hstrength .bl)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .en (hstrength .en)⟩,?_⟩
  refine ⟨⟨_,reader_localStep S hstock s b final .branch (hstrength .branch)⟩,?_⟩
  exact ⟨⟨_,reader_localStep S hstock s b final .back (hstrength .back)⟩,True.intro⟩

end Tile.Construction.Prefix.ReaderSchedule



end

-- source: Tile.Construction.Prefix.StoreRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem wrap_noStoreInput (s : State) (t : PhysicalTile 3 Label)
    (h : NoStoreInput t) : NoStoreInput (wrapNative s t) := by
  intro e
  unfold wrapNative
  split_ifs
  · cases ht : t e <;> simpa [ht, storeKey] using h e
  · exact h e

theorem returnTile_noStoreInput (s : State) (b : Bool)
    (i : Fin (returnPoints true (step s b).1).length) :
    NoStoreInput (shiftedReturnTile true s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturnTile_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput s t h e

theorem shiftedReturn_source_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoStoreInput (nativeReturnTile true s b q t) := by
  apply nativeReturnTile_noStoreInput
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  · rcases h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact returnTile_noStoreInput s b i
    · rcases h with ⟨rfl,rfl⟩
      intro e
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact returnTile_noStoreInput s b i

theorem nativeLoTile_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoStoreInput t) :
    NoStoreInput (nativeLoTile true s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noStoreInput s t h e

theorem shiftedLo_source_noStoreInput (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail true s b) :
    NoStoreInput (nativeLoTile true s b q t) := by
  apply nativeLoTile_noStoreInput
  simp only [shiftedLoTail, ↓reduceIte, oddLoTail, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  intro e
  simp only [tile2]
  split_ifs <;> rfl

theorem double_noStoreInput (s : State) (b : Bool) (i : Fin 30) :
    NoStoreInput (doubleTile true s b i) := by
  intro e
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem marker_noStoreInput (s : State) (i : Fin 90) :
    NoStoreInput (markerTile true s i) := by
  intro e
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noStoreInput (i : Fin 534) :
    NoStoreInput (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro e
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_noStoreInput (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoStoreInput (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noStoreInput (s : State) (b : Bool) :
    NoStoreInput (forkTile true s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

theorem native_source_cases (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_map.mp h))
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noStoreInput s b i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedReturn_source_noStoreInput s b q0 t0 hm
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact shiftedLo_source_noStoreInput s b q0 t0 hm

theorem station_source_cases (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ stationPiece true s b) :
    (q,t) ∈ readerPiece true s b ∨ StoreOccurrence s b q t ∨ NoStoreInput t := by
  simp only [stationPiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact native_source_cases s b q t h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact marker_noStoreInput (step s b).2 i
    · simp at h
  · right; right
    split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact backwrite_noStoreInput i
    · simp at h
  · right; right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
    cases he0
    cases he
    exact guide_noStoreInput s b _ i
  · right; right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    cases h
    exact fork_noStoreInput s b

theorem startPort_key (s : State) (b : Bool) :
    storeKey (startPort s b)=some (true,s,b,.start) := by
  unfold startPort
  split_ifs <;> rfl

theorem reader_xp_noStoreInput (s : State) (b : Bool) (r : Role) :
    (readerTile true s b r xp).bind storeKey=none := by
  cases r <;> cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,storeKey,hs,xm,xp,ym,yp,zm,zp]

theorem wrap_key (s : State) (t : PhysicalTile 3 Label) (e : Direction 3) :
    (wrapNative s t e).bind storeKey=(t e).bind storeKey := by
  unfold wrapNative
  split_ifs
  · cases h : t e <;> simp [h,storeKey]
  · rfl

theorem native_xp_key (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (v : Parity × State × Bool × StoreTag)
    (h : (nativeStoreTile true s b q t xp).bind storeKey=some v) :
    (t xp).bind storeKey=some v := by
  unfold nativeStoreTile at h
  split_ifs at h
  · simp at h
  · simp [storeKey] at h
  · simpa only [wrap_key] using h

theorem shifted_xp (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) : shiftedStoreTile true s b q t xp=t xp := by
  simp [shiftedStoreTile,xp,yp,ym]

theorem raw_sa_role (s s' : State) (b b' : Bool) (a : StoreAtom (s',b'))
    (h : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) xp).bind storeKey=some (true,s,b,.start)) :
    s'=s ∧ b'=b ∧ a=Sum.inl StoreInitialRole.start := by
  cases a with
  | inl a =>
    cases a <;> simp [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,tile2,storeKey,xp,xm,ym,yp,zm,zp] at h
    exact ⟨h.1,h.2,rfl⟩
  | inr a =>
    cases a with
    | inl i => simp [rawStoreRoleCell,northRunTile,tile2,storeKey,xp,ym,yp] at h
    | inr a =>
      cases a <;> simp [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
        oddTerminal,tile2,storeKey,xp,xm,ym,yp,zm,zp] at h

theorem normal_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece true s' b')
    (hk : (t xp).bind storeKey=some (true,s,b,.start)) :
    nativeStoreTile true s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile true s' b' q t) = (startCell s b).2 := by
  obtain ⟨a,ha⟩ := rawStore_source_role s' b' q t hr
  have hh : (((rawStoreRoleCell ⟨(s',b'),a⟩).2) xp).bind storeKey=some (true,s,b,.start) := by
    rw [ha]
    exact hk
  obtain ⟨hs,hb,hrole⟩ := raw_sa_role s s' b b' a hh
  subst s'; subst b'; subst a
  change (pos 0 (sourceStartY b) 0,startTile true s b)=(q,t) at ha
  cases ha
  rfl

theorem store_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : StoreOccurrence s' b' q t)
    (hf : t xp=some (startPort s b)) : t=(startCell s b).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind storeKey) hf
  simp only [Option.bind_some,startPort_key] at hk
  have hk1 := native_xp_key s' b' q1 t1 (true,s,b,.start) hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,xp,ym,yp] at hk1
    · cases hmap
      rw [shifted_xp] at hk1
      exact normal_start_unique s s' b b' q0 t0 hraw hk1
  · cases hmap
    rw [shifted_xp] at hk1
    exact normal_start_unique s s' b b' q0 t0 hraw hk1

/-- The full odd station stock has only the actual patched store-start tile
receiving SA on xp. Reader SA outputs are on xm and cannot be receivers. -/
theorem station_start_receiver_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (hf : t xp=some (startPort s b)) : t=(startCell s b).2 := by
  obtain ⟨s',b',q,hm⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  rcases station_source_cases s' b' q t hm with hr | hs | hn
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    have h := reader_xp_noStoreInput s' b' r
    rw [hf] at h
    simp [startPort_key] at h
  · exact store_start_unique s s' b b' q t hs hf
  · have h := hn xp
    rw [hf] at h
    simp [startPort_key] at h

theorem startCell_faces (s : State) (b : Bool) :
    (startCell s b).2=wrapNative s (startTile true s b) := by
  have hs : ∀ z : Int,pos 0 (sourceStartY b) 0 ≠ pos (storeX true) z 2 := by
    intro z he
    have hx := congrArg (fun q : Position 3 => q 0) he
    simp [pos,storeX] at hx
  have hn : northShift (sourceStoreY (step s b).1) (pos 0 (sourceStartY b) 0) ≠
      storeSite s b := by
    intro he
    have hx := congrArg (fun q : Position 3 => q 0) he
    simp [northShift,storeSite,pos] at hx
  ext e
  simp [startCell,nativeStoreTile,shiftedStoreTile,hs,hn]

theorem startCell_input (s : State) (b : Bool) :
    (startCell s b).2 xp=some (startPort s b) := by
  rw [startCell_faces]
  unfold wrapNative startPort
  split_ifs <;> simp [startTile,tile2,xp,xm]

theorem startCell_mem (s : State) (b : Bool) :
    (startCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(startCell s b).1,?_⟩
  have hrole := shiftedStoreRole_mem (Sum.inl (⟨(s,b),Sum.inl StoreInitialRole.start⟩ :
      StorePathRole))
  have hmap : ((startCell s b).1,(startCell s b).2) ∈
      (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) := by
    refine List.mem_map.mpr ⟨_,hrole,?_⟩
    rfl
  simp only [stationPiece,nativePiece,List.mem_append]
  tauto

/-- Exact source fibre at the reader/store seam, including every station
summand and the final shifted/native store patches. -/
theorem station_start_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xp (some (startPort s b)) =
      {(startCell s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact station_start_receiver_unique s b t ht hf
  · rintro rfl
    exact ⟨startCell_mem s b,startCell_input s b⟩

/-- The dependent run length ends exactly one cell below the source crossing. -/
theorem northRun_height (b w : Bool) :
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w := by
  cases b <;> cases w <;> decide

end Tile.Construction.Prefix.StoreRoute



end

-- source: Tile.Construction.Prefix.StoreSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.ResetReceivers

theorem start_position (s : State) (b : Bool) :
    (startCell s b).1 = pos 0 (sourceStartY b) 0 := by
  cases b with
  | false => cases hw : (step s false).1 <;>
      simp [startCell,northShift,sourceStartY,sourceStoreY,hw,pos]
  | true => cases hw : (step s true).1 <;>
      simp [startCell,northShift,sourceStartY,sourceStoreY,hw,pos]

theorem low_output (s : State) (b : Bool) :
    readerTile true s b .branchLow xm = some (startPort s b) := by
  cases b <;> by_cases hs : hasTail s=true <;>
    simp [readerTile,rawTile,startPort,hs,xm,xp,ym,yp,zm,zp]

/-- First store edge in the complete typed odd source inventory. The parent
branchBack cell is occupied; no other face of branchLow is live. -/
theorem store_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : 0<S.glue.strength (startPort s b)) :
    LocalStepOK S (canonicalIndex S.tileSet) (entryOccupied b final)
      ⟨(readerPos b .branchLow,readerTile true s b .branchLow),xm,startCell s b⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (readerPos b .branchLow) xm=(startCell s b).1
    rw [start_position]
    cases b <;> decide
  · change (startCell s b).1 ∉ entryOccupied b final
    rw [start_position]
    cases b <;> cases final <;> decide
  · change indexedIncoming S _ (readerTile true s b .branchLow) xm = _
    simp only [indexedIncoming,low_output,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup (xp,some (startPort s b)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre xp (some (startPort s b)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
    change (canonicalIndex S.tileSet).lookup (xp,some (startPort s b)) = _
    rw [hi,station_start_fibre]
  · intro e he
    by_cases hp : e=(if b then ym else yp)
    · left
      subst e
      have hn : nbr (readerPos b .branchLow) (if b then ym else yp)=readerPos b .branchBack := by
        cases b <;> decide
      change nbr (readerPos b .branchLow) (if b then ym else yp) ∈ entryOccupied b final
      rw [hn]
      exact Finset.mem_insert_self _ _
    · right
      have hb : readerTile true s b .branchLow e=none := by
        simp [readerTile,rawTile,he,hp]
      change indexedIncoming S _ (readerTile true s b .branchLow) e=∅
      rw [indexedIncoming,hb]

/-- Source order of the entire native odd store summand. The crossing inserts
bridge before topDrop, while every dependent north-run index occurs once. -/
theorem store_source_schedule (s : State) (b : Bool) :
    (shiftedStorePiece true s b).map (fun qt => (qt.1,nativeStoreTile true s b qt.1 qt.2)) =
      initialRoles.map (initialCell s b) ++
      (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
      [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
  let rawRun := fun (i : Fin (northRunCount b (step s b).1)) =>
    rawStoreRoleCell ⟨(s,b),Sum.inr (Sum.inl i)⟩
  let trans := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    let y := sourceStoreY (step s b).1
    let shifted := (northShift y qt.1,shiftedStoreTile true s b qt.1 qt.2)
    if qt.1=pos (storeX true) y 2 then [storeBridge true s b,shifted] else [shifted]
  let native := fun (qt : Position 3 × PhysicalTile 3 Label) =>
    (qt.1,nativeStoreTile true s b qt.1 qt.2)
  have hraw : rawStorePiece true s b = initialRoles.map (storeInitialCell (s,b)) ++
      (List.finRange (northRunCount b (step s b).1)).map rawRun ++
      terminalRoles.map (storeTerminalCell (s,b)) := by
    simp [rawStorePiece,initialRoles,terminalRoles,storeInitialCell,storeTerminalCell,
      storeTerminalIndex,oddTerminal,rawRun,rawStoreRoleCell,storeX,List.append_assoc]
  have hn (k : StoreInitialRole) : (storeInitialCell (s,b) k).1 ≠
      pos (storeX true) (sourceStoreY (step s b).1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    have hqy : (storeInitialCell (s,b) k).1 1=sourceStartY b := by cases k <;> rfl
    change (storeInitialCell (s,b) k).1 1=sourceStoreY (step s b).1 at hy
    rw [hqy] at hy
    have hlt : ∀ x w : Bool,sourceStartY x<sourceStoreY w := by decide
    exact (ne_of_lt (hlt b (step s b).1)) hy
  have hinit : ((initialRoles.map (storeInitialCell (s,b))).flatMap trans).map native =
      initialRoles.map (initialCell s b) := by
    simp [initialRoles,trans,native,hn .start,hn .second,hn .bridgeStart,hn .northCorner,
        initialCell]
  have hrunCell (i : Fin (northRunCount b (step s b).1)) :
      (trans (rawRun i)).map native=[northCell s b i] := by
    have hn : (rawRun i).1 ≠ pos (storeX true) (sourceStoreY (step s b).1) 2 := by
      intro he
      have hy := congrArg (fun p : Position 3 => p 1) he
      change sourceStartY b+1+(i.val : Int)=sourceStoreY (step s b).1 at hy
      have hh := northRun_height b (step s b).1
      have hi := i.isLt
      omega
    simp [trans,hn,native,northCell,rawRun]
  have hrun : (((List.finRange (northRunCount b (step s b).1)).map rawRun).flatMap trans).map
      native =
      (List.finRange (northRunCount b (step s b).1)).map (northCell s b) := by
    simp only [List.flatMap_map,List.map_flatMap,hrunCell]
    generalize List.finRange (northRunCount b (step s b).1)=xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa using congrArg (List.cons (northCell s b i)) ih
  have hterminal : ((terminalRoles.map (storeTerminalCell (s,b))).flatMap trans).map native =
      [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
    simp [terminalRoles,trans,native,storeTerminalCell,storeTerminalIndex,oddTerminal,
      terminalCell,bridgeCell,storeX,pos]
  change ((rawStorePiece true s b).flatMap trans).map native = _
  rw [hraw,List.flatMap_append,List.flatMap_append,List.map_append,List.map_append]
  rw [hinit,hrun,hterminal]
  simp [List.append_assoc]

end Tile.Construction.Prefix.StoreSchedule



end

-- source: Tile.Construction.Prefix.StoreComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

/-- Join two checked routes at their common endpoint, inserting only the
strict prefix of the first route into the second route's occupied set. -/
theorem route_join (S : System 3 Label) (index : PortIndex 3 Label)
    (xs ys : List (Position 3 × PhysicalTile 3 Label))
    (middle : Position 3 × PhysicalTile 3 Label) (occupied : Finset (Position 3))
    (hfirst : RouteOK S index occupied (xs ++ [middle]))
    (hsecond : RouteOK S index
      (xs.foldl (fun o m => insert m.1 o) occupied) (middle :: ys)) :
    RouteOK S index occupied (xs ++ middle :: ys) := by
  induction xs generalizing occupied with
  | nil => exact hsecond
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨hfirst.1,hsecond⟩
    | cons b xs => exact ⟨hfirst.1,ih _ hfirst.2 hsecond⟩

end Tile.Construction.Prefix.StoreComposition



end

-- source: Tile.Construction.Prefix.DoubleComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreComposition Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.DoubleSchedule

theorem storePrefix_endpoint (s : State) (b : Bool) :
    storePrefix s b ++ [terminalCell s b .returnPort] =
      initialRoles.map (initialCell s b) ++
        (List.finRange (northRunCount b (step s b).1)).map (northCell s b) ++
        [bridgeCell s b] ++ terminalRoles.map (terminalCell s b) := by
  simp [storePrefix,terminalRoles,List.append_assoc]

end Tile.Construction.Prefix.DoubleComposition



end

-- source: Tile.Construction.Prefix.StockTemplate
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockTemplate

open Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.StockStation

theorem zipIdx_flatMap_length {α β γ : Type} (F : α × Nat → List β) (G : α → List γ)
    (h : ∀ a i, (F (a, i)).length = (G a).length) :
    ∀ (l : List α) (n : Nat), ((l.zipIdx n).flatMap F).length = (l.flatMap G).length
  | [], _ => rfl
  | a :: l, n => by
      show (((a, n) :: l.zipIdx (n + 1)).flatMap F).length = ((a :: l).flatMap G).length
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, h a n,
        zipIdx_flatMap_length F G h l (n + 1)]

theorem flatMap_length_congr {α β γ : Type} (F : α → List β) (G : α → List γ)
    (h : ∀ a, (F a).length = (G a).length) :
    ∀ l : List α, (l.flatMap F).length = (l.flatMap G).length
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, h a,
        flatMap_length_congr F G h l]

theorem storeRows_length (s : State) (b : Bool) :
    (storeRows s b).length = (Tile.Construction.Prefix.StationShift.shiftedStorePiece true s
        b).length := by
  unfold storeRows Tile.Construction.Prefix.StationShift.shiftedStorePiece
  try dsimp only
  apply zipIdx_flatMap_length
  intro a i
  obtain ⟨q, t⟩ := a
  by_cases hq : q = pos (storeX true) (sourceStoreY (step s b).1) 2 <;> simp [hq]

theorem retRows_length (s : State) (b : Bool) :
    (retRows s b).length = (Tile.Construction.Prefix.StationShift.shiftedReturnPiece true s
        b).length := by
  unfold retRows Tile.Construction.Prefix.StationShift.shiftedReturnPiece
  try dsimp only
  apply flatMap_length_congr
  intro i
  by_cases hc : Tile.Construction.Prefix.StationShift.crossesDown true (step s b).1 i =
      true <;> simp [hc]

/-- **The template of `(s, b)` has one row for each cell of the source station** `stationPiece true
s b`, at a variable station: piece by piece, both lists are built from the same path
constructors. -/
theorem templateRows_length (s : State) (b : Bool) :
    (templateRows s b).length = (Tile.Construction.Prefix.Station.stationPiece true s
        b).length := by
  cases ht : hasTail s <;> cases hi : isTrigger s b <;>
    simp [templateRows, tailRows, Tile.Construction.Prefix.Station.stationPiece,
        Tile.Construction.Prefix.Station.nativePiece,
      Tile.Construction.Prefix.Station.patchedGuidePiece,
          Tile.Construction.Prefix.PrefixStructuralReader.readerPiece,
      Tile.Construction.Prefix.StationShift.shiftedLoTail,
          Tile.Construction.Prefix.NativeReturn.oddLoTail,
          Tile.Construction.Prefix.Guide.guidePiece, Tile.Construction.Prefix.Tail.markerPiece,
      Tile.Construction.Prefix.Backwrite.backwritePiece, Tile.Construction.Prefix.Tail.doublePiece,
          ht, hi,
      storeRows_length, retRows_length] <;> omega

end Tile.Construction.Prefix.StockTemplate



end

-- source: Tile.Construction.Prefix.ReaderTemplates
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

noncomputable section

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.SemanticGeometry (suffix)

/-- **The template rows are the station rule's rows**, by definition. -/
theorem qidx_rule (s : QState) (b : Bool) :
    qidx s b = Tile.Construction.Prefix.StockTemplate.templateIdx (sourceState s) b := by
  first
  | rfl
  | simp only [qidx, reader, QReader.indices, qLu, Tile.Construction.Prefix.StockTemplate.templateIdx,
      Tile.Construction.Prefix.StockTemplate.templateRows, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]

end

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReturnPath
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnPath

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers

/-- The semantic role list reproduces the source order and final patches. -/
theorem nativeSource_roles (s : State) (b : Bool) :
    nativeSource s b=(roles s b).map roleCell := by
  simp only [nativeSource,shiftedReturnPiece,roles,List.map_flatMap]
  congr 1
  funext i
  by_cases hc : crossesDown true (step s b).1 i=true
  · simp only [hc,if_true,dif_pos,List.map_cons,List.map_nil]
    rfl
  · simp only [hc,Bool.false_eq_true,if_false,dif_neg,List.map_cons,List.map_nil]
    rfl

/-- Source identity includes the final LO patch; it adds no continuation beyond LO. -/
theorem nativeSchedule_roles (s : State) (b : Bool) :
    nativeSchedule s b=(roles s b).map roleCell ++ [loCell s b] := by
  rw [nativeSchedule,nativeSource_roles]
  rfl

end Tile.Construction.Prefix.ReturnPath



end

-- source: Tile.Construction.Prefix.ReturnOrder
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnOrder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ResetReceivers

/-- Pure source-order identity; payloads remain abstract, so no states or
physical tiles are enumerated to establish the flatMap order. -/
theorem flatMap_order {α : Type} (w : Bool) (path : Fin (returnPoints true w).length → α)
    (bridge lo : α) :
    ((List.finRange (returnPoints true w).length).flatMap fun i =>
      if crossesDown true w i then [path i,bridge] else [path i]) ++ [lo]=
    List.ofFn (ordered w path bridge lo) := by
  cases w <;> rfl

/-- The explicit source-indexed schedule is exactly the original two patched
source lists, including the one inserted bridge and retained LO endpoint. -/
theorem nativeSchedule_order (s : State) (b : Bool) :
    nativeSchedule s b=List.ofFn (move s b) := by
  rw [nativeSchedule_roles]
  have hm : (roles s b).map roleCell=
      (List.finRange (returnPoints true (step s b).1).length).flatMap (fun i =>
        if crossesDown true (step s b).1 i then [pathCell s b i,bridgeCell s b]
        else [pathCell s b i]) := by
    simp only [roles,List.map_flatMap]
    congr 1
    funext i
    split_ifs <;> rfl
  rw [hm]
  exact flatMap_order (step s b).1 (pathCell s b) (bridgeCell s b) (loCell s b)

end Tile.Construction.Prefix.ReturnOrder



end

-- source: Tile.Construction.Prefix.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.GuideInterior

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.ReturnPath

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.OddContinuation

open Tile.Construction.Prefix.ReaderSchedule Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.DoubleComposition

open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.ReturnOrder

theorem backwriteSegment_append (lo m n : Nat)
    (hbound : lo + (m+n) ≤ 534) :
    backwriteSegment lo (m+n) hbound =
      backwriteSegment lo m (by omega) ++
      backwriteSegment (lo+m) n (by omega) := by
  unfold backwriteSegment
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg backwriteCell
  apply Fin.ext
  simp [Fin.natAdd,Nat.add_assoc]

/-- The indexed eight-segment expression is exactly the source's complete
BACKWRITE role order. This is an append recurrence, not a tile census. -/
theorem bwTail_full_eq_segment :
    bwTail 8 (by decide) = backwriteSegment 0 534 (by decide) := by
  simp only [bwTail,bwSegment,bwStart,bwLength,
    Nat.reduceSub,Nat.reduceAdd]
  rw [backwriteSegment_append 0 15 519 (by decide)]
  rw [backwriteSegment_append 15 105 414 (by decide)]
  rw [backwriteSegment_append 120 71 343 (by decide)]
  rw [backwriteSegment_append 191 76 267 (by decide)]
  rw [backwriteSegment_append 267 72 195 (by decide)]
  rw [backwriteSegment_append 339 52 143 (by decide)]
  rw [backwriteSegment_append 391 66 77 (by decide)]
  rfl

theorem bwSegment_full_eq_backwritePiece :
    backwriteSegment 0 534 (by decide) =
      Tile.Construction.Prefix.Backwrite.backwritePiece := by
  unfold backwriteSegment Tile.Construction.Prefix.Backwrite.backwritePiece
  rw [← List.ofFn_eq_map]
  apply congrArg List.ofFn
  funext i
  simp [backwriteCell,Tile.Construction.Prefix.Backwrite.backwritePoint]

theorem bwTail_full_eq_backwritePiece :
    bwTail 8 (by decide) =
      Tile.Construction.Prefix.Backwrite.backwritePiece :=
  bwTail_full_eq_segment.trans bwSegment_full_eq_backwritePiece

theorem tail_not_trigger (s : State) (b : Bool)
    (ht : hasTail s = true) : isTrigger s b = false := by
  by_cases hb : isTrigger s b = true
  · obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hb
    simp only [hasTail,hp] at ht
    cases ht
  · exact Bool.eq_false_iff.mpr hb

theorem readerPiece_split (s : State) (b : Bool) :
    readerPiece true s b = readerHead s b ++
      [(readerPos b .branchLow,readerTile true s b .branchLow)] := by
  rfl

theorem readerHead_fold (s : State) (b final : Bool) :
    (readerHead s b).foldl (fun o m => insert m.1 o)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final) =
      entryOccupied b final := by
  simp only [readerHead,entryOccupied,Tile.Construction.Prefix.ReaderSchedule.occupied,
    Tile.Construction.Prefix.ReaderSchedule.roles,Tile.Construction.Prefix.ReaderSchedule.ordinal,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,
    List.foldl_cons,List.foldl_nil]

theorem nativeThroughLo_first (s : State) (b : Bool) :
    nativeThroughLo s b = startCell s b ::
      (nativeThroughLo s b).drop 1 := by
  have hlen : 0 < (nativeThroughLo s b).length := by
    simp [nativeThroughLo,storePrefix,initialRoles]
  have hhead : (nativeThroughLo s b)[0]'hlen = startCell s b := by
    simp [nativeThroughLo,storePrefix,initialRoles,initialCell,
      startCell,storeInitialCell]
  simpa only [Nat.zero_add,List.drop_zero,hhead] using
    (List.cons_getElem_drop_succ (l := nativeThroughLo s b) (n := 0)
      (h := hlen)).symm

/-- Complete odd source station route through its fork, with the reader
segment attached at its true seven-cell occupied cut. -/
theorem station_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (readerPiece true s b ++ nativeThroughLo s b ++
        stationContinuation s b) := by
  have hreader : RouteOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (readerHead s b ++
        [(readerPos b .branchLow,readerTile true s b .branchLow)]) := by
    rw [←readerPiece_split]
    exact reader_routeOK S hstock s b final (fun k => hstrength _)
  have hpost := station_postReader_routeOK S hstock s b final hstrength
  have hsplit : nativeThroughLo s b ++ stationContinuation s b =
      startCell s b ::
        ((nativeThroughLo s b).drop 1 ++ stationContinuation s b) := by
    rw [nativeThroughLo_first]
    rfl
  have hsecond : RouteOK S (canonicalIndex S.tileSet)
      (entryOccupied b final)
      ((readerPos b .branchLow,readerTile true s b .branchLow) ::
        (nativeThroughLo s b ++ stationContinuation s b)) := by
    rw [hsplit]
    exact ⟨⟨xm,store_entry_localStep S hstock s b final (hstrength _)⟩,
      (by rw [←hsplit]; exact hpost)⟩
  have hr := Tile.Construction.Prefix.StoreComposition.route_join S
    (canonicalIndex S.tileSet) (readerHead s b)
    (nativeThroughLo s b ++ stationContinuation s b)
    (readerPos b .branchLow,readerTile true s b .branchLow)
    (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final) hreader (by
      rw [readerHead_fold]
      exact hsecond)
  rw [readerPiece_split,List.append_assoc]
  simpa only [List.singleton_append,List.append_assoc] using hr

theorem doublePiece_eq_ofFn (s : State) (b : Bool) :
    doublePiece true s b = List.ofFn (doubleCell s b) := by
  change (List.finRange 30).map (doubleCell s b) = List.ofFn (doubleCell s b)
  rw [←List.ofFn_eq_map]

theorem nativePiece_eq_route (s : State) (b : Bool) :
    nativePiece true s b = readerPiece true s b ++ nativeThroughLo s b := by
  have hstore := store_source_schedule s b
  have hreturn := nativeSchedule_order s b
  unfold nativePiece nativeThroughLo
  rw [hstore,←storePrefix_endpoint,doublePiece_eq_ofFn]
  rw [←hreturn]
  unfold nativeSchedule Tile.Construction.Prefix.ReturnPath.nativeSource
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

theorem markerPiece_eq_ofFn (s : State) (b : Bool) :
    markerPiece true (step s b).2 = List.ofFn (markerCell s b) := by
  unfold markerPiece
  rw [←List.ofFn_eq_map]
  rfl

theorem patchedGuidePiece_eq_ofFn (s : State) (b : Bool) :
    patchedGuidePiece true s b = List.ofFn (guideCell s b) := by
  unfold patchedGuidePiece Tile.Construction.Prefix.Guide.guidePiece
  rw [List.map_map,←List.ofFn_eq_map]
  rfl

/-- The checked route is the original `stationPiece` constructor order,
including the trigger's source BACKWRITE list. -/
theorem stationPiece_eq_route (s : State) (b : Bool) :
    stationPiece true s b =
      readerPiece true s b ++ nativeThroughLo s b ++ stationContinuation s b := by
  rw [stationPiece,nativePiece_eq_route]
  rw [markerPiece_eq_ofFn,patchedGuidePiece_eq_ofFn]
  change (readerPiece true s b ++ nativeThroughLo s b) ++
    (if hasTail s then List.ofFn (markerCell s b) else []) ++
    (if isTrigger s b then Tile.Construction.Prefix.Backwrite.backwritePiece else []) ++
    List.ofFn (guideCell s b) ++ [forkCell s b] = _
  by_cases ht : hasTail s = true
  · have hb := tail_not_trigger s b ht
    simp only [stationContinuation,ht,hb,Bool.false_eq_true,ite_true,ite_false,
      List.nil_append,List.append_nil,List.append_assoc]
  · by_cases hb : isTrigger s b = true
    · simp only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,ite_true,←bwTail_full_eq_backwritePiece,
        List.nil_append,List.append_assoc]
    · simp only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,List.nil_append,List.append_assoc]

theorem stationPiece_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final)
      (stationPiece true s b) := by
  rw [stationPiece_eq_route]
  exact station_routeOK S hstock s b final hstrength

end Tile.Construction.Prefix.GuideFork



end

-- source: Tile.Construction.Prefix.PositiveParent
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PositiveParent

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station

/-- Source station positions are distinct for every odd state and read bit.
This is extracted from the same constructor-level freshness checks as the
parent chain, without any occurrence enumeration. -/
theorem station_positions_nodup (s : State) (b : Bool) :
    ((stationPiece true s b).map Prod.fst).Nodup := by
  exact routeOK_positions_nodup sourceSystem (canonicalIndex sourceSystem.tileSet)
    _ _ (Tile.Construction.Prefix.GuideFork.stationPiece_routeOK sourceSystem rfl s b true
      (fun _ => Nat.one_pos))

end Tile.Construction.Prefix.PositiveParent



end

-- source: Tile.Construction.Prefix.ReaderStationSides
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.ReaderStock

/-- **Driver-table fact.** Every station is ordinary (class 0), or a tail station
(class 1) that writes the bit it reads, or the trigger station (class 2), which reads
and writes `false`.  These are the facts the geometry selector `qkind` relies on;
they are a property of the literal driver table, checked per entry. -/
theorem qcls_cases (s : QState) (b : Bool) :
    qcls s b = 0 ∨ (qcls s b = 1 ∧ (qdelta s b).1 = b) ∨
      (qcls s b = 2 ∧ b = false ∧ (qdelta s b).1 = false) := by
  cases s <;> cases b <;> decide

/-- A geometry is the common reader prefix followed by its suffix. -/
theorem qsuffix_coordinates {b : Bool} (k : GeometryKind b) :
    k.coordinates readerGeometries = readerPrefix b ++ qsuffix k := by
  cases k <;> rfl

/-- The cells of a station template, at a variable station. -/
theorem qgeom_qgeoOf (s : QState) (b : Bool) :
    qgeom (qgeoOf s b) = readerPrefix b ++ qsuffix (qkindOf s b) :=
  (GeometryCatalog.at_ordinal readerGeometries (qkindOf s b)).trans (qsuffix_coordinates _)

/-- The row ordinals of a station template, at a variable station: the LU row is
`qLu s` by construction. -/
theorem qidx_eq (s : QState) (b : Bool) :
    qidx s b = qLu s :: Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 1) ::
      Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 2) ::
          Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 3) ::
      Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 4) ::
          Tile.Construction.Prefix.Stock.q6Idx (.branch (sourceState s) b 0) ::
      (Tile.Construction.Prefix.StockTemplate.tailRows (sourceState s) b).map
          Tile.Construction.Prefix.Stock.q6Idx := (rfl)

/-- The station class decides the tail and trigger flags of the source state. -/
theorem class_flags (src : Tile.Construction.Prefix.State.State) (b : Bool) :
    (Tile.Construction.Prefix.Transition.stationClass src b = 0 →
      Tile.Construction.Prefix.Transition.isTrigger src b = false ∧
          Tile.Construction.Prefix.Transition.hasTail src = false) ∧
    (Tile.Construction.Prefix.Transition.stationClass src b = 1 →
      Tile.Construction.Prefix.Transition.isTrigger src b = false ∧
          Tile.Construction.Prefix.Transition.hasTail src = true) ∧
    (Tile.Construction.Prefix.Transition.stationClass src b = 2 →
      Tile.Construction.Prefix.Transition.isTrigger src b = true ∧
          Tile.Construction.Prefix.Transition.hasTail src = false) := by
  have hnt : Tile.Construction.Prefix.Transition.isTrigger src b = true →
      Tile.Construction.Prefix.Transition.hasTail src = false := by
    intro h
    obtain ⟨p, rfl, hp, -⟩ := (Tile.Construction.Prefix.Transition.trigger_iff src b).mp h
    have hn : ¬ ([false, false, false] <+: p.1) := by
      rw [hp]; intro hpre; have := hpre.length_le; simp at this
    simp [Tile.Construction.Prefix.Transition.hasTail, hn]
  unfold Tile.Construction.Prefix.Transition.stationClass
  cases hi : Tile.Construction.Prefix.Transition.isTrigger src b <;>
    cases ht : Tile.Construction.Prefix.Transition.hasTail src <;> simp_all

/-- **The geometry suffix of a station is the source suffix at its typed state.**  At a variable
station, from the two driver-table facts `sourceState_writtenBit` and `sourceState_stationClass` and
the class cases `qcls_cases`. -/
theorem qsuffix_source (s : QState) (b : Bool) :
    qsuffix (qkindOf s b) =
      Tile.Construction.Passes.Lift.SemanticGeometry.suffix b
          (Tile.Construction.Prefix.Transition.step (sourceState s) b).1
        (Tile.Construction.Prefix.Transition.hasTail (sourceState s))
        (Tile.Construction.Prefix.Transition.isTrigger (sourceState s) b) := by
  have hc := Tile.Construction.Prefix.StationTemplateAgreement.sourceState_stationClass s b
  rw [Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit]
  unfold qkindOf
  obtain ⟨h0, h1, h2⟩ := class_flags (sourceState s) b
  rcases qcls_cases s b with h | ⟨h, hw⟩ | ⟨h, hb, hw⟩
  · obtain ⟨hi, ht⟩ := h0 (hc.trans h)
    rw [h, hi, ht]
    generalize (qdelta s b).1 = c
    cases b <;> cases c <;> rfl
  · obtain ⟨hi, ht⟩ := h1 (hc.trans h)
    rw [h, hi, ht, hw]
    cases b <;> rfl
  · subst hb
    obtain ⟨hi, ht⟩ := h2 (hc.trans h)
    rw [h, hi, ht, hw]
    rfl

/-- The template has as many cells as row ordinals: both are the cells of the source station. -/
theorem qlen_ok (s : QState) (b : Bool) :
    (qgeom (qgeoOf s b)).length = (qidx s b).length := by
  rw [qgeom_qgeoOf, qsuffix_source, ← Tile.Construction.Passes.Lift.SemanticGeometry.positions_eq,
    ← Tile.Construction.Passes.Lift.SemanticGeometry.station_positions, List.length_map,
    ← Tile.Construction.Prefix.StockTemplate.templateRows_length, qidx_rule,
        Tile.Construction.Prefix.StockTemplate.templateIdx, List.length_map]

/-- The cells of the template are its geometry. -/
theorem qtemplate_fst (s : QState) (b : Bool) :
    (qtemplate s b).map Prod.fst = qgeom (qgeoOf s b) :=
  List.map_fst_zip (Nat.le_of_eq (qlen_ok s b))

/-- The cells of a station template are the source station cells. -/
theorem qgeom_positions (s : QState) (b : Bool) :
    qgeom (qgeoOf s b) =
      Tile.Construction.Passes.Lift.SemanticGeometry.positions b
          (Tile.Construction.Prefix.Transition.step (sourceState s) b).1
        (Tile.Construction.Prefix.Transition.hasTail (sourceState s))
        (Tile.Construction.Prefix.Transition.isTrigger (sourceState s) b) := by
  rw [qgeom_qgeoOf, qsuffix_source, ← Tile.Construction.Passes.Lift.SemanticGeometry.positions_eq]

/-- The source station cells are distinct (the constructor-level freshness of the source route). -/
theorem positions_nodup (s : QState) (b : Bool) :
    (Tile.Construction.Passes.Lift.SemanticGeometry.positions b
        (Tile.Construction.Prefix.Transition.step (sourceState s) b).1
        (Tile.Construction.Prefix.Transition.hasTail (sourceState s))
        (Tile.Construction.Prefix.Transition.isTrigger (sourceState s) b)).Nodup := by
  rw [← Tile.Construction.Passes.Lift.SemanticGeometry.station_positions]
  exact Tile.Construction.Prefix.PositiveParent.station_positions_nodup _ _

theorem pos_0 (x y z : ℤ) : pos x y z 0 = x := rfl

theorem pos_1 (x y z : ℤ) : pos x y z 1 = y := rfl

theorem pos_2 (x y z : ℤ) : pos x y z 2 = z := rfl

theorem pos_ext {q : Position 3} {x y z : ℤ} (h0 : q 0 = x) (h1 : q 1 = y)
    (h2 : q 2 = z) : q = pos x y z := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨n + 3, h⟩ => exact absurd h (by omega)

theorem goodUp_intro {b w : Bool} {x y z : ℤ}
    (h1 : 0 ≤ z → -1 ≤ x) (h2 : 0 ≤ z → x ≤ 31) (h3 : 0 ≤ z → x = -1 → z ≤ 2)
    (h4 : 0 ≤ z → x = -1 → y ≠ 1 ∨ z ≠ 0) (h5 : 0 ≤ z → x = 31 → (y = 1 ∧ z = 0) ∨ 6 ≤ z)
    (h6 : 0 ≤ z → x = 2 → z = 0 → y = 1 ∨ y =
        Tile.Construction.Prefix.PrefixStructuralReader.branchY b ∨
      y = Tile.Construction.Prefix.Store.sourceStoreY w + 1) :
    GoodUp b w x y z :=
  fun hz => ⟨h1 hz, h2 hz, fun hx => ⟨h3 hz hx, h4 hz hx⟩, h5 hz, h6 hz⟩

theorem good_of_up {b w tail trig : Bool} {x y z : ℤ} (hz : 0 ≤ z)
    (hu : GoodUp b w x y z) : Good b w tail trig x y z :=
  ⟨hu, fun h => absurd h (by omega)⟩

theorem good_of_down {b w tail trig : Bool} {x y z : ℤ} (hz : z < 0)
    (hd : GoodDown w tail trig x y z) : Good b w tail trig x y z :=
  ⟨fun h => absurd h (by omega), hd⟩

/-- A cell with `0 ≤ x ≤ 30` other than `x = 2`, or with `3 ≤ x ≤ 30`, at `z ≥ 0`, meets no
boundary clause. -/
theorem good_of_inner {b w tail trig : Bool} {x y z : ℤ} (hz : 0 ≤ z)
    (hx1 : 3 ≤ x) (hx2 : x ≤ 30) : Good b w tail trig x y z :=
  good_of_up hz (goodUp_intro (fun _ => by omega) (fun _ => by omega) (fun _ _ => by omega)
    (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega))

theorem reader_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
          (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b)) :
    Good b w tail trig (q 0) (q 1) (q 2) := by
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Tile.Construction.Prefix.PrefixStructuralReader.readerPos, pos_0, pos_1, pos_2] <;>
    exact good_of_up (by omega) (goodUp_intro (fun _ => by omega) (fun _ => by omega)
      (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega))

theorem rawStore_facts (b w : Bool) (r : Position 3)
    (hr : r ∈ Tile.Construction.Passes.Lift.SemanticGeometry.rawStore b w) :
    -1 ≤ r 0 ∧ r 0 ≤ 2 ∧ 0 ≤ r 2 ∧ r 2 ≤ 2 ∧
      (r 0 = -1 → r 2 = 0 → r 1 = Tile.Construction.Prefix.Store.sourceStartY b) ∧
      (r 0 = 2 → r 2 = 0 → r 1 = Tile.Construction.Prefix.Store.sourceStoreY w) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.rawStore at hr
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and,
    List.not_mem_nil, or_false, or_assoc] at hr
  rcases hr with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pos_0, pos_1, pos_2] <;>
    exact ⟨by omega, by omega, by omega, by omega, fun _ _ => by omega, fun _ _ => by omega⟩

theorem store_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.store b w) :
        Good b w tail trig (q 0) (q 1) (q 2) := by
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w <;> simp [Tile.Construction.Prefix.Store.sourceStoreY]
  have hS : Tile.Construction.Prefix.Store.sourceStartY b = 3 ∨
      Tile.Construction.Prefix.Store.sourceStartY b = -1 := by
    cases b <;> simp [Tile.Construction.Prefix.Store.sourceStartY]
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.store at hq
  try dsimp only at hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  try dsimp only at hq
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := rawStore_facts b w r hr
  have hshift : q = Tile.Construction.Prefix.StationShift.northShift
      (Tile.Construction.Prefix.Store.sourceStoreY w) r ∨
      q = pos (-1) (Tile.Construction.Prefix.Store.sourceStoreY w) 2 := by
    split at hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h
      · exact Or.inr h
      · exact Or.inl h
    · exact Or.inl (List.mem_singleton.mp hq)
  rcases hshift with rfl | rfl
  · unfold Tile.Construction.Prefix.StationShift.northShift
    simp only [pos_0, pos_1, pos_2]
    by_cases hle : Tile.Construction.Prefix.Store.sourceStoreY w ≤ r 1
    · rw [if_pos hle]
      exact good_of_up r2 (goodUp_intro (fun _ => r0) (fun _ => by omega) (fun _ _ => r3)
        (fun _ hx => by
          by_cases hz0 : r 2 = 0
          · have := r4 hx hz0
            omega
          · omega)
        (fun _ _ => by omega) (fun _ hx hz0 => by have := r5 hx hz0; omega))
    · rw [if_neg hle]
      exact good_of_up r2 (goodUp_intro (fun _ => r0) (fun _ => by omega) (fun _ _ => r3)
        (fun _ hx => by
          by_cases hz0 : r 2 = 0
          · have := r4 hx hz0
            omega
          · omega)
        (fun _ _ => by omega) (fun _ hx hz0 => by have := r5 hx hz0; omega))
  · simp only [pos_0, pos_1, pos_2]
    exact good_of_up (by omega) (goodUp_intro (fun _ => by omega) (fun _ => by omega)
      (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega))

theorem doublePoints_facts (Y : ℤ) (p : Tile.Construction.Prefix.NativeReturn.Pt)
    (hp : p ∈ Tile.Construction.Prefix.Tail.doublePoints Y) :
    p.2.1 = Y ∧ 2 ≤ p.1 ∧ p.1 ≤ 4 ∧ -14 ≤ p.2.2 ∧ p.2.2 ≤ -1 := by
  have hr := Tile.Construction.Prefix.PathGeometry.doublePoints_rectangle Y p hp
  refine ⟨?_, hr⟩
  simp only [Tile.Construction.Prefix.Tail.doublePoints, List.mem_append, List.mem_cons,
      List.mem_map,
    List.mem_range, List.not_mem_nil, or_false, or_assoc] at hp
  rcases hp with ⟨k, -, rfl⟩ | rfl | rfl | ⟨k, -, rfl⟩ | rfl | ⟨k, -, rfl⟩ <;> rfl

theorem double_good (b w trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.double w) :
        Good b w true trig (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.double at hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hp : Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i ∈
      Tile.Construction.Prefix.Tail.doublePoints (Tile.Construction.Prefix.Store.sourceStoreY w +
          1) := by
    unfold Tile.Construction.Prefix.Tail.doublePoint
    exact List.getElem_mem _
  change Good b w true trig
    (Tile.Construction.Prefix.Tail.doublePoint (Tile.Construction.Prefix.Store.sourceStoreY w + 1)
        i).1
    (Tile.Construction.Prefix.Tail.doublePoint (Tile.Construction.Prefix.Store.sourceStoreY w + 1)
        i).2.1
    (Tile.Construction.Prefix.Tail.doublePoint (Tile.Construction.Prefix.Store.sourceStoreY w + 1)
        i).2.2
  generalize Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i = p at hp ⊢
  obtain ⟨hy, hx1, hx2, hz1, hz2⟩ := doublePoints_facts _ p hp
  exact good_of_down (by omega) (fun _ => ⟨by omega, Or.inl rfl, fun _ =>
      ⟨by omega, fun _ _ => hy⟩⟩)

theorem oddReturn_facts (w : Bool) (p : Tile.Construction.Prefix.NativeReturn.Pt)
    (hp : p ∈ Tile.Construction.Prefix.NativeReturn.oddReturnPoints w) :
    3 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2.2 := by
  simp only [Tile.Construction.Prefix.NativeReturn.oddReturnPoints, List.mem_append, List.mem_cons,
    List.mem_map, List.mem_range, List.not_mem_nil, or_false, or_assoc] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | ⟨k, -, rfl⟩ | rfl | ⟨k, -, rfl⟩ | rfl | rfl | rfl |
    rfl <;> exact ⟨by simp, by simp, by simp⟩

theorem returning_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.returning w) :
        Good b w tail trig (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.returning at hq
  try dsimp only at hq
  obtain ⟨i, -, hq⟩ := List.mem_flatMap.mp hq
  try dsimp only at hq
  have hp : Tile.Construction.Prefix.NativeReturn.returnPoint true w i ∈
      Tile.Construction.Prefix.NativeReturn.oddReturnPoints w := by
    unfold Tile.Construction.Prefix.NativeReturn.returnPoint
    exact List.getElem_mem _
  have hq' : q = Tile.Construction.Prefix.StationShift.northShift
      (Tile.Construction.Prefix.Store.sourceStoreY w)
        (pos (Tile.Construction.Prefix.NativeReturn.returnPoint true w i).1
          (Tile.Construction.Prefix.NativeReturn.returnPoint true w i).2.1
          (Tile.Construction.Prefix.NativeReturn.returnPoint true w i).2.2) ∨
      q = pos 5 (Tile.Construction.Prefix.Store.sourceStoreY w) 3 := by
    split at hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      exact hq
    · exact Or.inl (List.mem_singleton.mp hq)
  generalize Tile.Construction.Prefix.NativeReturn.returnPoint true w i = p at hp hq'
  obtain ⟨hx1, hx2, hz⟩ := oddReturn_facts w p hp
  rcases hq' with rfl | rfl
  · unfold Tile.Construction.Prefix.StationShift.northShift
    simp only [pos_0, pos_1, pos_2]
    exact good_of_inner hz hx1 (by omega)
  · simp only [pos_0, pos_1, pos_2]
    exact good_of_inner (by omega) (by omega) (by omega)

theorem lo_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ [Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w)
      (pos 7 1 0)]) : Good b w tail trig (q 0) (q 1) (q 2) := by
  rw [List.mem_singleton] at hq
  subst hq
  unfold Tile.Construction.Prefix.StationShift.northShift
  simp only [pos_0, pos_1, pos_2]
  exact good_of_inner (by omega) (by omega) (by omega)

theorem marker_good (b w trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.marker) :
        Good b w true trig (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.marker at hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hp : Tile.Construction.Prefix.Tail.markerPoint i ∈
      Tile.Construction.Prefix.Tail.markerPoints := by
    unfold Tile.Construction.Prefix.Tail.markerPoint
    exact List.getElem_mem _
  change Good b w true trig (Tile.Construction.Prefix.Tail.markerPoint i).1
    (Tile.Construction.Prefix.Tail.markerPoint i).2.1 (Tile.Construction.Prefix.Tail.markerPoint
        i).2.2
  generalize Tile.Construction.Prefix.Tail.markerPoint i = p at hp ⊢
  have hz := Tile.Construction.Prefix.PathGeometry.marker_z_neg p hp
  have hx := Tile.Construction.Prefix.PathGeometry.marker_x_bounds p hp
  have hav := Tile.Construction.Prefix.PathGeometry.marker_avoids_double_rectangle p hp
  exact good_of_down hz (fun _ => ⟨by omega, Or.inl rfl, fun _ => ⟨by omega, fun _ _ => by omega⟩⟩)

theorem backwrite_good (b w tail : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.backwrite) :
        Good b w tail true (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.backwrite at hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hp : Tile.Construction.Prefix.Backwrite.backwritePoint i ∈
      Tile.Construction.Prefix.Backwrite.backwritePoints := by
    unfold Tile.Construction.Prefix.Backwrite.backwritePoint
    exact List.getElem_mem _
  change Good b w tail true (Tile.Construction.Prefix.Backwrite.backwritePoint i).1
    (Tile.Construction.Prefix.Backwrite.backwritePoint i).2.1
        (Tile.Construction.Prefix.Backwrite.backwritePoint i).2.2
  generalize Tile.Construction.Prefix.Backwrite.backwritePoint i = p at hp ⊢
  have hz := Tile.Construction.Prefix.PathGeometry.backwrite_z_neg p hp
  have hx := Tile.Construction.Prefix.PathGeometry.backwrite_x_le p hp
  exact good_of_down hz (fun _ => ⟨by omega, Or.inr rfl, fun h => absurd h (by decide)⟩)

theorem getElem_succ_mem_drop_one {α : Type} :
    ∀ (l : List α) (i : Nat) (h : i + 1 < l.length), l[i + 1] ∈ l.drop 1
  | [], _, h => absurd h (by simp)
  | _ :: t, i, h => by
    simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_succ]
    exact List.getElem_mem _

theorem guide_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.guide) :
        Good b w tail trig (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.guide at hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hp : Tile.Construction.Prefix.Guide.thisPoint i ∈
      Tile.Construction.Prefix.Guide.guidePoints.drop 1 :=
    getElem_succ_mem_drop_one Tile.Construction.Prefix.Guide.guidePoints i.val
      (by rw [Tile.Construction.Prefix.Guide.guide_length]; omega)
  change Good b w tail trig (Tile.Construction.Prefix.Guide.thisPoint i).1
    (Tile.Construction.Prefix.Guide.thisPoint i).2.1 (Tile.Construction.Prefix.Guide.thisPoint
        i).2.2
  generalize Tile.Construction.Prefix.Guide.thisPoint i = p at hp ⊢
  obtain ⟨hx8, hz0⟩ := Tile.Construction.Prefix.PathGeometry.guide_bounds p hp
  obtain ⟨hx31, heast⟩ := Tile.Construction.Prefix.PathGeometry.guide_east p hp
  have h31 : p.1 = 31 → (p.2.1 = 1 ∧ p.2.2 = 0) ∨ 6 ≤ p.2.2 := fun hx => (heast hx).symm
  exact good_of_up hz0 (goodUp_intro (fun _ => by omega) (fun _ => hx31) (fun _ _ => by omega)
    (fun _ _ => by omega) (fun _ => h31) (fun _ _ _ => by omega))

/-- **Every cell of a station lies in its region.**  By the station's pieces. -/
theorem positions_good (b w tail trig : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trig) :
    Good b w tail trig (q 0) (q 1) (q 2) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions at hq
  simp only [List.mem_append] at hq
  rcases hq with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact reader_good b w tail trig q h
  · exact store_good b w tail trig q h
  · cases tail
    · simp at h
    · exact double_good b w trig q h
  · exact returning_good b w tail trig q h
  · exact lo_good b w tail trig q h
  · cases tail
    · simp at h
    · exact marker_good b w trig q h
  · cases trig
    · simp at h
    · exact backwrite_good b w tail q h
  · exact guide_good b w tail trig q h
  · rw [List.mem_singleton] at h
    subst h
    simp only [pos_0, pos_1, pos_2]
    exact good_of_up (by omega) (goodUp_intro (fun _ => by omega) (fun _ => by omega)
      (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ _ => by omega))

/-- Neither exit is a station cell: both lie on the plane `x = 31` below height six, off
the fork. -/
theorem exits_not_mem (b w tail trig : Bool) :
    pos 31 1 1 ∉ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trig ∧
      pos 31 2 0 ∉ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trig := by
  constructor
  · intro h
    have hu := (positions_good b w tail trig _ h).1 (by decide)
    rcases hu.2.2.2.1 rfl with ⟨_, h2⟩ | h2 <;> exact absurd h2 (by decide)
  · intro h
    have hu := (positions_good b w tail trig _ h).1 (by decide)
    rcases hu.2.2.2.1 rfl with ⟨h2, _⟩ | h2 <;> exact absurd h2 (by decide)

/-- The template and its next-station exit have distinct positions. -/
theorem qnodup_next (s : QState) (b : Bool) :
    ((qtemplate s b).map Prod.fst ++ [pos 31 1 1]).Nodup := by
  rw [qtemplate_fst, qgeom_positions]
  apply List.Nodup.append (positions_nodup s b) (by simp)
  intro p hp hexit
  have heq := List.mem_singleton.mp hexit
  subst p
  exact (exits_not_mem _ _ _ _).1 hp

/-- The template and its completed-pass exit have distinct positions. -/
theorem qnodup_done (s : QState) (b : Bool) :
    ((qtemplate s b).map Prod.fst ++ [pos 31 2 0]).Nodup := by
  rw [qtemplate_fst, qgeom_positions]
  apply List.Nodup.append (positions_nodup s b) (by simp)
  intro p hp hexit
  have heq := List.mem_singleton.mp hexit
  subst p
  exact (exits_not_mem _ _ _ _).2 hp

/-- The template starts at the LU cell with the LU row of the state. -/
theorem qhead_ok (s : QState) (b : Bool) :
    (qtemplate s b).head? = some (pos (-1) 1 1, qLu s) := by
  unfold qtemplate
  rw [qgeom_qgeoOf, qidx_eq]
  rfl

/-- The template occupies the decision fork, the last cell of the source station. -/
theorem qmem_ok (s : QState) (b : Bool) :
    pos 31 1 0 ∈ (qtemplate s b).map Prod.fst := by
  rw [qtemplate_fst, qgeom_positions]
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem qcellOK_of_good {b w tail trig : Bool} {q : Position 3}
    (hg : Good b w tail trig (q 0) (q 1) (q 2)) :
    qcellOK (if trig = true then 2 else if tail = true then 1 else 0) q = true := by
  obtain ⟨hu, hd⟩ := hg
  unfold qcellOK
  apply decide_eq_true
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hu hz
    refine ⟨h1, h2, fun hx => ⟨(h3 hx).1, fun heq => ?_⟩, fun hx => ?_⟩
    · have ey : q 1 = 1 := congrFun heq 1
      have ez : q 2 = 0 := congrFun heq 2
      rcases (h3 hx).2 with h | h
      · exact h ey
      · exact h ez
    · rcases h4 hx with ⟨hy, hz0⟩ | h
      · exact Or.inl (pos_ext hx hy hz0)
      · exact Or.inr h
  · obtain ⟨h1, h2, h3⟩ := hd hz
    refine ⟨h1, fun hc => ?_, ?_⟩
    · cases trig
      · exact (h3 rfl).1
      · exact (hc rfl).elim
    · cases trig
      · cases tail
        · rcases h2 with h | h <;> exact absurd h (by decide)
        · decide
      · simp

/-- Every cell of the template satisfies the geometry of its class, by the region of each
piece of the source station. -/
theorem qcell_ok (s : QState) (b : Bool) :
    ((qtemplate s b).map Prod.fst).all (qcellOK (qcls s b)) = true := by
  rw [qtemplate_fst,
      qgeom_positions, ← Tile.Construction.Prefix.StationTemplateAgreement.sourceState_stationClass]
  unfold Tile.Construction.Prefix.Transition.stationClass
  apply List.all_eq_true.mpr
  intro q hq
  exact qcellOK_of_good (positions_good _ _ _ _ q hq)

/-- The store's last cell, shifted north, is the next read guard of the written bit. -/
theorem store_write (b w : Bool) :
    nextReadGuard w ∈ Tile.Construction.Passes.Lift.SemanticGeometry.store b w := by
  have hraw : pos 2 (Tile.Construction.Prefix.Store.sourceStoreY w) 0 ∈
      Tile.Construction.Passes.Lift.SemanticGeometry.rawStore b w := by
    unfold Tile.Construction.Passes.Lift.SemanticGeometry.rawStore
    apply List.mem_append_right
    simp
  have hne : pos 2 (Tile.Construction.Prefix.Store.sourceStoreY w) 0 ≠
      pos (-1) (Tile.Construction.Prefix.Store.sourceStoreY w) 2 := by
    intro heq
    have h : (0 : ℤ) = 2 := congrFun heq (2 : Fin 3)
    omega
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.store
  apply List.mem_flatMap.mpr
  refine ⟨pos 2 (Tile.Construction.Prefix.Store.sourceStoreY w) 0, hraw, ?_⟩
  rw [if_neg hne]
  simp only [List.mem_singleton]
  cases w <;> rfl

theorem guard_mem (b w tail trig : Bool) :
    nextReadGuard w ∈ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trig := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact store_write b w

theorem guard_not_mem (b w tail trig : Bool) :
    nextReadGuard (!w) ∉ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail
        trig := by
  intro h
  have hu := (positions_good b w tail trig _ h).1
  cases w <;> cases b <;> exact absurd ((hu (by decide)).2.2.2.2 rfl rfl) (by decide)

theorem probe_mem (b w : Bool) :
    probeStore w ∈ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w true false := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  change probeStore w ∈ Tile.Construction.Passes.Lift.SemanticGeometry.double w
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.double
  exact List.mem_map.mpr ⟨⟨13, by decide⟩, List.mem_finRange _, by cases w <;> rfl⟩

theorem probe_not_mem (b w : Bool) :
    probeStore (!w) ∉ Tile.Construction.Passes.Lift.SemanticGeometry.positions b w true false := by
  intro h
  have hd := (positions_good b w true false _ h).2
  cases w <;> exact absurd (((hd (by decide)).2.2 rfl).2 rfl rfl) (by decide)

/-- The station deposits its written bit: the store's last cell is the written bit's read guard,
and a tail station's double store holds its probe cell. -/
theorem qwrite_ok (s : QState) (b : Bool) : qwriteOK s b = true := by
  simp only [qwriteOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rw [qgeom_positions, ← Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit,
    ← Tile.Construction.Prefix.StationTemplateAgreement.sourceState_stationClass]
  unfold Tile.Construction.Prefix.Transition.stationClass
  generalize (Tile.Construction.Prefix.Transition.step (sourceState s) b).1 = w
  generalize Tile.Construction.Prefix.Transition.hasTail (sourceState s) = tail
  generalize Tile.Construction.Prefix.Transition.isTrigger (sourceState s) b = trig
  refine ⟨⟨guard_mem b w tail trig, guard_not_mem b w tail trig⟩, ?_⟩
  cases trig
  · cases tail
    · left; decide
    · right; exact ⟨probe_mem b w, probe_not_mem b w⟩
  · left; simp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.PrefixReader
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixReader

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (qrun)

/-- The station geometry facts, independent of route certificates. -/
theorem stationSides_parts_proof (s : QState) (b : Bool) :
    (qtemplate s b).head? = some (pos (-1) 1 1, qLu s) ∧
    pos 31 1 0 ∈ (qtemplate s b).map Prod.fst ∧
    ((qtemplate s b).map Prod.fst).all (qcellOK (qcls s b)) = true ∧
    ((qtemplate s b).map Prod.fst ++ [pos 31 1 1]).Nodup ∧
    (qdone (qdelta s b).2 = true →
      ((qtemplate s b).map Prod.fst ++ [pos 31 2 0]).Nodup) ∧
    (qgeom (qgeoOf s b)).length = (qidx s b).length ∧
    qwriteOK s b = true := by
  exact ⟨qhead_ok s b, qmem_ok s b, qcell_ok s b, qnodup_next s b,
    fun _ => qnodup_done s b, qlen_ok s b, qwrite_ok s b⟩

end

end Tile.Construction.Prefix.PrefixReader



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.PrefixReader in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.Q6serGen in
open Tile.Construction.Prefix.ReaderWord (qrun) in
theorem solution :
    ∀ (s : QState) (b : Bool),
    (qtemplate s b).head? = some (pos (-1) 1 1, qLu s) ∧
    pos 31 1 0 ∈ (qtemplate s b).map Prod.fst ∧
    ((qtemplate s b).map Prod.fst).all (qcellOK (qcls s b)) = true ∧
    ((qtemplate s b).map Prod.fst ++ [pos 31 1 1]).Nodup ∧
    (qdone (qdelta s b).2 = true →
      ((qtemplate s b).map Prod.fst ++ [pos 31 2 0]).Nodup) ∧
    (qgeom (qgeoOf s b)).length = (qidx s b).length ∧
    qwriteOK s b = true :=
  @Tile.Construction.Prefix.PrefixReader.stationSides_parts_proof
end
