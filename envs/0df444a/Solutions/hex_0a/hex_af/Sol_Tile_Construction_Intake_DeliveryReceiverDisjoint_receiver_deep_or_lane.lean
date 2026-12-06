-- Prove2me | solution 1 for Tile.Construction.Intake.DeliveryReceiverDisjoint.receiver_deep_or_lane
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:27:14.034011+00:00
-- url     : https://prove2.me/submissions/b2a7bd07-698c-4b42-b797-8bcdde9fd06d

import Definitions.hex_63.hex_36.Def_Tile_Construction_Intake_LaneExtra
import Definitions.hex_93.hex_56.Def_Tile_Construction_Return_TemplateTurns
import Definitions.hex_e1.hex_96.Def_Tile_Construction_Probe_RegionBounds
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Definitions.hex_bb.hex_4e.Def_Tile_Construction_Chain_RegionOwned
import Definitions.hex_bf.hex_b6.Def_Tile_Construction_Probe_TailScheduleBounds
import Definitions.hex_7d.hex_d4.Def_Tile_Construction_Probe_Instance
import Definitions.hex_44.hex_d8.Def_Tile_Construction_Probe_TailSim
import Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

/-- Every generation keeps the initial probe word's station count. -/
@[simp] theorem probeRow_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 19 + 6 * ds.length := by
  simp only [probeWord_length, rowWord_length]

end Tile.Construction.Probe.Word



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

namespace Move

@[simp] theorem toPlacement_position (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) :
    (toPlacement S move).position = move.1 := rfl

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem atE_cell (v : Cell) (e : Entry) : (atE v e).cell = addCell v e.cell := (rfl)

theorem atL_cells (v : Cell) (L : List Entry) :
    (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
  simp [atL, List.map_map, Function.comp_def, atE_cell]

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

open Tile.Geometry.Segments (polyline)

theorem mem_famA (m : ℕ) (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famA m T k ↔ ∃ i : ℕ, i < k ∧ ∃ t ∈ T, c = addCell (aAnchor m i) t
  | 0 => by simp [famA]
  | k + 1 => by
      rw [famA, List.mem_append, mem_famA m T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem mem_famB (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famB T k ↔ ∃ g : ℕ, g < k ∧ ∃ t ∈ T, c = addCell (bAnchor g) t
  | 0 => by simp [famB]
  | k + 1 => by
      rw [famB, List.mem_append, mem_famB T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem aTail_cells (m : ℕ) :
    ∀ k, (aTail m k).map Entry.cell = famA m (aPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [aTail, List.map_append, atL_cells, aTail_cells m k]; rfl

theorem bTail_cells : ∀ k, (bTail k).map Entry.cell = famB (bPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [bTail, List.map_append, atL_cells, bTail_cells k]; rfl

theorem inA_single {m : ℕ} {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (aAnchor m a))) : InA m T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inB_single {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (bAnchor a))) : InB T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inA_fam {m : ℕ} {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famA m T k) :
    InA m T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem inB_fam {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famB T k) :
    InB T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famB T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem walk_cells (n m : ℕ) :
    (walk n m ++ [cprimeIn]).map Entry.cell = cellsWA n m ++ cellsWB m := by
  have hb : addCell (bAnchor (m : ℤ)) = addCell (aAnchor m 0) := by rw [bAnchor_eq_aAnchor]
  simp only [walk, cellsWA, cellsWB, List.map_append, atL_cells, aTail_cells, bTail_cells,
    List.map_cons, List.map_nil, hCells, aPCells, astopCells, binCells,
    bPCells, bstopCells, List.append_assoc]
  rw [hb]

theorem mem_cellsWA {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m) :
    InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m astopCells (· = 0) c := by
  simp only [cellsWA, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (inA_single h)
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr (inA_single h))

theorem inB_zero {T : List Cell} {c : Cell} (h : c ∈ T) : InB T (· = 0) c :=
  ⟨0, rfl, c, h, by simp [addCell, bAnchor]⟩

theorem mem_cellsWB {m : ℕ} {c : Cell} (h : c ∈ cellsWB m) :
    InB binCells (· = m) c ∨ InB bPCells (fun a => 0 ≤ a ∧ a < m) c ∨
      InB bstopCells (· = 0) c ∨ InB [cprimeIn.cell] (· = 0) c := by
  simp only [cellsWB, List.mem_append, List.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (inB_single h)
  · exact Or.inr (Or.inl (inB_fam h))
  · exact Or.inr (Or.inr (Or.inl (inB_zero h)))
  · exact Or.inr (Or.inr (Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))))

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Prefix.ProbeTailCellSim
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailCellSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

variable {d : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]

namespace DriverCellSim

variable {N : Driver d A} {S : Driver d B} (C : DriverCellSim N S)

include C

/-- Station origins agree (equal pitch). -/
theorem origin_eq (k : ℕ) : S.origin k = N.origin k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Driver.origin_succ, Driver.origin_succ, ih, C.shift]

/-- The cells of a placed station agree. -/
theorem placed_pos (q : N.State) (b : Bool) (k : ℕ) :
    (S.placed (C.state q) b k).map Prod.fst = (N.placed q b k).map Prod.fst := by
  have h := C.template_pos q b
  simp only [Driver.placed, List.map_map, Function.comp_def, translateMove] at h ⊢
  rw [C.origin_eq k]
  have h' := congrArg (List.map (Position.translate (N.origin k))) h
  simpa only [List.map_map, Function.comp_def] using h'

/-- **The pass schedules have the same positions**, station by station. -/
theorem passSchedule_positions (SS : System d B) (SN : System d A) (q : N.State)
    (w : List Bool) :
    (S.passSchedule SS (C.state q) w).map (·.position) =
      (N.passSchedule SN q w).map (·.position) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
      rw [Driver.passSchedule_cons, Driver.passSchedule_cons, List.map_append,
        List.map_append, ← C.step q b, ih (N.step q b)]
      congr 1
      have h := C.placed_pos q b w.length
      simpa only [Driver.stationSchedule, List.map_map, Function.comp_def,
        Move.toPlacement_position] using h

end DriverCellSim

end Tile.Construction.Prefix.ProbeTailCellSim



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Source interpolation stays in the endpoint box. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q :=
  Tile.Geometry.Segments.axisSegment_inBox a b q hq

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Probe.ScheduleIdxKeys
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.Geometry Tile.Construction.Prefix.Q6serGen

theorem pgeom_key (g : Nat) : (pgeom g).map keyPos = pgeomK g := rfl

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Prefix.GeometrySegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

/-- The source waypoints lie in the slab: at most 31 waypoints per flag triple. -/
theorem probeCorners_slab (p b w : Bool) :
    ∀ q ∈ probeCorners p b w, InProbeSlab q := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- The slab is a box, so it contains every source segment between two of its
points. -/
theorem InProbeSlab.of_axisSegment {a b q : ProbePoint}
    (ha : InProbeSlab a) (hb : InProbeSlab b) (hq : q ∈ axisSegment a b) :
    InProbeSlab q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

/-- Every geometry index other than the eight station shapes is empty. -/
theorem pgeom_mem_shape {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    ∃ p b w, q ∈ pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) := by
  match g, hq with
  | 0, hq => exact ⟨false, false, false, hq⟩
  | 1, hq => exact ⟨false, true, true, hq⟩
  | 2, hq => exact ⟨false, false, true, hq⟩
  | 3, hq => exact ⟨false, true, false, hq⟩
  | 4, hq => exact ⟨true, false, false, hq⟩
  | 5, hq => exact ⟨true, true, true, hq⟩
  | 6, hq => exact ⟨true, false, true, hq⟩
  | 7, hq => exact ⟨true, true, false, hq⟩
  | _ + 8, hq => simp [pgeom] at hq

/-- Every cell of every station geometry lies in the slab. -/
theorem pgeom_slab {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 20 ∧ 0 ≤ q 2 ∧ q 2 ≤ 7 := by
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  rw [pgeom_shape_segments] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨a, c⟩, hac, hr⟩ := List.mem_flatMap.mp hr
  have hpair := List.of_mem_zip hac
  have hslab : InProbeSlab r :=
    InProbeSlab.of_axisSegment (probeCorners_slab p b w a hpair.1)
      (probeCorners_slab p b w c (List.mem_of_mem_tail hpair.2)) hr
  exact hslab

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

theorem ResetBox.of_axisSegment {x0 x1 y0 y1 z0 z1 : Int} {a b q : Pt}
    (ha : ResetBox x0 x1 y0 y1 z0 z1 a) (hb : ResetBox x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : ResetBox x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

theorem polyline_take_one (ps : List Pt) : (polyline ps).take 1 = ps.take 1 := by
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

/-- A polyline stays in any box holding its waypoints. -/
theorem resetPolyline_box {x0 x1 y0 y1 z0 z1 : Int} {ps : List Pt}
    (h : ∀ c ∈ ps, ResetBox x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline ps, ResetBox x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  have hq' : q ∈ (polyline ps).take 1 ++ (polyline ps).drop 1 := by
    rw [List.take_append_drop]; exact hq
  rw [polyline_take_one, polyline_drop_one_eq_pairSegments] at hq'
  rcases List.mem_append.mp hq' with hq | hq
  · exact h q (List.mem_of_mem_take hq)
  · obtain ⟨⟨a, b⟩, hab, hq⟩ := List.mem_flatMap.mp hq
    have hp := List.of_mem_zip hab
    exact ResetBox.of_axisSegment (h a hp.1) (h b (List.mem_of_mem_tail hp.2)) hq

/-- A translated box. -/
theorem ResetBox.resetShift {x0 x1 y0 y1 z0 z1 : Int} {q : Pt} (d : Int)
    (h : ResetBox x0 x1 y0 y1 z0 z1 q) : ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1
        (resetShift d q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, h3, h4, h5, h6⟩
  · show x0 + d ≤ q.1 + d
    omega
  · show q.1 + d ≤ x1 + d
    omega

/-- Entries whose coordinates are a translated source path lie in the translated box. -/
theorem entry_box_of_points {L : List (Int × Int × Int × Nat)} {P : List Pt}
    {d x0 x1 y0 y1 z0 z1 : Int} (hL : L.map resetEntryPt = P.map (resetShift d))
    (hP : ∀ q ∈ P, ResetBox x0 x1 y0 y1 z0 z1 q) {e : Int × Int × Int × Nat} (he : e ∈ L) :
    ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1 (resetEntryPt e) := by
  have hk : resetEntryPt e ∈ L.map resetEntryPt := List.mem_map_of_mem he
  rw [hL] at hk
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
  rw [← hqe]
  exact (hP q hq).resetShift d

theorem resetTail_points (p : Parity) :
    (resetTail p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .tail).map (resetShift 31) ++ [(31, 8, 5)] := by
  cases p <;> rfl

theorem resetLowerFirst_points (p : Parity) :
    (resetLowerFirst p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) := by
  cases p <;> rfl

theorem resetLowerMid_points (p : Parity) :
    (resetLowerMid p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) := by
  cases p <;> rfl

theorem resetWest_points (p : Parity) :
    (resetWest p).map resetEntryPt = (Tile.Construction.Prefix.Stitch.points .west).map
        (resetShift 31) := by
  cases p <;> rfl

theorem resetMfork_points (p : Parity) : (resetMfork p).map resetEntryPt = [(-1, 8, 5)] := by
  cases p <;> rfl

theorem resetHead_points (p : Parity) :
    (resetHead p).map resetEntryPt =
      (Tile.Construction.Prefix.ProbeResetLN.points .head).map (resetShift (-1)) := by
  cases p <;> rfl

theorem tail_points_box : ∀ q ∈ Tile.Construction.Prefix.Stitch.points .tail,
    ResetBox 0 1 2 8 0 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points, Tile.Construction.Prefix.Stitch.tailCorners]
      at hq
  exact resetPolyline_box (by decide) q (List.mem_of_mem_dropLast hq)

theorem lowerFirst_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerFirst, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem lowerMiddle_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerMiddle, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerMiddleCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem west_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .west, ResetBox (-31) (-2) 8 8 5 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points] at hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem head_points_box :
    ∀ q ∈ Tile.Construction.Prefix.ProbeResetLN.points .head, ResetBox (-2) 2 8 25 (-1) 11 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.ProbeResetLN.points,
      Tile.Construction.Prefix.Stitch.headCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem resetTail_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetTail p) :
    31 ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 0 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  have hk : resetEntryPt e ∈ (resetTail p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetTail_points, List.mem_append] at hk
  rcases hk with hk | hk
  · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
    have hb := (tail_points_box q hq).resetShift 31
    rw [hqe] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · have hfork : resetEntryPt e = (31, 8, 5) := List.mem_singleton.mp hk
    have h1 : e.1 = 31 := congrArg Prod.fst hfork
    have h2 : e.2.1 = 8 := congrArg (fun r : Pt => r.2.1) hfork
    have h3 : e.2.2.1 = 5 := congrArg (fun r : Pt => r.2.2) hfork
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem resetLower_cells {p : Parity} {s : Bool} {e : Int × Int × Int × Nat}
    (he : e ∈ (if s then resetLowerFirst p else resetLowerMid p)) :
    30 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  cases s
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerMid_points p) lowerMiddle_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerFirst_points p) lowerFirst_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩

theorem resetWest_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetWest p) :
    0 ≤ e.1 ∧ e.1 ≤ 29 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 5 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetWest_points p) west_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

theorem resetMfork_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetMfork p) :
    e.1 = -1 ∧ e.2.1 = 8 ∧ e.2.2.1 = 5 := by
  have hk : resetEntryPt e ∈ (resetMfork p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetMfork_points] at hk
  have hfork : resetEntryPt e = (-1, 8, 5) := List.mem_singleton.mp hk
  exact ⟨congrArg Prod.fst hfork, congrArg (fun r : Pt => r.2.1) hfork,
    congrArg (fun r : Pt => r.2.2) hfork⟩

theorem resetHead_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetHead p) :
    -3 ≤ e.1 ∧ e.1 ≤ 1 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetHead_points p) head_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline InReg region_of_covers ClipApart)

/-- **The cells of every template are the polyline through its turning points.** -/
theorem cellsK_poly (k : CKind) : cellsK k = polyline (chainTurns k) := by
  cases k <;> decide +kernel

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem dec_atE (v : Cell) (e : Entry) :
    dec (atE v e) = translateMove (cellPos v) (dec e) := by
  show (cellPos (addCell v e.cell), _) = (Position.translate (cellPos v) (cellPos e.cell), _)
  rw [cellPos_addCell]
  rfl

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.TemplateBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry Entry.cell cellsK cellsK_poly chainTurns)

open Tile.Geometry.Segments (Pt InBox InReg axisSegment axisSegment_inBox polyFrom polyline)

/-- A property closed under betweenness holds on every cell after the first corner. -/
theorem polyFrom_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ (a : Pt) (cs : List Pt), P a → (∀ c ∈ cs, P c) → ∀ q ∈ polyFrom a cs, P q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc : P c := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hP a c q ha hc (axisSegment_inBox a c q hq)
    · exact polyFrom_closed P hP c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A property closed under betweenness holds on a polyline once it holds on its corners.** -/
theorem polyline_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ xs : List Pt, (∀ c ∈ xs, P c) → ∀ q ∈ polyline xs, P q
  | [], _, q, hq => by simp [polyline] at hq
  | a :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with hq | hq
    · rw [hq]
      exact h a List.mem_cons_self
    · exact polyFrom_closed P hP a rest (h a List.mem_cons_self)
        (fun c hc => h c (List.mem_cons_of_mem _ hc)) q hq

/-- **A polyline lies in every region that contains its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) : ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q :=
  polyline_closed _ (fun a b q ha hb hq => by
    unfold InReg at ha hb ⊢
    unfold InBox at hq
    omega) xs h

theorem inChainBox_between (k : CKind) (a b q : Pt) (ha : InChainBox k a)
    (hb : InChainBox k b) (hq : InBox a b q) : InChainBox k q := by
  unfold InChainBox at ha hb ⊢
  unfold InBox at hq
  omega

/-- Every turning point of a chain template lies in its box. -/
theorem chainTurns_box (k : CKind) : ∀ c ∈ chainTurns k, InChainBox k c := by
  cases k <;> simp [chainTurns, InChainBox, chainLo, chainHi]

/-- **Every cell of a chain template lies in its box.** -/
theorem chainTmpl_box (k : CKind) : ∀ e ∈ chainTmpl k, InChainBox k (Entry.cell e) := by
  intro e he
  have hc : Entry.cell e ∈ polyline (chainTurns k) := by
    rw [← cellsK_poly]
    exact List.mem_map_of_mem he
  exact polyline_closed (InChainBox k) (inChainBox_between k) _ (chainTurns_box k) _ hc

end Tile.Construction.Chain.TemplateBoxes



end

-- source: Tile.Construction.Return.TemplateTurns
section

set_option autoImplicit false

namespace Tile.Construction.Return.TemplateTurns

open Tile.Construction.Return.Generated (Entry Entry.cell startT ainFork acontT astopT binFork bcontT bstopT)

open Tile.Geometry.Segments (Pt polyline)

/-- **The seven winner-return pieces are the polylines through their turning points.** -/
theorem pieces_poly :
    startT.map Entry.cell = polyline startTurns ∧
    ainFork.map Entry.cell = polyline ainForkTurns ∧
    acontT.map Entry.cell = polyline acontTurns ∧
    astopT.map Entry.cell = polyline astopTurns ∧
    binFork.map Entry.cell = polyline binForkTurns ∧
    bcontT.map Entry.cell = polyline bcontTurns ∧
    bstopT.map Entry.cell = polyline bstopTurns := by
  decide +kernel

theorem startT_poly : startT.map Entry.cell = polyline startTurns := pieces_poly.1

theorem ainFork_poly : ainFork.map Entry.cell = polyline ainForkTurns := pieces_poly.2.1

theorem acontT_poly : acontT.map Entry.cell = polyline acontTurns := pieces_poly.2.2.1

theorem astopT_poly : astopT.map Entry.cell = polyline astopTurns := pieces_poly.2.2.2.1

theorem binFork_poly : binFork.map Entry.cell = polyline binForkTurns := pieces_poly.2.2.2.2.1

theorem bcontT_poly : bcontT.map Entry.cell = polyline bcontTurns := pieces_poly.2.2.2.2.2.1

theorem bstopT_poly : bstopT.map Entry.cell = polyline bstopTurns := pieces_poly.2.2.2.2.2.2

end Tile.Construction.Return.TemplateTurns



end

-- source: Tile.Construction.Probe.Reset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The parity changes exactly once between adjacent generations. -/
@[simp] theorem rowParity_succ (k : ℕ) : rowParity (k + 1) = (rowParity k).flip := rfl

/-- Each value digit occupies six stations in the encoded probe word. -/
theorem bitSymbols_length (ds : List Bool) :
    (ds.flatMap Tile.Construction.Prefix.ReaderWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Tile.Construction.Prefix.ReaderWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Tile.Construction.Prefix.ReaderWord.sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

/-- All generations contain the same number of probe stations. -/
theorem probeWord_row_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 6 * ds.length + 19 := by
  rw [probeWord_eq_cons_tail, List.length_cons, probeTail_length]

/-- The machine's initial word/chain coupling propagates to every generation
because decrement preserves the number of value digits. -/
theorem row_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeWord (rowWord ds k)).length = m + 2 := by
  rw [probeWord_row_length] at hlen ⊢
  exact hlen

/-- Under the machine coupling, the tail has exactly `m + 1` stations. -/
theorem tail_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeTail ds k).length = m + 1 := by
  have h := row_length_of_coupling m ds hlen k
  rw [probeWord_eq_cons_tail, List.length_cons] at h
  omega

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Probe.ScheduleIdx
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.RowLedger (resetScheduleAt)

theorem placementKey_of_move (S : System 3 Label) (m : PhysicalMove 3 Label) :
    placementKey S (Move.toPlacement S m) = moveKey m := rfl

theorem keyPos_cellPos (u : Key) : keyPos (cellPos u) = u := by
  rcases u with ⟨x, y, z⟩
  rfl

theorem keyPos_translate (v p : Position 3) :
    keyPos (Position.translate v p) = addKey (keyPos v) (keyPos p) := by
  rfl

theorem decode_entry (e : Entry) : moveKey (dec e) = decodeIdx (entryIdx e) := by
  simp [moveKey, dec, Tile.Checker.TreeStock.Stock.decode, ent, entryIdx, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf, keyPos_cellPos]

theorem entryList_bridge (es : List Entry) :
    (mv es).map moveKey = (es.map entryIdx).map decodeIdx := by
  simp [mv, List.map_map, decode_entry]

theorem stockList_bridge (es : List (Position 3 × ℕ)) :
    (es.map (stock.decode (N := labelCount))).map moveKey =
      (es.map (fun e => (keyPos e.1, e.2))).map decodeIdx := by
  simp [List.map_map, moveKey, Tile.Checker.TreeStock.Stock.decode, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf]

theorem zip_key (xs : List (Position 3)) (ys : List ℕ) :
    (xs.zip ys).map (fun e => (keyPos e.1, e.2)) =
      (xs.map keyPos).zip ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [ih]

theorem probeTemplate_bridge (p : Parity) (s : PState) (b : Bool) :
    ((probeDriver p).template s b).map moveKey =
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)).map decodeIdx := by
  rw [show (probeDriver p).template s b =
      (ptemplate p s b).map (stock.decode (N := labelCount)) from rfl]
  rw [stockList_bridge]
  simp only [ptemplate, zip_key, pgeom_key]

theorem rowOffsetKey_eq (C M : ℕ) (ds : List Bool) (k : ℕ) :
    keyPos (rowOffset C M ds k) = rowOffsetKey C M ds k := by
  rfl

/-- Coordinate translation commutes with decoding an index-level list. -/
theorem translated_moves (v : Position 3) (es : List (PhysicalMove 3 Label))
    (is : List IdxEntry)
    (h : es.map moveKey = is.map decodeIdx) :
    (es.map (translateMove v)).map moveKey =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  simp only [List.map_map]
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, moveKey, shiftEntries, decodeIdx,
    translateMove, keyPos_translate] using h'

theorem offsetTemplate_bridge (D : Tile.Construction.Passes.Driver.Driver 3 Label)
    (v : Position 3) (template : D.State → Bool → List IdxEntry)
    (h : ∀ s b, (D.template s b).map moveKey = (template s b).map decodeIdx)
    (s : D.State) (b : Bool) :
    ((D.offset v).template s b).map moveKey =
      (shiftEntries (keyPos v) (template s b)).map decodeIdx := by
  change ((D.template s b).map (translateMove v)).map moveKey = _
  exact translated_moves v (D.template s b) (template s b) (h s b)

/-- Generic station and whole-word bridge for any raw-index template. -/
theorem passKeys_bridge (S : System 3 Label) (D : Tile.Construction.Passes.Driver.Driver 3 Label)
    (step : D.State → Bool → D.State)
    (template : D.State → Bool → List IdxEntry) (origin : ℕ → Key)
    (hstep : ∀ s b, D.step s b = step s b)
    (htemplate : ∀ s b, (D.template s b).map moveKey =
      (template s b).map decodeIdx)
    (horigin : ∀ k, keyPos (D.origin k) = origin k)
    (s : D.State) (word : List Bool) :
    (D.passSchedule S s word).map (placementKey S) =
      (passKeys step template origin s word).map decodeIdx := by
  have station (s : D.State) (b : Bool) (k : ℕ) :
      (D.stationSchedule S s b k).map (placementKey S) =
        (shiftEntries (origin k) (template s b)).map decodeIdx := by
    simpa only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
        Tile.Construction.Passes.Driver.Driver.placed,
      List.map_map, Function.comp_def, placementKey_of_move, horigin k] using
      (translated_moves (D.origin k) (D.template s b) (template s b)
        (htemplate s b))
  induction word generalizing s with
  | nil => rfl
  | cons b rest ih =>
      simp only [Tile.Construction.Passes.Driver.Driver.passSchedule_cons, passKeys,
          List.map_append]
      rw [station s b rest.length, hstep s b, ih (step s b)]

theorem probePass_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) (word : List Bool) :
    ((rowDriver C M ds k).passSchedule S pInitial word).map (placementKey S) =
      (probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial word).map decodeIdx := by
  let p := rowParity k
  let v := rowOffset C M ds k
  change (((probeDriver p).offset v).passSchedule S pInitial word).map
      (placementKey S) = _
  apply passKeys_bridge S ((probeDriver p).offset v)
    (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries (rowOffsetKey C M ds k)
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0))
  · intro s b
    rfl
  · intro s b
    simpa only [← rowOffsetKey_eq C M ds k] using
      (offsetTemplate_bridge (probeDriver p) v
        (fun s b => (pgeomK (pgeoOf p s b)).zip (pidx p s b))
        (probeTemplate_bridge p) s b)
  · intro j
    rw [Tile.Construction.Passes.Driver.Driver.offset_origin]
    simp [keyPos, Tile.Construction.Passes.Driver.Driver.origin_apply, probeDriver, pos]
    ring

theorem resetColumns_bridge (S : System 3 Label) (p : Parity) (n : ℕ)
    (word : List Bool) :
    ((resetDriver p n).passSchedule S true word).map (placementKey S) =
      (resetColumnsIdx p n true word).map decodeIdx := by
  apply passKeys_bridge S (resetDriver p n)
    (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
    (fun j => col j)
  · intro s b
    rfl
  · intro s b
    change (((returnDriver p).offset (cellPos (col (-(n : ℤ))))).template s b).map
      moveKey = _
    simpa only [keyPos_cellPos] using
      (offsetTemplate_bridge (returnDriver p) (cellPos (col (-(n : ℤ))))
        (fun s _ => (colT p s).map entryIdx)
        (by intro t bit; change (mv (colT p t)).map moveKey = _;
            exact entryList_bridge (colT p t)) s b)
  · intro j
    rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin]
    exact keyPos_cellPos (col j)

theorem reset_bridge (S : System 3 Label) (p : Parity) (n : ℕ) :
    (resetSchedule S p n).map (placementKey S) =
      (resetIdx p n).map decodeIdx := by
  have htail : ((tailMoves p).map (Move.toPlacement S)).map (placementKey S) =
      ((resetTail p).map entryIdx).map decodeIdx := by
    simpa only [tailMoves, List.map_map, Function.comp_def,
      placementKey_of_move] using entryList_bridge (resetTail p)
  have hhead : ((headMoves p n).map (Move.toPlacement S)).map (placementKey S) =
      (shiftEntries (col (-(n : ℤ))) ((resetHead p).map entryIdx)).map decodeIdx := by
    have h := entryList_bridge (atL (col (-(n : ℤ))) (resetHead p))
    simpa only [headMoves, List.map_map, Function.comp_def,
      placementKey_of_move, atL, entryIdx, atE, Entry.cell,
      shiftEntries, addKey] using h
  simp only [resetSchedule, resetIdx, List.map_append]
  rw [htail, resetColumns_bridge S p n (resetWord n), hhead]
  rfl

theorem chainPiece_bridge (part : CKind × ℤ) :
    (pm part).map moveKey = (chainPieceIdx part).map decodeIdx := by
  rw [show pm part = mv (atL (col part.2) (chainTmpl part.1)) from rfl]
  rw [entryList_bridge]
  simp [chainPieceIdx, atL, entryIdx, atE, Entry.cell,
    addKey, List.map_map]

theorem chainRoute_bridge (parts : List (CKind × ℤ)) :
    (route parts).map moveKey = (chainRouteIdx parts).map decodeIdx := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
      simp only [route, chainRouteIdx, List.map_append]
      rw [chainPiece_bridge, ih]

theorem chain_bridge (S : System 3 Label) (C M : ℕ) :
    ((walkMoves C M).map (Move.toPlacement S)).map (placementKey S) =
      (chainIdx C M).map decodeIdx := by
  change ((route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
    (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Move.toPlacement S)).map
    (placementKey S) = _
  simpa only [List.map_map, Function.comp_def, placementKey_of_move, chainIdx] using
    chainRoute_bridge ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))

theorem translated_placements (S : System 3 Label) (v : Position 3)
    (es : List S.Placement) (is : List IdxEntry)
    (h : es.map (placementKey S) = is.map decodeIdx) :
    (es.map fun pl => (⟨Position.translate v pl.position, pl.tile⟩ : S.Placement)).map
      (placementKey S) =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, placementKey, shiftEntries, decodeIdx,
    keyPos_translate] using h'

theorem resetAt_bridge (S : System 3 Label) (v : Position 3)
    (p : Parity) (n : ℕ) :
    (resetScheduleAt S v p n).map (placementKey S) =
      (shiftEntries (keyPos v) (resetIdx p n)).map decodeIdx := by
  exact translated_placements S v (resetSchedule S p n) (resetIdx p n)
    (reset_bridge S p n)

theorem round_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (roundSchedule S C M ds k).map (placementKey S) =
      (roundIdx C M ds k).map decodeIdx := by
  simp only [roundSchedule, roundIdx, List.map_append]
  rw [probePass_bridge S C M ds k]
  rw [resetAt_bridge S (rowOffset C M ds k) (rowParity k) (probeTail ds k).length]
  rw [rowOffsetKey_eq C M ds k]

theorem entrySchedule_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (entrySchedule S C M ds k).map (placementKey S) =
      (entryScheduleIdx C M ds k).map decodeIdx := by
  induction k with
  | zero => exact chain_bridge S C M
  | succ k ih =>
      simp only [entrySchedule, entryScheduleIdx, List.map_append]
      rw [ih, round_bridge S C M ds k]

/-- The index schedule decodes to precisely the original canonical placement
sequence for every parameter tuple and every system over the pinned labels. -/
theorem completeSchedule_eq_idx (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    (completeSchedule S C M ds).map
        (fun pl => (keyPos pl.position, pl.tile)) =
      (completeScheduleIdx C M ds).map
        (fun e => (e.1, Tile.Construction.Prefix.PrefixReader.tileOf e.2)) := by
  change (completeSchedule S C M ds).map (placementKey S) =
    (completeScheduleIdx C M ds).map decodeIdx
  simp only [completeSchedule, completeScheduleIdx, List.map_append]
  rw [entrySchedule_bridge S C M ds (val ds),
    probePass_bridge S C M ds (val ds)]

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Probe.TailScheduleBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

/-- The first component of a zipped pair comes from the first list. -/
theorem fst_mem_zip {α β : Type*} : ∀ (xs : List α) (ys : List β) (t : α × β),
    t ∈ xs.zip ys → t.1 ∈ xs
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, t, h => by
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (fst_mem_zip xs ys t h)

/-- `chainRouteIdx` distributes over list append: it is a `flatMap`. -/
theorem chainRouteIdx_append : ∀ (L1 L2 : List (CKind × ℤ)),
    chainRouteIdx (L1 ++ L2) = chainRouteIdx L1 ++ chainRouteIdx L2
  | [], L2 => by simp [chainRouteIdx]
  | part :: L1, L2 => by
      simp only [List.cons_append, chainRouteIdx, chainRouteIdx_append L1 L2,
        List.append_assoc]

/-- Every entry of a `passKeys` schedule comes from some station index `j`
below the word length and some (unspecified) automaton state and bit, via
the station's own template, shifted by `origin j`. The automaton state and
bit are existentially discharged because every bound used below holds
uniformly over the whole state/bit family. -/
theorem mem_passKeys {State : Type} (step : State → Bool → State)
    (template : State → Bool → List IdxEntry) (origin : ℕ → Key) :
    ∀ (s : State) (word : List Bool) (e : IdxEntry),
      e ∈ passKeys step template origin s word →
      ∃ j, j < word.length ∧ ∃ s' b, ∃ t ∈ template s' b, e = (addKey (origin j) t.1, t.2)
  | _, [], _, h => by simp [passKeys] at h
  | s, b :: rest, e, h => by
      simp only [passKeys, List.mem_append] at h
      rcases h with h | h
      · simp only [shiftEntries, List.mem_map] at h
        obtain ⟨t, ht, rfl⟩ := h
        exact ⟨rest.length, by simp only [List.length_cons]; omega, s, b, t, ht, rfl⟩
      · obtain ⟨j, hj, s', b', t, ht, he⟩ := mem_passKeys step template origin (step s b) rest e h
        exact ⟨j, by simp only [List.length_cons]; omega, s', b', t, ht, he⟩

theorem chainTmplP_bound :
    (chainTmpl .P).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 0 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .P e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplF_bound :
    (chainTmpl .F).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .F e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplM_bound :
    (chainTmpl .M).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .M e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplHE_bound :
    (chainTmpl .HE).all (fun e => decide ((-35:ℤ) ≤ e.1 ∧ e.1 ≤ 0 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .HE e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplQ_bound :
    (chainTmpl .Q).all (fun e => decide ((-32:ℤ) ≤ e.1 ∧ e.1 ≤ 0 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .Q e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplTC_bound :
    (chainTmpl .TC).all (fun e => decide ((-2:ℤ) ≤ e.1 ∧ e.1 ≤ 33 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .TC e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplW_bound :
    (chainTmpl .W).all (fun e => decide ((-2:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .W e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplHS_bound :
    (chainTmpl .HS).all (fun e => decide ((-3:ℤ) ≤ e.1 ∧ e.1 ≤ -1 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .HS e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem resetTail_bound (p : Parity) :
    (resetTail p).all (fun e => decide ((31:ℤ) ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, h3, -, -, -⟩ := resetTail_cells he
    exact decide_eq_true ⟨h1, h2, by omega⟩

/-- The column piece (lower path, west chain, middle fork) lies in the box of its source
paths (`Tile.Construction.Prefix.ResetSegments`). -/
theorem colT_cells {p : Parity} {s : Bool} {e : Entry} (he : e ∈ colT p s) :
    -1 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  simp only [colT, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetLower_cells he
    exact ⟨by omega, h2, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetWest_cells he
    exact ⟨by omega, by omega, h3, by omega, by omega, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := resetMfork_cells he
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem colT_bound (p : Parity) (s : Bool) :
    (colT p s).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, h3, -, -, -⟩ := colT_cells he
    exact decide_eq_true ⟨h1, h2, by omega⟩

theorem resetHead_bound (p : Parity) :
    (resetHead p).all (fun e => decide ((-3:ℤ) ≤ e.1 ∧ e.1 ≤ 1 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, h3, -, -, -⟩ := resetHead_cells he
    exact decide_eq_true ⟨h1, h2, by omega⟩

/-- Every probe-station key lies in the station slab of its source waypoints
(`Q6serGen.pgeom_slab`): local `x ∈ [-1, 31]`, `y ∈ [-1, 20]`, `z ∈ [0, 7]`. -/
theorem pgeomK_slab {g : Nat} {e} (he : e ∈ pgeomK g) :
    -1 ≤ e.1 ∧ e.1 ≤ 31 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 20 ∧ 0 ≤ e.2.2 ∧ e.2.2 ≤ 7 := by
  unfold pgeomK at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact Tile.Construction.Prefix.Q6serGen.pgeom_slab hq

/-- Every probe-station geometry has local `x ∈ [-1, 31]` and local `z ≤ 7`. -/
theorem pgeomK_bound (g : Nat) :
    (pgeomK g).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ e.2.2 ≤ 7)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, -, -, -, h6⟩ := pgeomK_slab he
    exact decide_eq_true ⟨h1, h2, h6⟩

/-- The reset-pieces tail `mtail C` (columns `C .. 0` of `.M`, plus `.HE`
fixed at column `1`) has local `y ≥ 2` and absolute `x ∈ [-3, 32*C+32]`.
The lower end `-3` (attained at `.HE`, column `1`, regardless of `C`) is
the correction to the plan's claimed schedule lower bound. -/
theorem mtail_bound : ∀ (C : ℕ) (e : IdxEntry), e ∈ chainRouteIdx (mtail C) →
    2 ≤ e.1.2.1 ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * (C:ℤ) + 32
  | 0, e, he => by
      simp only [mtail, chainRouteIdx, chainPieceIdx, List.append_nil, List.mem_append,
        List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have hb := List.all_eq_true.mp chainTmplM_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        omega
      · have hb := List.all_eq_true.mp chainTmplHE_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        omega
  | i + 1, e, he => by
      simp only [mtail, chainRouteIdx, chainPieceIdx, List.mem_append, List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | he
      · have hb := List.all_eq_true.mp chainTmplM_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · obtain ⟨hy, hxlo, hxhi⟩ := mtail_bound i e he
        push_cast at hxhi ⊢
        exact ⟨hy, hxlo, by omega⟩

/-- The Q6RET periods `qtail c0 K` (`.Q` at columns `c0 .. c0+K`, `.TC` at
`c0+K-1`) have local `y ≥ 2` and absolute `x ∈ [32*c0-34, 32*(c0+K)+1]`. -/
theorem qtail_bound : ∀ (K : ℕ) (c0 : ℤ) (e : IdxEntry), e ∈ chainRouteIdx (qtail c0 K) →
    2 ≤ e.1.2.1 ∧ 32 * c0 - 34 ≤ e.1.1 ∧ e.1.1 ≤ 32 * (c0 + K) + 1
  | 0, c0, e, he => by
      simp only [qtail, chainRouteIdx, chainPieceIdx, List.append_nil, List.mem_append,
        List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have hb := List.all_eq_true.mp chainTmplQ_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · have hb := List.all_eq_true.mp chainTmplTC_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
  | K + 1, c0, e, he => by
      simp only [qtail, chainRouteIdx, chainPieceIdx, List.mem_append, List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | he
      · have hb := List.all_eq_true.mp chainTmplQ_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · obtain ⟨hy, hxlo, hxhi⟩ := qtail_bound K (c0 + 1) e he
        push_cast at hxlo hxhi ⊢
        exact ⟨hy, by omega, by omega⟩

/-- The Q6SEAL periods `wtail c0 K` (`.W` at columns `c0 .. c0-K`, `.HS` at
`c0-K`) have local `y ≥ 2` and absolute `x ∈ [32*(c0-K)-3, 32*c0+31]`. -/
theorem wtail_bound : ∀ (K : ℕ) (c0 : ℤ) (e : IdxEntry), e ∈ chainRouteIdx (wtail c0 K) →
    2 ≤ e.1.2.1 ∧ 32 * (c0 - K) - 3 ≤ e.1.1 ∧ e.1.1 ≤ 32 * c0 + 31
  | 0, c0, e, he => by
      simp only [wtail, chainRouteIdx, chainPieceIdx, List.append_nil, List.mem_append,
        List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have hb := List.all_eq_true.mp chainTmplW_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · have hb := List.all_eq_true.mp chainTmplHS_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
  | K + 1, c0, e, he => by
      simp only [wtail, chainRouteIdx, chainPieceIdx, List.mem_append, List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | he
      · have hb := List.all_eq_true.mp chainTmplW_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · obtain ⟨hy, hxlo, hxhi⟩ := wtail_bound K (c0 - 1) e he
        push_cast at hxlo hxhi ⊢
        exact ⟨hy, by omega, by omega⟩

/-- **The whole Q6SER/Q6RET/Q6SEAL chain's bounding box**, for every `C`,
`M` with `M ≤ C`: `y ≥ 2` and `x ∈ [-3, 32*(C+2)+1]`. This is the base case
(`entryScheduleIdx C M ds 0`) of the schedule induction, and independent of
`ds`/`hlen`. -/
theorem chainIdx_bound (C M : ℕ) (hCM : M ≤ C) (e : IdxEntry) (he : e ∈ chainIdx C M) :
    (2 ≤ e.1.2.1 ∨ e.1.2.2 ≤ -7) ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 2) + 1 := by
  simp only [chainIdx, chainRouteIdx, chainPieceIdx, chainRouteIdx_append, List.mem_append,
    List.mem_map] at he
  rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hM | hQ | hW
  · have hb := List.all_eq_true.mp chainTmplP_bound t ht
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [addKey, Entry.cell, col]
    exact ⟨Or.inl (by omega), by omega, by omega⟩
  · have hb := List.all_eq_true.mp chainTmplF_bound t ht
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [addKey, Entry.cell, col]
    exact ⟨Or.inl (by omega), by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := mtail_bound C e hM
    exact ⟨Or.inl hy, by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := qtail_bound C 2 e hQ
    exact ⟨Or.inl hy, by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := wtail_bound M C e hW
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    exact ⟨Or.inl hy, by omega, by omega⟩

/-- Every entry of a probe pass has `z ≤ v.2.2 + 7` and `x` within the
row's own window below and `31` above the pass frame `v`. -/
theorem probePassIdx_bound (p : Parity) (v : Key) (s0 : PState) (word : List Bool)
    (e : IdxEntry) (he : e ∈ probePassIdx p v s0 word) :
    e.1.2.2 ≤ v.2.2 + 7 ∧ v.1 - 32 * (word.length : ℤ) + 31 ≤ e.1.1 ∧ e.1.1 ≤ v.1 + 31 := by
  have he' : e ∈ passKeys (fun s b => (pdelta s b).2)
      (fun s b => shiftEntries v ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
      (fun k => ((-32 * (k:ℤ), 0, 0) : Key)) s0 word := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s0 word e he'
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hg := fst_mem_zip _ _ u hu
  have hb := List.all_eq_true.mp (pgeomK_bound (pgeoOf p s' b')) u.1 hg
  simp only [decide_eq_true_eq] at hb
  obtain ⟨hxlo, hxhi, hz⟩ := hb
  simp only [addKey]
  refine ⟨by omega, by omega, by omega⟩

/-- The column pieces `resetColumnsIdx p n true (List.replicate (n+1) false)`
have local `y ≥ 2` and absolute `x ∈ [-32*n-1, 32]`. -/
theorem resetColumnsIdx_bound (p : Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n true (List.replicate (n + 1) false)) :
    2 ≤ e.1.2.1 ∧ -32 * (n:ℤ) - 1 ≤ e.1.1 ∧ e.1.1 ≤ 32 := by
  have he' : e ∈ passKeys (fun _ _ => false)
      (fun s _ => shiftEntries (col (-(n:ℤ))) ((colT p s).map entryIdx))
      (fun k => col k) true (List.replicate (n + 1) false) := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ true (List.replicate (n + 1) false) e he'
  simp only [List.length_replicate] at hj
  simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at ht
  obtain ⟨w, hw, rfl⟩ := ht
  have hb := List.all_eq_true.mp (colT_bound p s') w hw
  simp only [decide_eq_true_eq] at hb
  obtain ⟨hxlo, hxhi, hy⟩ := hb
  simp only [addKey, col, entryIdx, Entry.cell]
  refine ⟨by omega, by omega, by omega⟩

/-- **The whole row-to-row reset's bounding box**, for any parity and any
station count `n`: local `y ≥ 2` and absolute `x ∈ [-32*n-3, 32]`. -/
theorem resetIdx_bound (p : Parity) (n : ℕ) (e : IdxEntry) (he : e ∈ resetIdx p n) :
    2 ≤ e.1.2.1 ∧ -32 * (n:ℤ) - 3 ≤ e.1.1 ∧ e.1.1 ≤ 32 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨w, hw, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_bound p) w hw
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [entryIdx, Entry.cell]
    exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := resetColumnsIdx_bound p n e hCols
    exact ⟨hy, by omega, by omega⟩
  · simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at hHead
    obtain ⟨w, hw, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_bound p) w hw
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [addKey, col, entryIdx, Entry.cell]
    exact ⟨by omega, by omega, by omega⟩

/-- Under the machine/word-length coupling, every row's frame origin sits at
absolute column `C + 1`, regardless of the row index `k`. -/
theorem rowOffsetKey_x (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) :
    (rowOffsetKey C M ds k).1 = 32 * ((C:ℤ) + 1) := by
  have h := tail_length_of_coupling M ds hlen k
  have h' : ((probeTail ds k).length : ℤ) = (M:ℤ) + 1 := by exact_mod_cast h
  simp only [rowOffsetKey]
  rw [h']
  ring

/-- **One probe row's bounding box**, under the coupling `hlen`: absolute
`z ≤ -7` (uniformly, no disjunction needed) and `x ∈ [32*(C-M)-1,
32*(C+1)+31]`. -/
theorem probeRow_bound (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (e : IdxEntry)
    (he : e ∈ probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial
      (probeWord (rowWord ds k))) :
    e.1.2.2 ≤ (-7:ℤ) ∧ 32 * ((C:ℤ) - M) - 1 ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 1) + 31 := by
  have hwlen := row_length_of_coupling M ds hlen k
  have hb := probePassIdx_bound (rowParity k) (rowOffsetKey C M ds k) pInitial
    (probeWord (rowWord ds k)) e he
  rw [hwlen] at hb
  have hx := rowOffsetKey_x C M ds hlen k
  have hz : (rowOffsetKey C M ds k).2.2 = (-14:ℤ) := by simp [rowOffsetKey]
  obtain ⟨h1, h2, h3⟩ := hb
  rw [hz] at h1
  rw [hx] at h2 h3
  push_cast at h2 h3
  exact ⟨by omega, by omega, by omega⟩

/-- **One row-generation's bounding box** (probe pass plus its trailing
reset), under `hCM` and `hlen`: same window as `schedCell_bounds` below. -/
theorem roundIdx_bound (C M : ℕ) (ds : List Bool) (hCM : M ≤ C)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (e : IdxEntry)
    (he : e ∈ roundIdx C M ds k) :
    (2 ≤ e.1.2.1 ∨ e.1.2.2 ≤ -7) ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 2) + 1 := by
  simp only [roundIdx, List.mem_append] at he
  rcases he with hProbe | hReset
  · obtain ⟨hz, hxlo, hxhi⟩ := probeRow_bound C M ds hlen k e hProbe
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    exact ⟨Or.inr hz, by omega, by omega⟩
  · simp only [shiftEntries, List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hn := tail_length_of_coupling M ds hlen k
    have hb := resetIdx_bound (rowParity k) (probeTail ds k).length u hu
    obtain ⟨hy, hxlo, hxhi⟩ := hb
    have hn' : ((probeTail ds k).length : ℤ) = (M:ℤ) + 1 := by exact_mod_cast hn
    have hx := rowOffsetKey_x C M ds hlen k
    have hy0 : (rowOffsetKey C M ds k).2.1 = 17 * ((k:ℤ) + 1) := by simp [rowOffsetKey]
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    have hk0 : (0:ℤ) ≤ (k:ℤ) := by exact_mod_cast Nat.zero_le k
    simp only [addKey]
    rw [hn'] at hxlo
    exact ⟨Or.inl (by omega), by omega, by omega⟩

/-- The chain plus every round up to (not including) generation `kk`. -/
theorem entryScheduleIdx_bound (C M : ℕ) (ds : List Bool) (hCM : M ≤ C)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ∀ (kk : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds kk →
      (2 ≤ e.1.2.1 ∨ e.1.2.2 ≤ -7) ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 2) + 1
  | 0, e, he => chainIdx_bound C M hCM e he
  | kk + 1, e, he => by
      simp only [entryScheduleIdx, List.mem_append] at he
      rcases he with h | h
      · exact entryScheduleIdx_bound C M ds hCM hlen kk e h
      · exact roundIdx_bound C M ds hCM hlen kk e h

/-- **Main result (step 3).** For every `C`, `M`, `ds` with `M ≤ C` and the
machine/word-length coupling `hlen`, every `SchedCell` satisfies the local
disjunction `y ≥ 2 ∨ z ≤ -7` and the x-window `[-3, 32*(C+2)+1]`. The upper
end matches the plan; the lower end corrects it from `32*(C-M)-1` to the
tight constant `-3` (see the file docstring). -/
theorem schedCell_bounds (C M : ℕ) (ds : List Bool) (hCM : M ≤ C)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (q : Key) (hq : SchedCell C M ds q) :
    (2 ≤ q.2.1 ∨ q.2.2 ≤ -7) ∧ (-3:ℤ) ≤ q.1 ∧ q.1 ≤ 32 * ((C:ℤ) + 2) + 1 := by
  simp only [SchedCell, completeScheduleIdx, List.mem_map, List.mem_append] at hq
  obtain ⟨e, he, rfl⟩ := hq
  rcases he with h | h
  · exact entryScheduleIdx_bound C M ds hCM hlen (val ds) e h
  · obtain ⟨hz, hxlo, hxhi⟩ := probeRow_bound C M ds hlen (val ds) e h
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    exact ⟨Or.inr hz, by omega, by omega⟩

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.ServiceModel
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Intake.Lane
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Lane

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 SpatialOwner)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

/-- A lane cell inside the receiver cube lies in the receiver's block. -/
theorem laneCell_blockIndex (n : ℕ) (e : Edge) {q : Position 3}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) (lanePt n e.2 q)) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
        slice.embed (destination e) :=
  Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ h

variable {SL : Type} [DecidableEq SL]

section Cube

/-- Rotation by a side keeps a point with all coordinates in `(-H, H)` in the
cube. -/
theorem inCube_rotSide_of_bounds {H X Y Z : ℤ} (hX : -H < X ∧ X < H) (hY : -H < Y ∧ Y < H)
    (hZ : -H < Z ∧ Z < H) (s : Side) : InCube H (rotSide s (X, Y, Z)) := by
  fin_cases s <;> simp only [InCube, rotSide] <;> omega

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

end Cube

end

end Tile.Construction.Intake.Lane

namespace Tile.Construction.Intake.Lane

end Tile.Construction.Intake.Lane



end

-- source: Tile.Construction.Model.PayloadScale
section

set_option autoImplicit false

namespace Tile.Construction.Model.PayloadScale

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

theorem r5C_le (n : ℕ) : r5C n ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
  unfold r5C; omega

/-- **The `hC` premise**: the payload size is at most the R5 word length. -/
theorem r5C_le_Lz (n : ℕ) : (r5C n : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz n := by
  unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast r5C_le n

open Tile.Construction.Intake.Lane

open Tile.ATAM Tile.Geometry

open Tile.ATAM.R5Service (Tile3)

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Model.PayloadScale



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell laneCell_blockIndex inCube_rotSide_of_bounds)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

/-- A lane-box cell is placed inside the destination cube. -/
theorem box_inCube {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (s : Side) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi; have := hb.y_lo
  have := hb.y_hi; have := hb.z_lo; have := hb.z_hi
  unfold lanePt
  apply inCube_rotSide_of_bounds <;> (try simp only [gX, gY]) <;> constructor <;> omega

/-- **`recv_home`**: a lane-box cell lies in the destination's block. -/
theorem deep_home {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (e : Edge) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
        slice.embed (destination e) :=
  laneCell_blockIndex n e (box_inCube hb e.2)

/-- **Depth of a deep lane cell**: at least `123` from every face. -/
theorem deep_depth {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : 9 ≤ q 1)
    (s : Side) (f : Fin 4) : 123 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi
  have := hb.y_hi
  rw [hH]
  unfold lanePt
  fin_cases s <;> fin_cases f <;> simp only [depthOf, rotSide, gX, gY] <;> omega

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



end

-- source: Tile.Construction.Intake.LaneExtra
section

set_option autoImplicit false

namespace Tile.Construction.Intake.LaneExtra

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Intake.Lane

open Tile.Construction.Seed.LaneVacant

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

open Tile.Construction.Chain.RetentionSeedLayout

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

open Tile.Construction.Probe.Word (val probeWord rowWord)

@[simp] theorem keyPos_0 (q : Key) : keyPos q 0 = q.1 := rfl

@[simp] theorem keyPos_1 (q : Key) : keyPos q 1 = q.2.1 := rfl

@[simp] theorem keyPos_2 (q : Key) : keyPos q 2 = q.2.2 := rfl

variable {SL : Type}

theorem resetTail_box (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetTail p).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := Tile.Construction.Prefix.Q6serGen.resetTail_cells he
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

theorem resetHead_box (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetHead p).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := Tile.Construction.Prefix.Q6serGen.resetHead_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem colT_box (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : Bool) :
    (Tile.Construction.Probe.Reset.colT p s).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := colT_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem pgeomK_box (g : ℕ) :
    (pgeomK g).all (fun q => decide (-1 ≤ q.2.1 ∧ q.2.1 ≤ 30 ∧ -20 ≤ q.2.2 ∧ q.2.2 ≤ 20)) = true :=
  List.all_eq_true.mpr fun q hq => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := pgeomK_slab hq
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

theorem probePassIdx_yz (p : Tile.Construction.Prefix.Q6serGen.Parity) (v : Key)
    (s0 : Tile.Construction.Prefix.Q6serGen.PState)
    (word : List Bool) (e : IdxEntry) (he : e ∈ probePassIdx p v s0 word) :
    v.2.1 - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ v.2.1 + 30 ∧ v.2.2 - 20 ≤ e.1.2.2 ∧
      e.1.2.2 ≤ v.2.2 + 20 := by
  have he' : e ∈ passKeys (fun s b => (Tile.Construction.Prefix.Q6serGen.pdelta s b).2)
      (fun s b => shiftEntries v ((pgeomK (Tile.Construction.Prefix.Q6serGen.pgeoOf p s b)).zip
          (Tile.Construction.Prefix.Q6serGen.pidx p s b)))
      (fun k => ((-32 * (k:ℤ), 0, 0) : Key)) s0 word := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s0 word e he'
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hg := fst_mem_zip _ _ u hu
  have hb := List.all_eq_true.mp (pgeomK_box (Tile.Construction.Prefix.Q6serGen.pgeoOf p s' b')) u.1
      hg
  simp only [decide_eq_true_eq] at hb
  simp only [addKey]
  omega

theorem resetIdx_yz (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) :
    2 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 30 ∧ -20 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 20 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨w, hw, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_box p) w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [entryIdx, Tile.Construction.Chain.Chain.Entry.cell]
    omega
  · have he' : e ∈ passKeys (fun _ _ => false)
        (fun s _ => shiftEntries (Tile.Construction.Chain.Chain.col (-(n:ℤ)))
          ((Tile.Construction.Probe.Reset.colT p s).map entryIdx))
        (fun k => Tile.Construction.Chain.Chain.col k) true (List.replicate (n + 1) false) := hCols
    obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
      mem_passKeys _ _ _ true (List.replicate (n + 1) false) e he'
    simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at ht
    obtain ⟨w, hw, rfl⟩ := ht
    have hb := List.all_eq_true.mp (colT_box p s') w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [addKey, Tile.Construction.Chain.Chain.col, entryIdx,
        Tile.Construction.Chain.Chain.Entry.cell]
    omega
  · simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at hHead
    obtain ⟨w, hw, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_box p) w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [addKey, Tile.Construction.Chain.Chain.col, entryIdx,
        Tile.Construction.Chain.Chain.Entry.cell]
    omega

end Tile.Construction.Intake.LaneExtra



end

-- source: Tile.Construction.Probe.RegionBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RegionBounds

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.ScheduleIdx

section Ret

open Tile.Construction.Return.WinnerReturnForced

theorem boxB_mem {xl xh yl yh zl zh : ℤ} {L : List Cell} (h : boxB xl xh yl yh zl zh L = true)
    {c : Cell} (hc : c ∈ L) :
    xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh :=
  of_decide_eq_true (List.all_eq_true.mp h c hc)

/-- A cell of a polyline lies in a box once the turning points do
(`Tile.Construction.Chain.TemplateBoxes.polyline_inReg`). -/
theorem inBox_of_poly {xl xh yl yh zl zh : ℤ} {xs : List Segments.Pt}
    (h : ∀ c ∈ xs, Segments.InReg xl xh yl yh zl zh c) {c : Cell}
    (hc : c ∈ Segments.polyline xs) :
    decide (xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh) = true :=
  decide_eq_true (Tile.Construction.Chain.TemplateBoxes.polyline_inReg h c hc)

theorem box_h : boxB (-2) 49 8 39 1 12 hCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [hCells, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.startT_poly,
    Tile.Construction.Return.TemplateTurns.ainFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.startTurns,
          Tile.Construction.Return.TemplateTurns.ainForkTurns, Segments.InReg]) hc

theorem box_aP : boxB (-2) 31 8 8 4 12 aPCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [aPCells, aPeriod, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.acontT_poly,
    Tile.Construction.Return.TemplateTurns.ainFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.acontTurns,
          Tile.Construction.Return.TemplateTurns.ainForkTurns, Segments.InReg]) hc

theorem box_astop : boxB (-2) (-1) 3 8 6 12 astopCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [astopCells, Tile.Construction.Return.TemplateTurns.astopT_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.astopTurns, Segments.InReg])
      hc

theorem box_bin : boxB (-2) 1 2 4 (-1) 12 binCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [binCells, Tile.Construction.Return.TemplateTurns.binFork_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.binForkTurns,
      Segments.InReg]) hc

theorem box_bP : boxB (-2) 1 2 20 (-1) 12 bPCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [bPCells, bPeriod, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.bcontT_poly,
    Tile.Construction.Return.TemplateTurns.binFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.bcontTurns,
          Tile.Construction.Return.TemplateTurns.binForkTurns, Segments.InReg]) hc

theorem box_bstop : boxB (-2) 1 (-4) 5 (-1) 12 bstopCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [bstopCells, Tile.Construction.Return.TemplateTurns.bstopT_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.bstopTurns, Segments.InReg])
      hc

theorem box_cprime : boxB (-3) (-3) (-4) (-4) 12 12
    [Tile.Construction.Return.Generated.cprimeIn.cell] =
    true := by
  simp [boxB, Tile.Construction.Return.Generated.cprimeIn,
      Tile.Construction.Return.Generated.Entry.cell]

/-- Every RET template cell (walk and `C'` entry), with horizontal parameter
`n` and vertical parameter `m`, lies in `[-3, 32n+49] × [-4, 17m+39] × [-1, 12]`. -/
theorem retTemplate_bounds {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m ++ cellsWB m) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 * (n : ℤ) + 49 ∧ -4 ≤ c.2.1 ∧ c.2.1 ≤ 17 * (m : ℤ) + 39 ∧
      -1 ≤ c.2.2 ∧ c.2.2 ≤ 12 := by
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases List.mem_append.mp h with h | h
  · rcases mem_cellsWA h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_h hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
    · have := boxB_mem box_aP hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
    · have := boxB_mem box_astop hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
  · rcases mem_cellsWB h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ |
        ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_bin hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_bP hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_bstop hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_cprime hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega

end Ret

end Tile.Construction.Probe.RegionBounds



end

-- source: Tile.Construction.Return.CdNativeJ
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdNativeJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime

open Tile.Construction.Passes.Out.BtermLiftJ (Pt dv mv P GoodStep GoodRoute walk blk)

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -3 ≤ c.1 ∧ c.1 ≤ -1 ∧ c.2.2 ≤ 0) ∧
    konnC ∉ headC ∧ cC ∉ headC ∧ sC ∉ headC ∧ (∀ c ∈ headC, c ∉ perC) ∧
    (∀ c ∈ headC, c ∉ tailC) := by
  decide

theorem per_geom : perC.Nodup ∧ ∀ c ∈ perC, -33 ≤ c.1 ∧ c.1 ≤ -1 ∧ 3 ≤ c.2.1 ∧ c.2.2 ≤ 0 ∧
    (c.1 = -33 → c.2.2 = 0) ∧ (c.1 = -1 → c.2.2 = -1) := by
  decide

theorem tail_geom : tailC.Nodup ∧ ∀ c ∈ tailC, c.1 = -1 ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ 2 ∧ c.2.2 = 0 := by
  decide

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem persM_fst : ∀ k, (persM k).map Prod.fst = (persC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [persM, persC, List.map_append, List.map_append, persM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (k : ℕ) : (routeM k).map Prod.fst = (cellsK k).map P := by
  simp only [routeM, cellsK, tailM, List.map_append, persM_fst, List.map_map]
  rfl

theorem mem_persC {c : Pt} : ∀ {k : ℕ}, c ∈ persC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ perC, c = c0 + sh j
  | 0, h => by simp [persC] at h
  | k + 1, h => by
    rw [persC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_persC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Transport

variable {La L' : Type} [DecidableEq La] [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

end Transport

section Joint

variable {L' : Type} [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

theorem routeM_eq (k : ℕ) : routeM k = bodyM k ++ [toMove (sh 0) gateEntry] := by
  simp [routeM, bodyM, tailM]

theorem routeJ_append (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    routeJ f ρ k ++ [gateJ f ρ] = (routeM k).map (mapM ρ f) := by
  simp [routeJ, gateJ, routeM_eq]

theorem routeJ_cells (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst = (cellsK k).map fun c => ρ (P c) := by
  rw [routeJ_append]
  have h := congrArg (List.map ρ) (routeM_fst k)
  simp only [List.map_map, Function.comp_def] at h ⊢
  simpa [mapM] using h

end Joint

noncomputable section

section Native

open Tile.Simulation Tile.Blocks

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Passes.Choice (Entry)

open Tile.ATAM.R5Service (Macro)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem cellsK_z (k : ℕ) : ∀ c ∈ cellsK k, c.2.2 ≤ 0 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := (head_geom.2.1 h hh).2.2
    obtain ⟨x, y, z⟩ := h
    simpa [sh] using this
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, -, c0, hc0, rfl⟩ := mem_persC hc
    have := (per_geom.2 c0 hc0).2.2.2.1
    obtain ⟨x, y, z⟩ := c0
    simpa [sh] using this
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (tail_geom.2 t ht).2.2.2
    obtain ⟨x, y, z⟩ := t
    simp [sh] at this ⊢
    omega

theorem gate_mem_cellsK (k : ℕ) : ((-1, 1, 0) : Pt) + sh 0 ∈ cellsK k := by
  refine List.mem_append_right _ (List.mem_append_right _ ?_)
  exact List.mem_map_of_mem (f := (· + sh 0)) (by decide : ((-1, 1, 0) : Pt) ∈ tailC)

/-- The entries of the native C′/D′ schedule sit at C′/D′ cells. -/
theorem cdSched_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdSchedJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  have : m.1 ∈ (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst :=
    List.mem_map_of_mem (List.mem_append_left _ hm)
  rw [routeJ_cells] at this
  obtain ⟨c, hc, h⟩ := List.mem_map.mp this
  exact ⟨c, hc, h.symm⟩

theorem cdFull_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdFullJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  rcases List.mem_append.mp he with he | he
  · exact cdSched_cell he
  · rw [List.mem_singleton] at he
    subst he
    exact ⟨_, gate_mem_cellsK k, rfl⟩

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn bstopT)

end Native

end

end Tile.Construction.Return.CdNativeJ



end

-- source: Tile.Construction.Return.RetResidue
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Race (Race55Source.zp)

open Tile.Construction.Native.QT (rhoPow)

section Spelling

end Spelling

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) =
    (0, 0, -14) := by
  fin_cases d <;> rfl

/-- The lane's linear part for side `s` is the tile rotation of frame `2`. -/
theorem lane_rotP (s : Side) :
    (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition = rotP 2 s := by
  funext p
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [rotP, rhoPow, Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, opp]

end Lane

section Readers

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Readers

end Tile.Construction.Return.RetResidue



end

-- source: Tile.Construction.Native.ZoneTable
section

open Tile.Construction.Return.CdNativeJ (cdFullJ cellsK cdOff cdFull_cell mem_persC head_geom per_geom tail_geom sh)

set_option autoImplicit false

namespace Tile.Construction.Native.ZoneTable

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.Footprint (chainLegs ChainLeg kindBox stdBox dlyBox)

open Tile.Construction.Race (Race55Source.zp Race55Source.zm)

section Centre

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Centre

open Tile.Construction.Chain.Footprint (params yF T1 T31 T32 T33 chain0 chain1 chain3)

open Tile.Construction.Chain.RetentionCommit (InStrip recv dirOf)

open Tile.Construction.Model.ServiceInstallLayout (incoming destination destination_incoming)

section Selected2

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- The C′/D′ cells of entry station `k` have `x ≤ 32k - 1`. -/
theorem cellsK_x (k : ℕ) : ∀ c ∈ cellsK k, c.1 ≤ 32 * (k : ℤ) - 1 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := (head_geom.2.1 h hh).2.1
    obtain ⟨x, y, z⟩ := h
    simp [sh] at this ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, hj, c0, hc0, rfl⟩ := mem_persC hc
    have := (per_geom.2 c0 hc0).2.1
    obtain ⟨x, y, z⟩ := c0
    simp [sh] at this ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (tail_geom.2 t ht).1
    obtain ⟨x, y, z⟩ := t
    simp [sh] at this ⊢
    omega

end Selected2

section Carried

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Model.PayloadScale (r5C)

open Tile.Construction.Model.ServiceInstallLayout (opp)

variable {SL : Type} [DecidableEq SL] {U : System 3 SL}

end Carried

section TailCells

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- `apexOff` stays in `x ∈ [-18, 0]`, `y ∈ [-37, -1]`. -/
theorem apexOff_bounds (k : Fin 55) :
    -18 ≤ apexOff k 0 ∧ apexOff k 0 ≤ 0 ∧ -37 ≤ apexOff k 1 ∧ apexOff k 1 ≤ -1 := by
  obtain ⟨k, hk⟩ := k
  unfold apexOff
  by_cases h : k ≤ 18 <;> simp [h] <;> omega

end TailCells

end Tile.Construction.Native.ZoneTable



end

-- source: Tile.Construction.Intake.TailRuns
section

open Tile.Construction.Return.RetNativeJ (rotD rotP claimPos)

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Intake.TailRuns

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

section Coupling

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Model.Params (paddedBitsLE)

/-- The value of padded little-endian digits. -/
theorem val_paddedBitsLE : ∀ (w v : ℕ), val (paddedBitsLE w v) = v % 2 ^ w
  | 0, v => by simp [paddedBitsLE, val, Nat.mod_one]
  | w + 1, v => by
      simp only [paddedBitsLE, val]
      rw [val_paddedBitsLE w (v / 2), pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

/-- **The height fits its width** (the width fixed point). -/
theorem heightR5_lt (n : ℕ) : Tile.Construction.Model.Scale.heightR5 n < 2 ^
    (Tile.Construction.Model.Scale.widths n).2 := by
  have hf := congrArg Prod.snd (Tile.Construction.Model.Scale.widths_fixed n)
  simp only [Tile.Construction.Model.Scale.widthStep] at hf
  have hs := Nat.lt_size_self (Tile.Construction.Model.Scale.heightR5 n)
  have hle : Nat.size (Tile.Construction.Model.Scale.heightR5 n) ≤
      (Tile.Construction.Model.Scale.widths n).2 := by
    rw [← hf]; exact le_max_right _ _
  exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hle)

/-- **The delivered probe digits encode the block height.** -/
theorem val_seedProbe (n : ℕ) :
    val (Tile.Construction.Seed.MacroSeedWord.seedProbe n) =
        Tile.Construction.Model.Scale.heightR5 n := by
  rw [Tile.Construction.Seed.MacroSeedWord.seedProbe, val_paddedBitsLE]
  exact Nat.mod_eq_of_lt (heightR5_lt n)

end Coupling

section Bridge

open Tile.Construction.Race.Race55Source (aIn aOut nativeTile)

open Tile.Construction.Intake.TailConcrete (apexOff apexTile)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

open Tile.Construction.Passes.Choice (Entry)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Bridge

end Tile.Construction.Intake.TailRuns



end

-- source: Tile.Construction.Intake.ProbeTailInTailNative
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProbeTailInTailNative

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Tile3)

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Seed.MacroSeedWord (seedProbe)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

/-- One fixed chain template per constructor case, including the exit X. -/
theorem chainTmpl_yz (k : CKind) :
    (chainTmpl k).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 55 ∧
        (-64 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 64)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box k e he
    refine decide_eq_true ?_
    cases k <;>
      simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
          Tile.Construction.Chain.TemplateBoxes.chainLo,
        Tile.Construction.Chain.TemplateBoxes.chainHi, Tile.Construction.Chain.Chain.Entry.cell]
            at h <;>
      omega

theorem resetTail_yz (p : Parity) :
    (resetTail p).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := resetTail_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem colT_yz (p : Parity) (s : Bool) :
    (colT p s).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := colT_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem resetHead_yz (p : Parity) :
    (resetHead p).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := resetHead_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

/-- The eight probe geometries; all other geometry indices are empty. -/
theorem pgeomK_yz (g : ℕ) :
    (pgeomK g).all (fun q => decide
      ((-1 : ℤ) ≤ q.2.1 ∧ q.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ q.2.2 ∧ q.2.2 ≤ 32)) = true :=
  List.all_eq_true.mpr fun q hq => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := pgeomK_slab hq
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

/-- Column translations do not change either y or z. -/
theorem chainRouteIdx_yz :
    ∀ (parts : List (CKind × ℤ)) (e : IdxEntry),
      e ∈ chainRouteIdx parts →
      0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 55 ∧
        (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64
  | [], e, he => by simp [chainRouteIdx] at he
  | part :: parts, e, he => by
      simp only [chainRouteIdx, List.mem_append] at he
      rcases he with he | he
      · simp only [chainPieceIdx, List.mem_map] at he
        obtain ⟨t, ht, rfl⟩ := he
        have hb := List.all_eq_true.mp (chainTmpl_yz part.1) t ht
        simp only [decide_eq_true_eq] at hb
        simpa only [addKey, col, Entry.cell, zero_add] using hb
      · exact chainRouteIdx_yz parts e he

theorem chainIdx_yz (C M : ℕ) (e : IdxEntry)
    (he : e ∈ chainIdx C M) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  unfold chainIdx at he
  exact chainRouteIdx_yz _ e he

/-- The arbitrary station-origin x shift is irrelevant to these bounds. -/
theorem probePassIdx_yz (p : Parity) (v : Key) (s : PState)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ probePassIdx p v s word) :
    v.2.1 - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ v.2.1 + 38 ∧
      v.2.2 - 32 ≤ e.1.2.2 ∧ e.1.2.2 ≤ v.2.2 + 32 := by
  change e ∈ passKeys (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries v
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0)) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (pgeomK_yz (pgeoOf p s' b'))
    u.1 (fst_mem_zip _ _ u hu)
  simp only [decide_eq_true_eq] at hb
  simp only [addKey]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- This works for any state and word, not just the reset's replicated word. -/
theorem resetColumnsIdx_yz (p : Parity) (n : ℕ) (s : Bool)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n s word) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 38 ∧
      (-32 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 32 := by
  change e ∈ passKeys (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ)))
      ((colT p s).map entryIdx))
    (fun j => col j) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (colT_yz p s') u hu
  simp only [decide_eq_true_eq] at hb
  simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

theorem resetIdx_yz (p : Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 38 ∧
      (-32 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 32 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨u, hu, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_yz p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [entryIdx, Entry.cell] using hb
  · exact resetColumnsIdx_yz p n true (List.replicate (n + 1) false) e hCols
  · simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at hHead
    obtain ⟨u, hu, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_yz p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

/-- A row begins at y = 17*(k+1), z = -14. No length coupling is needed. -/
theorem probeRow_yz (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ probePassIdx (rowParity k) (rowOffsetKey C M ds k)
      pInitial (probeWord (rowWord ds k))) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  have hb := probePassIdx_yz (rowParity k) (rowOffsetKey C M ds k)
    pInitial (probeWord (rowWord ds k)) e he
  simp only [rowOffsetKey] at hb
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem roundIdx_yz (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ roundIdx C M ds k) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  simp only [roundIdx, List.mem_append] at he
  rcases he with hProbe | hReset
  · exact probeRow_yz C M ds k e hProbe
  · simp only [shiftEntries, List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hb := resetIdx_yz (rowParity k) (probeTail ds k).length u hu
    simp only [addKey, rowOffsetKey]
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem entryScheduleIdx_yz (C M : ℕ) (ds : List Bool) :
    ∀ (k : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds k →
      0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
        (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64
  | 0, e, he => by
      simpa only [Nat.cast_zero, mul_zero, zero_add] using chainIdx_yz C M e he
  | k + 1, e, he => by
      simp only [entryScheduleIdx, List.mem_append] at he
      rcases he with h | h
      · obtain ⟨hy0, hy1, hz0, hz1⟩ := entryScheduleIdx_yz C M ds k e h
        exact ⟨hy0, by omega, hz0, hz1⟩
      · obtain ⟨hy0, hy1, hz0, hz1⟩ := roundIdx_yz C M ds k e h
        exact ⟨hy0, by omega, hz0, hz1⟩

/-- The missing y upper bound, together with both y/z lower bounds. -/
theorem schedCell_yz (C M : ℕ) (ds : List Bool) (q : Key)
    (hq : SchedCell C M ds q) :
    0 ≤ q.2.1 ∧ q.2.1 ≤ 17 * (val ds : ℤ) + 55 ∧
      (-64 : ℤ) ≤ q.2.2 ∧ q.2.2 ≤ 64 := by
  simp only [SchedCell, completeScheduleIdx, List.mem_map, List.mem_append] at hq
  obtain ⟨e, he, rfl⟩ := hq
  rcases he with h | h
  · exact entryScheduleIdx_yz C M ds (val ds) e h
  · exact probeRow_yz C M ds (val ds) e h

/-- Transport physical-schedule membership without evaluating that schedule. -/
theorem schedCell_of_complete_mem (S : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (C M : ℕ) (ds : List Bool) {pl : S.Placement}
    (hpl : pl ∈ Tile.Construction.Probe.RowsRegionalComplete.completeSchedule S C M ds) :
    SchedCell C M ds (keyPos pl.position) := by
  have hm : (keyPos pl.position, pl.tile) ∈
      (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule S C M ds).map
        (fun p => (keyPos p.position, p.tile)) :=
    List.mem_map.mpr ⟨pl, hpl, rfl⟩
  rw [completeSchedule_eq_idx S C M ds] at hm
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  change keyPos pl.position ∈ (completeScheduleIdx C M ds).map Prod.fst
  exact List.mem_map.mpr ⟨e, he, congrArg Prod.fst heq⟩

theorem seedProbe_coupling (n : ℕ) :
    (probeWord (rowWord (seedProbe n) 0)).length = r5M n + 2 := by
  simp only [Tile.Construction.Probe.Word.probeRow_length,
      Tile.Construction.Seed.MacroSeedWord.seedProbe,
    Tile.Construction.Model.Params.paddedBitsLE_length, Tile.Construction.Model.PayloadScale.r5M]
  omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Intake.ProbeTailInTailNative



end

-- source: Tile.Construction.Reset.TailHead
section

set_option autoImplicit false

namespace Tile.Construction.Reset.TailHead

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory

theorem resetTail_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetTail p =
      (List.finRange 13).map (tailEntry p) ++ [forkEntry p true] := by
  cases p <;> rfl

theorem resetHead_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetHead p =
      (List.finRange 51).map (headEntry p) := by
  cases p <;> rfl

theorem tail_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    (renderEntry (tailEntry p i)).1 = (tailSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem head_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    (renderEntry (headEntry p i)).1 = (headSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem fork_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    (renderEntry (forkEntry p first)).1 =
      (forkSourceMove p first).1 := by
  cases first <;> cases p <;>
    funext axis <;> fin_cases axis <;> rfl

/-- Six-face equality for all thirteen actual serial tail occurrences.
The fourteenth numeric row is separately proved to be the first fork. -/
theorem tail_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    rawTail p i = Tile.Construction.Prefix.ProbeResetLN.faces (tailRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- All 51 actual head rows, including the last opposite-parity launch. -/
theorem head_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    rawHead p i = Tile.Construction.Prefix.ProbeResetLN.faces (headRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Both fork classes in the existing Probe source grammar. -/
theorem fork_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    rawFork p first = Tile.Construction.Prefix.ProbeResetLN.faces (forkRole p first) := by
  cases p <;> cases first <;> decide +kernel

/-- Ordered original 14-entry tail, not a fictitious 13-entry reset. -/
theorem numeric_tail_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetTail p).map renderEntry =
      (List.finRange 13).map (tailSourceMove p) ++
        [forkSourceMove p true] := by
  rw [resetTail_entries, List.map_append, List.map_map, List.map_singleton]
  have hs :
      (List.finRange 13).map (renderEntry ∘ tailEntry p) =
        (List.finRange 13).map (tailSourceMove p) := by
    apply List.map_congr_left
    intro i _
    exact Prod.ext (tail_position p i) (tail_numeric_spell p i)
  have hf : renderEntry (forkEntry p true) = forkSourceMove p true :=
    Prod.ext (fork_position p true) (fork_numeric_spell p true)
  rw [hs, hf]

theorem numeric_head_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetHead p).map renderEntry =
      (List.finRange 51).map (headSourceMove p) := by
  rw [resetHead_entries, List.map_map]
  apply List.map_congr_left
  intro i _
  exact Prod.ext (head_position p i) (head_numeric_spell p i)

theorem renderEntry_atE (v : Tile.Construction.Chain.Chain.Cell)
    (e : Tile.Construction.Chain.Chain.Entry) :
    renderEntry (Tile.Construction.Chain.Chain.atE v e) =
      translateMove (Tile.Construction.Chain.Chain.cellPos v) (renderEntry e) := by
  unfold renderEntry
  rw [Tile.Construction.Chain.Chain.dec_atE]
  rfl

theorem numeric_head_source_list_atE (v : Tile.Construction.Chain.Chain.Cell)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    ((Tile.Construction.Prefix.Q6serGen.resetHead p).map (Tile.Construction.Chain.Chain.atE v)).map
        renderEntry =
      ((List.finRange 51).map (headSourceMove p)).map
        (translateMove (Tile.Construction.Chain.Chain.cellPos v)) := by
  calc
    _ = ((Tile.Construction.Prefix.Q6serGen.resetHead p).map renderEntry).map
        (translateMove (Tile.Construction.Chain.Chain.cellPos v)) := by
      simp only [List.map_map, Function.comp_def, renderEntry_atE]
    _ = _ := by rw [numeric_head_source_list]

end

end Tile.Construction.Reset.TailHead



end

-- source: Tile.Construction.Native.ClaimFactsS4
section

open Tile.Construction.Return.CdNativeJ (cellsK)

open Tile.Construction.Return.CdNativeJ (cellsK cdOff headC perC tailC persC sh mem_persC head_geom per_geom tail_geom cdFullJ cdFull_cell)

set_option autoImplicit false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.ClaimFactsS4

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 Family Cursor JobMode Slot)

open Tile.Construction.Family.FamNativeSelected2

open Tile.Construction.Race (Race55Source.zp)

section Own

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming destination_incoming opp gX gY)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Chain.RegionOwned (InLaneBox)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Passes.Out.BtermLiftJ (P Pt)

open Tile.Construction.Labels.CDprime (Port)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode}

/-- The `y`/`z` extent of the fixed C′/D′ pieces (five fixed local pieces; `decide` on them as in
`Tile.Construction.Return.CdNativeJ.head_geom`). -/
theorem head_yz : ∀ c ∈ headC, -8 ≤ c.2.1 ∧ c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 := by decide

theorem per_yz : ∀ c ∈ perC, c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 := by decide

/-- **The C′/D′ cells of station `k`**: `x ∈ [-3, 32k-1]`, `y ∈ [-8, 77]`, `z ∈ [-35, 0]`. -/
theorem cellsK_box (k : ℕ) : ∀ c ∈ cellsK k,
    -3 ≤ c.1 ∧ c.1 ≤ 32 * (k : ℤ) - 1 ∧ -8 ≤ c.2.1 ∧ c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 ∧ c.2.2 ≤ 0 := by
  intro c hc
  have hx := Tile.Construction.Native.ZoneTable.cellsK_x k c hc
  have hz0 := Tile.Construction.Return.CdNativeJ.cellsK_z k c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have h1 := (head_geom.2.1 h hh)
    have h2 := head_yz h hh
    obtain ⟨x, y, z⟩ := h
    simp [sh] at h1 h2 hx hz0 ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hjk, c0, hc0, rfl⟩ := mem_persC hc
    have h1 := per_geom.2 c0 hc0
    have h2 := per_yz c0 hc0
    obtain ⟨x, y, z⟩ := c0
    simp [sh] at h1 h2 hx hz0 ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have h1 := tail_geom.2 t ht
    obtain ⟨x, y, z⟩ := t
    simp [sh] at h1 hx hz0 ⊢
    omega

end Own

end Tile.Construction.Native.ClaimFactsS4



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailCellSim

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem renderMove_fst (s : Fin 4) (L : List (PhysicalMove 3 String)) :
    (L.map (renderMove s)).map Prod.fst = L.map Prod.fst := by
  simp only [List.map_map, Function.comp_def, renderMove]

theorem tailMovesS_pos (s : Fin 4) (p : Parity) :
    (tailMovesS s p).map Prod.fst = (Tile.Construction.Probe.Reset.tailMoves p).map Prod.fst := by
  unfold tailMovesS Tile.Construction.Probe.Reset.tailMoves
  rw [renderMove_fst, ← Tile.Construction.Reset.TailHead.numeric_tail_source_list]
  simp only [mv, List.map_map, Function.comp_def]
  rfl

theorem headMovesS_pos (s : Fin 4) (p : Parity) (n : ℕ) :
    (headMovesS s p n).map Prod.fst = (Tile.Construction.Probe.Reset.headMoves p n).map
        Prod.fst := by
  have h := congrArg (List.map Prod.fst)
    (Tile.Construction.Reset.TailHead.numeric_head_source_list_atE (col (-(n : ℤ))) p)
  simp only [List.map_map, Function.comp_def] at h
  unfold headMovesS Tile.Construction.Probe.Reset.headMoves
  simp only [mv, atL, List.map_map, Function.comp_def]
  have e1 : ∀ x : Fin 51,
      (translateMove (cellPos (col (-(n : ℤ))))
        (renderMove s (Tile.Construction.Reset.TailHead.headSourceMove p x))).1 =
      (translateMove (cellPos (col (-(n : ℤ))))
        (Tile.Construction.Reset.TailHead.headSourceMove p x)).1 := fun _ => rfl
  simp only [e1]
  rw [← h]
  rfl

theorem placements_pos {S : System 3 String}
    {SN : System 3 Tile.Construction.Prefix.Q6serGen.Label}
    (L : List (PhysicalMove 3 String)) (LN : List (PhysicalMove 3
        Tile.Construction.Prefix.Q6serGen.Label))
    (h : L.map Prod.fst = LN.map Prod.fst) :
    (L.map (Move.toPlacement S)).map (·.position) =
      (LN.map (Move.toPlacement SN)).map (·.position) := by
  simpa only [List.map_map, Function.comp_def, Move.toPlacement_position] using h

/-- **The structural reset has the cells of the numeric reset.** -/
theorem resetScheduleS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (p : Parity) (n : ℕ) :
    (resetScheduleS S s p n).map (·.position) =
      (Tile.Construction.Probe.Reset.resetSchedule SN p n).map (·.position) := by
  unfold resetScheduleS Tile.Construction.Probe.Reset.resetSchedule
  simp only [List.map_append]
  rw [placements_pos _ _ (tailMovesS_pos s p), placements_pos _ _ (headMovesS_pos s p n)]
  congr 2
  exact (resetSim s p n).passSchedule_positions S SN true _

theorem resetScheduleAtS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (v : Position 3) (s : Fin 4) (p : Parity) (r : ℕ) :
    (resetScheduleAtS S v s p r).map (·.position) =
      (Tile.Construction.Probe.RowLedger.resetScheduleAt SN v p r).map (·.position) := by
  unfold resetScheduleAtS Tile.Construction.Probe.RowLedger.resetScheduleAt
  have h := congrArg (List.map (Position.translate v)) (resetScheduleS_positions S SN s p r)
  simpa only [List.map_map, Function.comp_def] using h

end Tile.Construction.Probe.TailSim



end

-- source: Tile.Construction.Probe.TailSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSchedule

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Probe.TailSim

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Model.PayloadScale (r5C r5M)

noncomputable section

theorem sourceState_pInitial :
    Tile.Construction.Passes.Lift.ProbeState.sourceState
        Tile.Construction.Prefix.Q6serGen.pInitial =
        Tile.Construction.Prefix.ProbeState.State.head := rfl

theorem rowSchedule_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) (w : List Bool) :
    ((rowDriverS s n m ds k).passSchedule S Tile.Construction.Prefix.ProbeState.State.head w).map
        (·.position) =
      ((Tile.Construction.Probe.RowFrame.rowDriver n m ds k).passSchedule SN
          Tile.Construction.Prefix.Q6serGen.pInitial w).map
        (·.position) := by
  rw [← sourceState_pInitial]
  exact (rowSim s n m ds k).passSchedule_positions S SN Tile.Construction.Prefix.Q6serGen.pInitial w

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Probe.TailSchedule



end

-- source: Tile.Construction.Invariant.RootOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.RootOwnership

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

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

/-- A bounded signed cell placed in block `q` has exactly its signed
coordinates as centred coordinates. -/
theorem centred_cellOf_blockOff (n : ℕ) (q w : Position 3)
    (hw : Tile.Construction.Select.Sites.Bounded n w) :
    Tile.Construction.Model.ServiceModel.centred n q (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale n) q (Tile.Construction.Model.Repr.blockOff n w)) =
      (w 0, w 1, w 2) := by
  simp only [Tile.Construction.Model.ServiceModel.centred, Blocks.cellOf]
  rw [Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 0,
      Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 1,
    Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 2]
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The decoder centre cell is at depth `halfScale ≥ 170` from every face. -/
theorem centre_deepIn (n : ℕ) (q : Position 3) :
    DeepIn n q (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
        (Tile.Construction.Model.Repr.centerOff n)) := by
  have hH := Tile.Construction.Chain.RetentionCommit.half_ge n
  have hb : Tile.Construction.Select.Sites.Bounded n
      (Tile.Construction.Race.Generated.pos 0 0 (-14)) := by
    intro i
    fin_cases i <;> simp [Tile.Construction.Race.Generated.pos] <;> omega
  intro f
  rw [centerOff_eq, centred_cellOf_blockOff n q _ hb]
  fin_cases f <;> simp [Tile.Construction.Native.RetentionNotch.depthOf,
                      Tile.Construction.Race.Generated.pos] <;> omega

section Layout

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Invariant.RootOwnership



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every cell of the complete numeric P5 chronology (chain, all continuing
generations and the terminal row) has coarse chain-frame bounds
(`Tile.Construction.Probe.TailScheduleBounds.schedCell_bounds`,
`Tile.Construction.Intake.ProbeTailInTailNative.schedCell_yz`). -/
theorem complete_bounds (n : ℕ) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule
        Tile.Construction.Probe.Instance.probeSystem
      (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map
        (·.position)) :
    (-100 ≤ p 0 ∧ p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 60) ∧
      (-100 ≤ p 1 ∧ p 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 100) ∧
          (-100 ≤ p 2 ∧ p 2 ≤ 100) := by
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hp
  have hcell := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_of_complete_mem _ _ _ _ hpl
  have hb := Tile.Construction.Probe.ScheduleIdx.schedCell_bounds _ _ _
      (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    (Tile.Construction.Intake.ProbeTailInTailNative.seedProbe_coupling n) _ hcell
  have hyz := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_yz _ _ _ _ hcell
  rw [Tile.Construction.Intake.TailRuns.val_seedProbe] at hyz
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two n
  simp only [Tile.Construction.Probe.ScheduleIdx.keyPos] at hb hyz
  unfold Tile.Construction.Chain.RetentionHome.Lz Tile.Construction.Chain.RetentionHome.hz
  push_cast [← hC]
  omega

/-- Each continuing generation lies inside every later entry schedule. -/
theorem round_sub_entry (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) :
    ∀ j k, k < j → ∀ pl ∈ Tile.Construction.Probe.TailSchedule.roundScheduleS S s C M ds k,
      pl ∈ Tile.Construction.Probe.TailSchedule.entryScheduleS S s C M ds j
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | j + 1, k, h => by
    intro pl hpl
    simp only [Tile.Construction.Probe.TailSchedule.entryScheduleS, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inl (round_sub_entry S s C M ds j k h pl hpl)
    · exact Or.inr hpl

/-- A structural complete-schedule position is a coarse lane point. -/
theorem completeS_bounds (n : ℕ) (S : System 3 String) (s : Fin 4) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map (·.position)) :
    (-100 ≤ p 0 ∧ p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 60) ∧
      (-100 ≤ p 1 ∧ p 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 100) ∧
          (-100 ≤ p 2 ∧ p 2 ≤ 100) := by
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions S
      Tile.Construction.Probe.Instance.probeSystem] at hp
  exact complete_bounds n hp

/-- A probe row at most the terminal generation is part of the complete chronology. -/
theorem probe_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds + 1) (pl : S.Placement)
    (hpl : pl ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS s C M ds k).passSchedule S
      Tile.Construction.Prefix.ProbeState.State.head (Tile.Construction.Probe.Word.probeWord
          (Tile.Construction.Probe.Word.rowWord ds k))) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
  · refine List.mem_append_left _ (round_sub_entry S s C M ds _ k h pl ?_)
    unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
    exact List.mem_append_left _ hpl
  · exact List.mem_append_right _ hpl

/-- A reset below the terminal generation is part of the complete chronology. -/
theorem reset_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds) (pl : S.Placement)
    (hpl : pl ∈ Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS S
        (Tile.Construction.Probe.RowFrame.rowOffset C M ds k) s
      (Tile.Construction.Probe.RowFrame.rowParity k) (Tile.Construction.Probe.RowFrame.probeTail ds
          k).length) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  refine List.mem_append_left _ (round_sub_entry S s C M ds _ k hk pl ?_)
  unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
  exact List.mem_append_right _ hpl

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- `Tile.Construction.Return.RetResidue.retLane_claim` with the explicit race centre. -/
theorem retLane_claim_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (b : Position 2) (s : Fin 4) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ (claimPos (M + 1) m) =
      at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14) := by
  show Tile.Construction.Intake.Lane.laneCell n (incoming b s) _ = _
  unfold Tile.Construction.Intake.Lane.laneCell Tile.Construction.Intake.Lane.lanePt
  rw [(destination_incoming b s).1]
  congr 1
  rw [← Tile.Construction.Return.RetResidue.rotSide_vertical (incoming b s).2]
  congr 1
  simp only [claimPos, retBase, Position.translate, cellPos, addCell, aAnchor, claimCell,
    claimEntry, Entry.cell, gX, gY, Pi.add_apply, Tile.Construction.Return.Generated.pos,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; push_cast; linarith
  · simp only; linarith
  · simp only; norm_num

/-- `Tile.Construction.Return.RetResidue.retLane_eq_retFrame` with the explicit race centre. -/
theorem retLane_eq_retFrame_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n)
    (hm : (m : ℤ) = hz n) (b : Position 2) (s : Fin 4) (p : Position 3) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ p =
      (retFrame (at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14)) 2 s
          (M + 1) m).ρ p := by
  have hp : p = Position.translate (p - claimPos (M + 1) m) (claimPos (M + 1) m) := by
    simp [Position.translate]
  conv_lhs => rw [hp, (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).lin,
      retLane_claim_at n hC hm b s]
  show Position.translate ((Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L
      (p - claimPos (M + 1) m)) _ =
    Position.translate _ (rotP 2 s p - rotP 2 s (claimPos (M + 1) m))
  have hL : (Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L = rotP 2 s :=
      Tile.Construction.Return.RetResidue.lane_rotP s
  rw [hL]
  have hadd := rotP_add 2 s (p - claimPos (M + 1) m) (claimPos (M + 1) m)
  rw [sub_add_cancel] at hadd
  rw [hadd]
  simp only [Position.translate]
  abel

/-- Every native RET walk cell in the RET lane frame is a lane-box point
(`Tile.Construction.Probe.RegionBounds.retTemplate_bounds`; the box half of
`R5RetCdStars.ret_laneBox`). -/
theorem ret_walk_inBox (n : ℕ) (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.Scale.heightR5 n)
      (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
          (Tile.Construction.Model.PayloadScale.r5M n))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  have hc : en.cell ∈ cellsWA (Tile.Construction.Model.PayloadScale.r5M n + 1)
      (Tile.Construction.Model.Scale.heightR5 n) ++
      cellsWB (Tile.Construction.Model.Scale.heightR5 n) := by
    rw [← walk_cells]
    exact List.mem_map_of_mem (List.mem_append_left _ hen)
  have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds hc
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  push_cast at hb
  have c0 := Tile.Construction.Return.Generated.cellPos_zero en.cell
  have c1 := Tile.Construction.Return.Generated.cellPos_one en.cell
  have c2 := Tile.Construction.Return.Generated.cellPos_two en.cell
  refine ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c0, c1, c2] <;>
    omega

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

/-- Every C′/D′ cell (with B_GATE) in the RET lane frame is a lane-box point
(`Tile.Construction.Native.ClaimFactsS4.cellsK_box`; the box half of `R5RetCdStars.cd_laneBox`). -/
theorem cd_point_inBox (n : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK
        (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.Scale.heightR5 n)
      (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
          (Tile.Construction.Model.PayloadScale.r5M n))
        (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
            (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M
            n))
          (Tile.Construction.Passes.Out.BtermLiftJ.P c))) := by
  have hb := Tile.Construction.Native.ClaimFactsS4.cellsK_box
      (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n) c hc
  have hk : ((Tile.Construction.Model.PayloadScale.r5C n -
      Tile.Construction.Model.PayloadScale.r5M n : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M n =
      Tile.Construction.Model.PayloadScale.r5C n := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    exact_mod_cast this
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  have hh : (0 : ℤ) ≤ hz n := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg n
  obtain ⟨x, y, z⟩ := c
  refine ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
      Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos] at hb ⊢ <;>
    unfold hz at hh <;> omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
        context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      Tile.Construction.Intake.Lane.lanePt
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  rfl

/-- The APEX rotation `rotP 2 s` on a flat offset is the lane turn `rotSide (opp s)`. -/
theorem rotP_flat (s : Fin 4) (a : Position 3) (ha : a 2 = 0) :
    ((Tile.Construction.Return.RetNativeJ.rotP 2 s a 0,
        Tile.Construction.Return.RetNativeJ.rotP 2 s a 1, Tile.Construction.Return.RetNativeJ.rotP 2
        s a 2 - 14) :
        Tile.Construction.Model.Scale.Pt) = rotSide (opp s) (a 0, a 1, -14) := by
  fin_cases s <;>
    simp [Tile.Construction.Return.RetNativeJ.rotP, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
      QuarterTurn.rotatePosition, opp, rotSide, ha]

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Progress.PreEntryDeep
section

set_option autoImplicit false

namespace Tile.Construction.Progress.PreEntryDeep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Seed.Interior

open Tile.Construction.Intake.ReceiverCube

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A deep lane point (`InLaneBox`, height `≥ 9`) of the context's own incoming
lane is `Deep`. -/
theorem lane_deep_place (context : ReceiverContext code) {C K : ℕ} {q : Position 3}
    (hb : Tile.Construction.Chain.RegionOwned.InLaneBox code.tiles.length C K q) (hy : 9 ≤ q 1) :
    Deep code.tiles.length (context.place q) := by
  intro f
  unfold ReceiverContext.place
  rw [Tile.Construction.Chain.RegionOwned.deep_home hb]
  unfold Tile.Construction.Intake.Lane.laneCell
  rw [Tile.Construction.Model.ServiceModel.centred_at]
  have := Tile.Construction.Chain.RegionOwned.deep_depth hb hy
      (Tile.Construction.Model.ServiceInstallLayout.incoming context.receiver
    context.side).2 f
  omega

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- Every native RET walk cell in the RET lane frame has chain height `≥ 9`. -/
theorem ret_walk_high (n : ℕ) (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    9 ≤ (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n))
        (Tile.Construction.Return.Generated.cellPos en.cell)) 1 := by
  have hc : en.cell ∈ cellsWA (Tile.Construction.Model.PayloadScale.r5M n + 1)
      (Tile.Construction.Model.Scale.heightR5 n) ++
      cellsWB (Tile.Construction.Model.Scale.heightR5 n) := by
    rw [← walk_cells]
    exact List.mem_map_of_mem (List.mem_append_left _ hen)
  have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds hc
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  push_cast at hb
  have c1 := Tile.Construction.Return.Generated.cellPos_one en.cell
  simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c1]
  omega

/-- Every C′/D′ cell in the RET lane frame has chain height `≥ 9`. -/
theorem cd_point_high (n : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK
        (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)) :
    9 ≤ (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n))
        (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
            (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M
            n))
          (Tile.Construction.Passes.Out.BtermLiftJ.P c))) 1 := by
  have hb := Tile.Construction.Native.ClaimFactsS4.cellsK_box
      (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n) c hc
  have hk : ((Tile.Construction.Model.PayloadScale.r5C n -
      Tile.Construction.Model.PayloadScale.r5M n : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M n =
      Tile.Construction.Model.PayloadScale.r5C n := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    exact_mod_cast this
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  have hh : (0 : ℤ) ≤ hz n := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg n
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
    Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos] at hb ⊢
  omega

/-- Every RET site is deep. -/
theorem ret_deep (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    Deep code.tiles.length
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.ret index)).1 := by
  show Deep _ ((context.retMoves hcode hseed).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.retMoves hcode hseed, m =
      (context.retMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.retMoves at hm
  simp only [schedR, mv, List.map_map, List.mem_map] at hm
  obtain ⟨en,hen,rfl⟩ := hm
  simp only [Function.comp_apply, Tile.Construction.Passes.Choice.mapMoveR, decodeEntry]
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq] at hen ⊢
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact lane_deep_place context (ret_walk_inBox _ en hen) (ret_walk_high _ en hen)

/-- Every CD site is deep. -/
theorem cd_deep (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    Deep code.tiles.length
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 := by
  show Deep _ ((context.cdMoves hcode hseed).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.cdMoves hcode hseed, m =
      (context.cdMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.cdMoves at hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hpos⟩ := Tile.Construction.Return.CdNativeJ.cdFull_cell he
  rw [hpos]
  simp only [ReceiverContext.cdWidth, ReceiverContext.C, ReceiverContext.M, receiverC_eq,
    receiverM_eq] at hc ⊢
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact lane_deep_place context (cd_point_inBox _ c hc) (cd_point_high _ c hc)

end Ret

end

end Tile.Construction.Progress.PreEntryDeep



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at rotP_flat)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- An APEX tile is the lane point `(a₀+32L+17, a₁+17h+56, -14)`. -/
theorem apex_lane (context : ReceiverContext code) (index : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.apex index)).1 =
      context.place ![Tile.Construction.Intake.TailConcrete.apexOff index 0 + 32 *
          Lz code.tiles.length + 17,
        Tile.Construction.Intake.TailConcrete.apexOff index 1 + 17 * hz code.tiles.length + 56,
            -14] := by
  show Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)) = _
  have hz0 : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  rw [Position.translate, add_comm, ← Position.translate, context_centre,
    translate_centre_eq_at, rotP_flat context.side _ hz0, place_eq_at]
  congr 2
  simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Labels.ForeignIntakeDisjoint
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingLegs

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The coarse complete-chronology bounds suffice for depth 130 once the
actual row is at height 16. This is symbolic affine geometry in four faces. -/
theorem lane_high_deep (n : Nat) (c : ReceiverContext code) (q : Position 3)
    (hx : -100≤q 0 ∧ q 0≤32*Tile.Construction.Chain.RetentionHome.Lz n+60)
    (hy : 16≤q 1 ∧ q 1≤17*Tile.Construction.Chain.RetentionHome.hz n+100) :
    Tile.Construction.Invariant.RootOwnership.DeepIn n
        (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
      (Tile.Construction.Intake.Lane.laneCell n
          (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) q) := by
  intro f
  unfold Tile.Construction.Intake.Lane.laneCell
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1,
      Tile.Construction.Model.ServiceModel.centred_at]
  change 130≤Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale n) f
    (Tile.Construction.Intake.Lane.lanePt n (Tile.Construction.Model.ServiceInstallLayout.opp
        c.side) q)
  obtain ⟨hH,hwidth,hL,hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  generalize hs : Tile.Construction.Model.ServiceInstallLayout.opp c.side = side
  fin_cases side <;> fin_cases f <;>
    simp only
        [Tile.Construction.Intake.Lane.lanePt,Tile.Construction.Model.ServiceInstallLayout.opp,
        Tile.Construction.Model.ServiceInstallLayout.rotSide,
      Tile.Construction.Model.ServiceInstallLayout.gX,
          Tile.Construction.Model.ServiceInstallLayout.gY,
          Tile.Construction.Native.RetentionNotch.depthOf] <;> omega

/-- A source PROBE row is already at chain-frame height at least 16. -/
theorem probe_high (S : System 3 String) (side : Fin 4) (C M : Nat) (ds : List Bool)
    (k : Nat) (pl : S.Placement)
    (hpl : pl ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS side C M ds k).passSchedule S
      Tile.Construction.Prefix.ProbeState.State.head (Tile.Construction.Probe.Word.probeWord
          (Tile.Construction.Probe.Word.rowWord ds k))) :
    16≤pl.position 1 := by
  have hp := List.mem_map_of_mem (f := fun pl => pl.position) hpl
  rw [Tile.Construction.Probe.TailSchedule.rowSchedule_positions S
      Tile.Construction.Probe.Instance.probeSystem] at hp
  obtain ⟨pn,hpn,heq⟩ := List.mem_map.mp hp
  have hk := List.mem_map_of_mem (f := Tile.Construction.Probe.ScheduleIdx.placementKey
      Tile.Construction.Probe.Instance.probeSystem) hpn
  rw [Tile.Construction.Probe.ScheduleIdx.probePass_bridge] at hk
  obtain ⟨e,he,hkey⟩ := List.mem_map.mp hk
  have hy := Tile.Construction.Intake.LaneExtra.probePassIdx_yz _ _ _ _ e he
  have h1 : e.1.2.1=pn.position 1 := congrArg (fun m => m.1.2.1) hkey
  have hpos := congrArg (fun p : Position 3 => p 1) heq
  simp only [Tile.Construction.Probe.ScheduleIdx.rowOffsetKey] at hy
  omega

/-- An actual reset is translated to a row at positive generation height. -/
theorem reset_high (S : System 3 String) (side : Fin 4) (C M : Nat) (ds : List Bool)
    (k : Nat) (pl : S.Placement)
    (hpl : pl ∈ Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS S
        (Tile.Construction.Probe.RowFrame.rowOffset C M ds k)
      side (Tile.Construction.Probe.RowFrame.rowParity k)
          (Tile.Construction.Probe.RowFrame.probeTail ds k).length) :
    16≤pl.position 1 := by
  have hp := List.mem_map_of_mem (f := fun pl => pl.position) hpl
  rw [Tile.Construction.Probe.TailSim.resetScheduleAtS_positions S
      Tile.Construction.Probe.Instance.probeSystem] at hp
  obtain ⟨pn,hpn,heq⟩ := List.mem_map.mp hp
  have hk := List.mem_map_of_mem (f := Tile.Construction.Probe.ScheduleIdx.placementKey
      Tile.Construction.Probe.Instance.probeSystem) hpn
  rw [Tile.Construction.Probe.ScheduleIdx.resetAt_bridge] at hk
  obtain ⟨e,he,hkey⟩ := List.mem_map.mp hk
  unfold Tile.Construction.Probe.ScheduleIdx.shiftEntries at he
  obtain ⟨inner,hinner,hshift⟩ := List.mem_map.mp he
  have hy := Tile.Construction.Intake.LaneExtra.resetIdx_yz _ _ inner hinner
  have h1 := congrArg (fun m => m.1.2.1) hkey
  rw [← hshift] at h1
  have hpos := congrArg (fun p : Position 3 => p 1) heq
  change (Tile.Construction.Probe.ScheduleIdx.addKey
      (Tile.Construction.Probe.ScheduleIdx.keyPos (Tile.Construction.Probe.RowFrame.rowOffset C M ds
      k)) inner.1).2.1 = pn.position 1 at h1
  rw [Tile.Construction.Probe.ScheduleIdx.rowOffsetKey_eq] at h1
  simp only [Tile.Construction.Probe.ScheduleIdx.addKey,
      Tile.Construction.Probe.ScheduleIdx.rowOffsetKey] at h1
  omega

/-- Every APEX script cell is deep in its receiver's own block. -/
theorem apex_deep (c : ReceiverContext code) (index : Fin 55) :
    Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex index)).1 := by
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane]
  have hoff := Tile.Construction.Native.ZoneTable.apexOff_bounds index
  obtain ⟨-, -,hL,hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  apply lane_high_deep <;>
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> omega

/-- Every actual PROBE script cell is deep in its receiver block. -/
theorem probe_deep (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length) :
    Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.probe row index)).1 := by
  show Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      ((context.probeMoves hcode hseed row).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.probeMoves hcode hseed row,
      m = (context.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < Tile.Construction.Probe.Word.val context.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, Tile.Construction.Intake.ReceiverCube.receiverHeight_eq] at h
    rw [context.probe_eq, Tile.Construction.Intake.ReceiverCube.receiverProbe_eq,
        Tile.Construction.Intake.TailRuns.val_seedProbe]
    exact h
  have hhigh := probe_high (simulator code hcode hseed) context.side context.C context.M
    context.fields.ds row.val pl hpl
  have hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) context.side
      context.C context.M context.fields.ds :=
    Tile.Construction.Intake.ReceiverCube.probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show context.C = Tile.Construction.Model.PayloadScale.r5C _ from
      Tile.Construction.Intake.ReceiverCube.receiverC_eq _,
    show context.M = Tile.Construction.Model.PayloadScale.r5M _ from
        Tile.Construction.Intake.ReceiverCube.receiverM_eq _, context.probe_eq,
    Tile.Construction.Intake.ReceiverCube.receiverProbe_eq] at hmem
  obtain ⟨hx,hy,hz⟩ := Tile.Construction.Intake.ReceiverCube.completeS_bounds _ _ _
      (List.mem_map_of_mem hmem)
  exact lane_high_deep code.tiles.length context pl.position hx ⟨hhigh,hy.2⟩

/-- Every actual RESET script cell is deep in its receiver block. -/
theorem reset_deep (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) :
    Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.reset row index)).1 := by
  show Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      ((context.resetMoves hcode hseed row).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.resetMoves hcode hseed row,
      m = (context.resetMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.resetMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow := row.isLt
  simp only
      [ReceiverContext.C, ReceiverContext.M, Tile.Construction.Intake.ReceiverCube.receiverC_eq,
      Tile.Construction.Intake.ReceiverCube.receiverM_eq, context.probe_eq,
    Tile.Construction.Intake.ReceiverCube.receiverProbe_eq] at hpl
  simp only [ReceiverContext.height, Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
      at hrow
  rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
  have hhigh := reset_high (simulator code hcode hseed) context.side
    (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)
    (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) row.val pl hpl
  have hmem := Tile.Construction.Intake.ReceiverCube.reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
  obtain ⟨hx,hy,hz⟩ := Tile.Construction.Intake.ReceiverCube.completeS_bounds _ _ _
      (List.mem_map_of_mem hmem)
  exact lane_high_deep code.tiles.length context pl.position hx ⟨hhigh,hy.2⟩

section ActualLane

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

omit materials

include materials

end ActualLane

end

end Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms apex_deep

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms probe_high

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms reset_high

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms probe_deep

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms reset_deep



end

-- source: Tile.Construction.Intake.DeliveryReceiverDisjoint
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryReceiverDisjoint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.Construction.Progress.FiniteEnvelope (InCube)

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

/-- Depth 130 relative to the receiver cube implies the strict depth-122
predicate used by the outgoing envelope. -/
theorem deep_of_deepIn (c : ReceiverContext code) (p : Position 3)
    (hc : InCube code c.receiver p)
    (hd : Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver) p) :
    Tile.Construction.Seed.Interior.Deep code.tiles.length p := by
  intro f
  rw [hc]
  have hh := hd f
  omega

/-- The only receiver roles outside the strict deep region are Q6 and CHAIN. -/
theorem receiver_deep_or_lane_proof (c : ReceiverContext code) (r : ReceiverRole hcode hseed c) :
    (∃ column index,r=.q6 column index) ∨ (∃ index,r=.chain index) ∨
      Tile.Construction.Seed.Interior.Deep code.tiles.length r.move.1 := by
  cases r with
  | q6 column index => exact Or.inl ⟨column,index,rfl⟩
  | chain index => exact Or.inr (Or.inl ⟨index,rfl⟩)
  | probe row index => exact Or.inr (Or.inr (deep_of_deepIn c _
      (Tile.Construction.Intake.ReceiverCube.receiverCube c (.probe row index))
          (probe_deep c row index)))
  | reset row index => exact Or.inr (Or.inr (deep_of_deepIn c _
      (Tile.Construction.Intake.ReceiverCube.receiverCube c (.reset row index))
          (reset_deep c row index)))
  | apex index => exact Or.inr (Or.inr (deep_of_deepIn c _
      (Tile.Construction.Intake.ReceiverCube.receiverCube c (.apex index)) (apex_deep c index)))
  | claim =>
    apply Or.inr; apply Or.inr
    apply deep_of_deepIn c _ (Tile.Construction.Intake.ReceiverCube.receiverCube c .claim)
    change Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
      (c.centre hcode hseed)
    rw [Tile.Construction.Intake.ReceiverCube.context_centre]
    exact Tile.Construction.Invariant.RootOwnership.centre_deepIn code.tiles.length _
  | ret index => exact Or.inr (Or.inr (Tile.Construction.Progress.PreEntryDeep.ret_deep c index))
  | cd index => exact Or.inr (Or.inr (Tile.Construction.Progress.PreEntryDeep.cd_deep c index))

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

end

end Tile.Construction.Intake.DeliveryReceiverDisjoint



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.DeliveryReceiverDisjoint in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Out.OutgoingLegs in
open Tile.Construction.Progress.FiniteEnvelope (InCube) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (c : ReceiverContext code) (r : ReceiverRole hcode hseed c),
    (∃ column index,r=.q6 column index) ∨ (∃ index,r=.chain index) ∨
      Tile.Construction.Seed.Interior.Deep code.tiles.length r.move.1 :=
  @Tile.Construction.Intake.DeliveryReceiverDisjoint.receiver_deep_or_lane_proof
end
