-- Prove2me | solution 1 for Tile.Construction.Seed.Delivery.delivery_of_seedCentre
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T15:21:19.515019+00:00
-- url     : https://prove2.me/submissions/b272a31b-e1a5-4a4c-9cef-56ae29ebf550

import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Definitions.hex_b0.hex_76.Def_Tile_Construction_Native_SelectClassifierInverse
import Theorems.hex_10.hex_c0.Thm_Tile_Construction_Intake_DesiredTakeContinuation_stock
import Theorems.hex_ad.hex_80.Thm_Tile_Construction_Seed_ReceiverAmbient_vacant
import Theorems.hex_59.hex_e2.Thm_Tile_Construction_Seed_DesiredReceiver_seedContextAndSpecifiedTake_of_seedCentre
import Theorems.hex_ab.hex_e5.Thm_Tile_Construction_Intake_Parents_intake_chain
import Theorems.hex_5f.hex_81.Thm_Tile_Construction_Intake_PreEntryScript_script_chain
import Theorems.hex_d2.hex_8c.Thm_Tile_Construction_Select_OwnClearance_station_ne_receiver
import Theorems.hex_4b.hex_d9.Thm_Tile_Construction_Intake_DesiredTakeContinuation_receiver_consistent
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube
import Definitions.hex_6a.hex_78.Def_Tile_Construction_Native_SeedGate_grp
import Definitions.hex_81.hex_28.Def_Tile_Construction_Select_RowGeom
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf
import Definitions.hex_ce.hex_46.Def_Tile_Construction_Tower_HseExtraction_grp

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

/-- A half-open source segment never repeats its starting waypoint. This is
needed at adjacent segment cuts, where closed endpoint boxes can intersect. -/
theorem axisSegment_ne_start (a b q : Pt) (hq : q ∈ axisSegment a b) : q ≠ a := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    intro heq
    exact (signedStep_bounds a.1 (b.1 - a.1) i hi).2.2 (congrArg Prod.fst heq)
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      intro heq
      exact (signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi).2.2
        (congrArg (fun q : Pt => q.2.1) heq)
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      intro heq
      exact (signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi).2.2
        (congrArg (fun q : Pt => q.2.2) heq)

theorem notMem_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs) {e : Pt}
    (h : PointOff e bs) : e ∉ L := by
  intro he
  obtain ⟨bx, hbx, hin⟩ := hc e he
  exact h bx hbx hin

end Tile.Geometry.Segments



end

-- source: Tile.Geometry.SegmentCorners
section

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- A cell of a half-open segment between two points of a region lies in the region. -/
theorem axisSegment_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {a b q : Pt}
    (ha : InReg x0 x1 y0 y1 z0 z1 a) (hb : InReg x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : InReg x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Segments.axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨le_trans (le_min a1 b1) h1, le_trans h2 (max_le a2 b2),
    le_trans (le_min a3 b3) h3, le_trans h4 (max_le a4 b4),
    le_trans (le_min a5 b5) h5, le_trans h6 (max_le a6 b6)⟩

theorem polyFrom_inReg {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (a : Pt) (cs : List Pt), InReg x0 x1 y0 y1 z0 z1 a →
      (∀ c ∈ cs, InReg x0 x1 y0 y1 z0 z1 c) → ∀ q ∈ polyFrom a cs, InReg x0 x1 y0 y1 z0 z1 q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact axisSegment_inReg ha hc hq
    · exact polyFrom_inReg c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A polyline lies in every region that holds its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  cases xs with
  | nil => simp [polyline] at hq
  | cons a rest =>
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h q List.mem_cons_self
    · exact polyFrom_inReg a rest (h a List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) q hq

end Tile.Geometry.SegmentCorners



end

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

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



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

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame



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

/-- Moving to the neighbour block in direction `f`. -/
theorem at_recv (n : ℕ) (b : Position 3) (f : Fin 4) (w : Pt) :
    at_ n b w = at_ n (b + vec (dirOf f)) (recv (Tile.Construction.Model.Scale.scaleR5 n) f w) := by
  funext k
  simp only [at_, scaleInt_eq, recv, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

end Tile.Construction.Chain.RetentionCommit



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

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

end Tile.Construction.Select.Select.BF3o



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

theorem BF1o.slots_eq : BF1o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF1o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2o.slots_eq : BF2o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF2o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3o.slots_eq : BF3o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF3o.data_eq).trans (Data.withTable_slots _ _ _)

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

open Tile.Geometry.Segments (axisSegment axisSegment_nodup axisSegment_inBox axisSegment_ne_start polyFrom)

/-- A one-cell eastward source run consists only of its new endpoint. -/
theorem unit_east_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x + 1, y, z)) :
    q = (x + 1, y, z) := by
  have hbox := axisSegment_inBox (x, y, z) (x + 1, y, z) q hq
  have hne := axisSegment_ne_start (x, y, z) (x + 1, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (by omega : x ≤ x + 1)] at hxlo
  rw [max_eq_right (by omega : x ≤ x + 1)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hx : q.1 = x + 1 := by
    by_cases hneq : q.1 = x + 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · change q.2.1 = y
    omega
  · change q.2.2 = z
    omega

/-- A one-cell westward source run consists only of its new endpoint. -/
theorem unit_west_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x - 1, y, z)) :
    q = (x - 1, y, z) := by
  have hbox := axisSegment_inBox (x, y, z) (x - 1, y, z) q hq
  have hne := axisSegment_ne_start (x, y, z) (x - 1, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (by omega : x - 1 ≤ x)] at hxlo
  rw [max_eq_left (by omega : x - 1 ≤ x)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hx : q.1 = x - 1 := by
    by_cases hneq : q.1 = x - 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · change q.2.1 = y
    omega
  · change q.2.2 = z
    omega

/-- A one-cell downward source run consists only of its new endpoint. -/
theorem unit_down_endpoint (x y z : Int) (q : Pt)
    (hq : q ∈ axisSegment (x, y, z) (x, y, z - 1)) :
    q = (x, y, z - 1) := by
  have hbox := axisSegment_inBox (x, y, z) (x, y, z - 1) q hq
  have hne := axisSegment_ne_start (x, y, z) (x, y, z - 1) q hq
  unfold Tile.Geometry.Segments.InBox at hbox
  rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  rw [min_eq_right (by omega : z - 1 ≤ z)] at hzlo
  rw [max_eq_left (by omega : z - 1 ≤ z)] at hzhi
  have hz : q.2.2 = z - 1 := by
    by_cases hneq : q.2.2 = z - 1
    · exact hneq
    have hs : q = (x, y, z) := by
      apply Prod.ext
      · omega
      · apply Prod.ext
        · change q.2.1 = y
          omega
        · change q.2.2 = z
          omega
    exact False.elim (hne hs)
  refine Prod.ext ?_ (Prod.ext ?_ hz)
  · change q.1 = x
    omega
  · change q.2.1 = y
    omega

/-- The last two ground levels remain strictly beyond the initial level. -/
theorem reader_ground_levels (b : Bool) :
    ∀ t : Int,
      min (if b then 2 else 0) (if b then 3 else -1) ≤ t →
      t ≤ max (if b then 2 else 0) (if b then 3 else -1) →
      t ≠ 1 := by
  cases b <;> simp <;> omega

/-- Concatenating individually simple, disjoint regions preserves simplicity. -/
theorem nodup_append_fresh {xs ys : List Pt}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hf : ∀ q ∈ xs, q ∉ ys) :
    (xs ++ ys).Nodup := by
  apply List.Nodup.append hx hy
  apply List.disjoint_left.mpr
  intro q hq hr
  exact hf q hq hr

/-- The original reader corners yield a simple path, using fresh
coordinate lanes instead of pairwise source-edge certificates. -/
theorem reader_corners_nodup (b : Bool) :
    (polyline (readerCorners b)).Nodup := by
  let c : Int := if b then 2 else 0
  let y : Int := if b then 3 else -1
  let entrance : List Pt :=
    (-1, 1, 1) :: axisSegment (-1, 1, 1) (1, 1, 1)
  let descent : List Pt :=
    axisSegment (1, 1, 1) (1, 1, 0)
  let outer_lane : List Pt :=
    axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)
  let inner_lane : List Pt :=
    axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)
  let last_lane : List Pt :=
    axisSegment (1, y, 0) (0, y, 0)

  have hshape :
      polyline (readerCorners b) =
        entrance ++ (descent ++
          (outer_lane ++ (inner_lane ++ last_lane))) := by
    dsimp only [entrance, descent, outer_lane, inner_lane, last_lane, c, y]
    simp only [readerCorners, polyline, polyFrom,
      List.cons_append, List.append_assoc, List.append_nil]

  have hlevels : ∀ t : Int, min c y ≤ t → t ≤ max c y → t ≠ 1 := by
    simpa only [c, y] using reader_ground_levels b

  have hentrance : entrance.Nodup := by
    change ((-1, 1, 1) ::
      axisSegment (-1, 1, 1) (1, 1, 1)).Nodup
    apply List.nodup_cons.mpr
    constructor
    · intro h
      exact (axisSegment_ne_start _ _ _ h) rfl
    · exact axisSegment_nodup _ _

  have hdescent : descent.Nodup := axisSegment_nodup _ _

  have houter : outer_lane.Nodup := by
    change (axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    have heq := unit_east_endpoint 1 1 0 q hleft
    exact (axisSegment_ne_start _ _ _ hright) heq

  have hinner : inner_lane.Nodup := by
    change (axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    have heq := unit_west_endpoint 2 c 0 q hleft
    exact (axisSegment_ne_start _ _ _ hright) heq

  have hlast : last_lane.Nodup := axisSegment_nodup _ _

  have entrance_height : ∀ q ∈ entrance, q.2.2 = 1 := by
    intro q hq
    change q ∈ ((-1, 1, 1) ::
      axisSegment (-1, 1, 1) (1, 1, 1)) at hq
    rcases List.mem_cons.mp hq with hq | hq
    · rw [hq]
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨_, _, _, _, hzlo, hzhi⟩
      simp only [min_self, max_self] at hzlo hzhi
      omega

  have descent_point : ∀ q ∈ descent, q = (1, 1, 0) := by
    intro q hq
    exact unit_down_endpoint 1 1 1 q hq

  have outer_region :
      ∀ q ∈ outer_lane, q.1 = 2 ∧ q.2.2 = 0 := by
    intro q hq
    change q ∈ (axisSegment (1, 1, 0) (2, 1, 0) ++
      axisSegment (2, 1, 0) (2, c, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · have heq := unit_east_endpoint 1 1 0 q hq
      rw [heq]
      exact ⟨rfl, rfl⟩
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨hxlo, hxhi, _, _, hzlo, hzhi⟩
      simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
      exact ⟨by omega, by omega⟩

  have inner_region :
      ∀ q ∈ inner_lane,
        q.1 = 1 ∧ q.2.2 = 0 ∧ q.2.1 ≠ 1 := by
    intro q hq
    change q ∈ (axisSegment (2, c, 0) (1, c, 0) ++
      axisSegment (1, c, 0) (1, y, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · have heq := unit_west_endpoint 2 c 0 q hq
      rw [heq]
      have hc : c ≠ 1 := by
        dsimp [c]
        cases b <;> omega
      exact ⟨rfl, rfl, hc⟩
    · have hbox := axisSegment_inBox _ _ q hq
      unfold Tile.Geometry.Segments.InBox at hbox
      rcases hbox with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
      simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
      exact ⟨by omega, by omega, hlevels q.2.1 hylo hyhi⟩

  have last_region :
      ∀ q ∈ last_lane, q.1 = 0 ∧ q.2.2 = 0 := by
    intro q hq
    have heq := unit_west_endpoint 1 y 0 q hq
    rw [heq]
    exact ⟨rfl, rfl⟩

  have hinner_last : (inner_lane ++ last_lane).Nodup := by
    apply nodup_append_fresh hinner hlast
    intro q hq hlastq
    have hx := (inner_region q hq).1
    have hx' := (last_region q hlastq).1
    omega

  have houter_rest :
      (outer_lane ++ (inner_lane ++ last_lane)).Nodup := by
    apply nodup_append_fresh houter hinner_last
    intro q hq htail
    have hx := (outer_region q hq).1
    rcases List.mem_append.mp htail with hi | hf
    · have hx' := (inner_region q hi).1
      omega
    · have hx' := (last_region q hf).1
      omega

  have hdescent_rest :
      (descent ++ (outer_lane ++ (inner_lane ++ last_lane))).Nodup := by
    apply nodup_append_fresh hdescent houter_rest
    intro q hq htail
    have heq := descent_point q hq
    rcases List.mem_append.mp htail with ho | ht
    · have hx := (outer_region q ho).1
      rw [heq] at hx
      omega
    · rcases List.mem_append.mp ht with hi | hf
      · have hy := (inner_region q hi).2.2
        have hqy : q.2.1 = 1 := by simpa [heq]
        exact hy hqy
      · have hx := (last_region q hf).1
        rw [heq] at hx
        omega

  have hfull :
      (entrance ++ (descent ++
        (outer_lane ++ (inner_lane ++ last_lane)))).Nodup := by
    apply nodup_append_fresh hentrance hdescent_rest
    intro q hq htail
    have hz := entrance_height q hq
    rcases List.mem_append.mp htail with hd | ht
    · have heq := descent_point q hd
      simp [heq] at hz
    · rcases List.mem_append.mp ht with ho | ht'
      · have hz' := (outer_region q ho).2
        omega
      · rcases List.mem_append.mp ht' with hi | hf
        · have hz' := (inner_region q hi).2.1
          omega
        · have hz' := (last_region q hf).2
          omega

  rw [hshape]
  exact hfull

/-- A positive x run has the strict half-open lower x boundary. -/
theorem guide_east_bounds (a b y z : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (a, y, z) (b, y, z)) :
    a < q.1 ∧ q.1 ≤ b ∧ q.2.1 = y ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (a, y, z) (b, y, z) q hq
  have hn := axisSegment_ne_start (a, y, z) (b, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hxlo
  rw [max_eq_right (le_of_lt hab)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hxne : q.1 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · exact he
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · change q.2.2 = z
        omega
  exact ⟨by omega, hxhi, by omega, by omega⟩

/-- A negative x run has the strict half-open upper x boundary. -/
theorem guide_west_bounds (a b y z : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (b, y, z) (a, y, z)) :
    a ≤ q.1 ∧ q.1 < b ∧ q.2.1 = y ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (b, y, z) (a, y, z) q hq
  have hn := axisSegment_ne_start (b, y, z) (a, y, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hxlo
  rw [max_eq_left (le_of_lt hab)] at hxhi
  simp only [min_self, max_self] at hylo hyhi hzlo hzhi
  have hxne : q.1 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · exact he
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · change q.2.2 = z
        omega
  exact ⟨hxlo, by omega, by omega, by omega⟩

/-- A positive y run has the strict half-open lower y boundary. -/
theorem guide_north_bounds (x z a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, a, z) (x, b, z)) :
    a < q.2.1 ∧ q.2.1 ≤ b ∧ q.1 = x ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (x, a, z) (x, b, z) q hq
  have hn := axisSegment_ne_start (x, a, z) (x, b, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hylo
  rw [max_eq_right (le_of_lt hab)] at hyhi
  simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
  have hyne : q.2.1 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · exact he
      · change q.2.2 = z
        omega
  exact ⟨by omega, hyhi, by omega, by omega⟩

/-- A negative y run has the strict half-open upper y boundary. -/
theorem guide_south_bounds (x z a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, b, z) (x, a, z)) :
    a ≤ q.2.1 ∧ q.2.1 < b ∧ q.1 = x ∧ q.2.2 = z := by
  have hb := axisSegment_inBox (x, b, z) (x, a, z) q hq
  have hn := axisSegment_ne_start (x, b, z) (x, a, z) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hylo
  rw [max_eq_left (le_of_lt hab)] at hyhi
  simp only [min_self, max_self] at hxlo hxhi hzlo hzhi
  have hyne : q.2.1 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · exact he
      · change q.2.2 = z
        omega
  exact ⟨hylo, by omega, by omega, by omega⟩

/-- A positive z run has the strict half-open lower z boundary. -/
theorem guide_up_bounds (x y a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, y, a) (x, y, b)) :
    a < q.2.2 ∧ q.2.2 ≤ b ∧ q.1 = x ∧ q.2.1 = y := by
  have hb := axisSegment_inBox (x, y, a) (x, y, b) q hq
  have hn := axisSegment_ne_start (x, y, a) (x, y, b) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_left (le_of_lt hab)] at hzlo
  rw [max_eq_right (le_of_lt hab)] at hzhi
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  have hzne : q.2.2 ≠ a := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · exact he
  exact ⟨by omega, hzhi, by omega, by omega⟩

/-- A negative z run has the strict half-open upper z boundary. -/
theorem guide_down_bounds (x y a b : Int) (hab : a < b)
    (q : Pt) (hq : q ∈ axisSegment (x, y, b) (x, y, a)) :
    a ≤ q.2.2 ∧ q.2.2 < b ∧ q.1 = x ∧ q.2.1 = y := by
  have hb := axisSegment_inBox (x, y, b) (x, y, a) q hq
  have hn := axisSegment_ne_start (x, y, b) (x, y, a) q hq
  unfold Tile.Geometry.Segments.InBox at hb
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi, hzlo, hzhi⟩
  rw [min_eq_right (le_of_lt hab)] at hzlo
  rw [max_eq_left (le_of_lt hab)] at hzhi
  simp only [min_self, max_self] at hxlo hxhi hylo hyhi
  have hzne : q.2.2 ≠ b := by
    intro he
    apply hn
    apply Prod.ext
    · change q.1 = x
      omega
    · apply Prod.ext
      · change q.2.1 = y
        omega
      · exact he
  exact ⟨hzlo, by omega, by omega, by omega⟩

/-- Guide-only HALF-OPEN source path. Its start is not prepended. -/
theorem guide_phase_nodup (start_x : Int) (hstart : start_x < 12) :
    (polyFrom (start_x, 1, 0) guideCorners).Nodup := by
  let ingress : List Pt :=
    axisSegment (start_x, 1, 0) (12, 1, 0) ++
    axisSegment (12, 1, 0) (12, 6, 0)
  let rise : List Pt :=
    axisSegment (12, 6, 0) (12, 6, 7) ++
    axisSegment (12, 6, 7) (31, 6, 7)
  let elbow : List Pt :=
    axisSegment (31, 6, 7) (31, 9, 7) ++
    (axisSegment (31, 9, 7) (31, 9, 6) ++
     axisSegment (31, 9, 6) (31, 7, 6))
  let west : List Pt := axisSegment (31, 7, 6) (26, 7, 6)
  let drop : List Pt := axisSegment (26, 7, 6) (26, 7, 0)
  let backtrack : List Pt := axisSegment (26, 7, 0) (26, 1, 0)
  let exit_rail : List Pt := axisSegment (26, 1, 0) (31, 1, 0)

  have hshape :
      polyFrom (start_x, 1, 0) guideCorners =
        ingress ++ (rise ++
          (elbow ++ (west ++ (drop ++ (backtrack ++ exit_rail))))) := by
    dsimp only [ingress, rise, elbow, west, drop, backtrack, exit_rail]
    simp only [guideCorners, polyFrom, List.cons_append,
      List.append_assoc, List.append_nil]

  -- Corridor facts, derived directly from source half-open run bounds.
  have ingress_region : ∀ q ∈ ingress,
      q.1 ≤ 12 ∧ q.2.1 ≤ 6 ∧ q.2.2 = 0 := by
    intro q hq
    change q ∈ (axisSegment (start_x, 1, 0) (12, 1, 0) ++
      axisSegment (12, 1, 0) (12, 6, 0)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨_, hx, hy, hz⟩ :=
        guide_east_bounds start_x 12 1 0 hstart q hq
      exact ⟨hx, by omega, hz⟩
    · obtain ⟨_, hy, hx, hz⟩ :=
        guide_north_bounds 12 0 1 6 (by omega) q hq
      exact ⟨by omega, hy, hz⟩

  have rise_region : ∀ q ∈ rise,
      q.2.1 = 6 ∧ 1 ≤ q.2.2 := by
    intro q hq
    change q ∈ (axisSegment (12, 6, 0) (12, 6, 7) ++
      axisSegment (12, 6, 7) (31, 6, 7)) at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨hz, _, _, hy⟩ :=
        guide_up_bounds 12 6 0 7 (by omega) q hq
      exact ⟨hy, by omega⟩
    · obtain ⟨_, _, hy, hz⟩ :=
        guide_east_bounds 12 31 6 7 (by omega) q hq
      exact ⟨hy, by omega⟩

  have elbow_region : ∀ q ∈ elbow,
      q.1 = 31 ∧ 7 ≤ q.2.1 ∧ 6 ≤ q.2.2 := by
    intro q hq
    change q ∈ (axisSegment (31, 6, 7) (31, 9, 7) ++
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6))) at hq
    rcases List.mem_append.mp hq with hq | htail
    · obtain ⟨hy, _, hx, hz⟩ :=
        guide_north_bounds 31 7 6 9 (by omega) q hq
      exact ⟨hx, by omega, by omega⟩
    · rcases List.mem_append.mp htail with hdown | hsouth
      · obtain ⟨hz, _, hx, hy⟩ :=
          guide_down_bounds 31 9 6 7 (by omega) q hdown
        exact ⟨hx, by omega, hz⟩
      · obtain ⟨hy, _, hx, hz⟩ :=
          guide_south_bounds 31 6 7 9 (by omega) q hsouth
        exact ⟨hx, hy, by omega⟩

  have west_region : ∀ q ∈ west,
      q.1 ≤ 30 ∧ q.2.1 = 7 ∧ q.2.2 = 6 := by
    intro q hq
    have h := guide_west_bounds 26 31 7 6 (by omega) q hq
    exact ⟨by omega, h.2.2.1, h.2.2.2⟩

  have drop_region : ∀ q ∈ drop,
      q.1 = 26 ∧ q.2.1 = 7 ∧ q.2.2 ≤ 5 := by
    intro q hq
    obtain ⟨_, hz, hx, hy⟩ :=
      guide_down_bounds 26 7 0 6 (by omega) q hq
    exact ⟨hx, hy, by omega⟩

  have backtrack_region : ∀ q ∈ backtrack,
      q.1 = 26 ∧ q.2.2 = 0 ∧ q.2.1 ≤ 6 := by
    intro q hq
    obtain ⟨_, hy, hx, hz⟩ :=
      guide_south_bounds 26 0 1 7 (by omega) q hq
    exact ⟨hx, hz, by omega⟩

  have exit_region : ∀ q ∈ exit_rail,
      27 ≤ q.1 ∧ q.2.1 = 1 ∧ q.2.2 = 0 := by
    intro q hq
    obtain ⟨hx, _, hy, hz⟩ :=
      guide_east_bounds 26 31 1 0 (by omega) q hq
    exact ⟨by omega, hy, hz⟩

  -- Internal freshness at the source joins of the multi-run corridors.
  have ingress_nodup : ingress.Nodup := by
    change (axisSegment (start_x, 1, 0) (12, 1, 0) ++
      axisSegment (12, 1, 0) (12, 6, 0)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, hy, _⟩ :=
      guide_east_bounds start_x 12 1 0 hstart q hleft
    obtain ⟨hygt, _, _, _⟩ :=
      guide_north_bounds 12 0 1 6 (by omega) q hright
    omega

  have rise_nodup : rise.Nodup := by
    change (axisSegment (12, 6, 0) (12, 6, 7) ++
      axisSegment (12, 6, 7) (31, 6, 7)).Nodup
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, hx, _⟩ :=
      guide_up_bounds 12 6 0 7 (by omega) q hleft
    obtain ⟨hxgt, _, _, _⟩ :=
      guide_east_bounds 12 31 6 7 (by omega) q hright
    omega

  have elbow_tail_nodup :
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6)).Nodup := by
    apply List.Nodup.append (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    apply List.disjoint_left.mpr
    intro q hleft hright
    obtain ⟨_, _, _, hy⟩ :=
      guide_down_bounds 31 9 6 7 (by omega) q hleft
    obtain ⟨_, hylt, _, _⟩ :=
      guide_south_bounds 31 6 7 9 (by omega) q hright
    omega

  have elbow_nodup : elbow.Nodup := by
    change (axisSegment (31, 6, 7) (31, 9, 7) ++
      (axisSegment (31, 9, 7) (31, 9, 6) ++
       axisSegment (31, 9, 6) (31, 7, 6))).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) elbow_tail_nodup
    intro q hleft htail
    obtain ⟨_, _, _, hz⟩ :=
      guide_north_bounds 31 7 6 9 (by omega) q hleft
    rcases List.mem_append.mp htail with hdown | hsouth
    · have h := guide_down_bounds 31 9 6 7 (by omega) q hdown
      omega
    · have h := guide_south_bounds 31 6 7 9 (by omega) q hsouth
      omega

  have west_nodup : west.Nodup := axisSegment_nodup _ _
  have drop_nodup : drop.Nodup := axisSegment_nodup _ _
  have backtrack_nodup : backtrack.Nodup := axisSegment_nodup _ _
  have exit_nodup : exit_rail.Nodup := axisSegment_nodup _ _

  -- Concatenation of the coordinate corridors preserves simplicity.
  have backtrack_exit_nodup : (backtrack ++ exit_rail).Nodup := by
    apply nodup_append_fresh backtrack_nodup exit_nodup
    intro q hback hexit
    have hx := (backtrack_region q hback).1
    have hx' := (exit_region q hexit).1
    omega

  have drop_tail_nodup :
      (drop ++ (backtrack ++ exit_rail)).Nodup := by
    apply nodup_append_fresh drop_nodup backtrack_exit_nodup
    intro q hdrop htail
    have h := drop_region q hdrop
    rcases List.mem_append.mp htail with hback | hexit
    · have hy := (backtrack_region q hback).2.2
      omega
    · have hx := (exit_region q hexit).1
      omega

  have west_tail_nodup :
      (west ++ (drop ++ (backtrack ++ exit_rail))).Nodup := by
    apply nodup_append_fresh west_nodup drop_tail_nodup
    intro q hwest htail
    have hz := (west_region q hwest).2.2
    rcases List.mem_append.mp htail with hdrop | htail
    · have hz' := (drop_region q hdrop).2.2
      omega
    · rcases List.mem_append.mp htail with hback | hexit
      · have hz' := (backtrack_region q hback).2.1
        omega
      · have hz' := (exit_region q hexit).2.2
        omega

  have elbow_tail_all_nodup :
      (elbow ++ (west ++ (drop ++ (backtrack ++ exit_rail)))).Nodup := by
    apply nodup_append_fresh elbow_nodup west_tail_nodup
    intro q helbow htail
    have he := elbow_region q helbow
    rcases List.mem_append.mp htail with hwest | htail
    · have hx := (west_region q hwest).1
      omega
    · rcases List.mem_append.mp htail with hdrop | htail
      · have hx := (drop_region q hdrop).1
        omega
      · rcases List.mem_append.mp htail with hback | hexit
        · have hx := (backtrack_region q hback).1
          omega
        · have hz := (exit_region q hexit).2.2
          omega

  have rise_tail_nodup :
      (rise ++ (elbow ++
        (west ++ (drop ++ (backtrack ++ exit_rail))))).Nodup := by
    apply nodup_append_fresh rise_nodup elbow_tail_all_nodup
    intro q hrise htail
    have hr := rise_region q hrise
    rcases List.mem_append.mp htail with helbow | htail
    · have hy := (elbow_region q helbow).2.1
      omega
    · rcases List.mem_append.mp htail with hwest | htail
      · have hy := (west_region q hwest).2.1
        omega
      · rcases List.mem_append.mp htail with hdrop | htail
        · have hy := (drop_region q hdrop).2.1
          omega
        · rcases List.mem_append.mp htail with hback | hexit
          · have hz := (backtrack_region q hback).2.1
            omega
          · have hz := (exit_region q hexit).2.2
            omega

  have full_nodup :
      (ingress ++ (rise ++ (elbow ++
        (west ++ (drop ++ (backtrack ++ exit_rail)))))).Nodup := by
    apply nodup_append_fresh ingress_nodup rise_tail_nodup
    intro q hingress htail
    have hi := ingress_region q hingress
    rcases List.mem_append.mp htail with hrise | htail
    · have hz := (rise_region q hrise).2
      omega
    · rcases List.mem_append.mp htail with helbow | htail
      · have hz := (elbow_region q helbow).2.2
        omega
      · rcases List.mem_append.mp htail with hwest | htail
        · have hz := (west_region q hwest).2.2
          omega
        · rcases List.mem_append.mp htail with hdrop | htail
          · have hx := (drop_region q hdrop).1
            omega
          · rcases List.mem_append.mp htail with hback | hexit
            · have hx := (backtrack_region q hback).1
              omega
            · have hx := (exit_region q hexit).1
              omega

  rw [hshape]
  exact full_nodup

/-- CBP guide at the actual store endpoint, for both source parities. -/
theorem guide_phase_nodup_station (odd : Bool) :
    (polyFrom ((if odd then 5 else 3), 1, 0) guideCorners).Nodup := by
  apply guide_phase_nodup
  cases odd <;> omega

theorem axis_segment_self (x y z : Int) :
    axisSegment (x, y, z) (x, y, z) = [] := by
  simp [axisSegment]

theorem even_store_phase (b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0) (storeCorners false b bp)).Nodup ∧
    ∀ q : Pt,
      q ∈ polyFrom (0, if b then 3 else -1, 0) (storeCorners false b bp) →
      q.1 ≤ 3 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  have hyh : y < h := by
    dsimp [y, h]
    cases b <;> cases bp <;> omega
  have hh : 17 ≤ h ∧ h ≤ 19 := by
    dsimp [h]
    cases bp <;> omega

  -- The five ordered source ducts; the optional h-to-19 run is empty for h=19.
  let inlet : List Pt :=
    axisSegment (0, y, 0) (0, y, 2) ++
    axisSegment (0, y, 2) (0, h, 2)
  let high : List Pt :=
    axisSegment (0, h, 2) (2, h, 2) ++
    axisSegment (2, h, 2) (2, h, 0)
  let ground : List Pt :=
    axisSegment (2, h, 0) (3, h, 0) ++
    axisSegment (3, h, 0) (3, 19, 0)
  let rise : List Pt := axisSegment (3, 19, 0) (3, 19, 3)
  let finish : List Pt :=
    axisSegment (3, 19, 3) (3, 1, 3) ++
    axisSegment (3, 1, 3) (3, 1, 0)

  have source_eq :
      polyFrom (0, y, 0) (storeCorners false b bp) =
        inlet ++ high ++ ground ++ rise ++ finish := by
    cases bp <;>
      simp [storeCorners, polyFrom, inlet, high, ground,
        rise, finish, y, h, List.append_assoc, axis_segment_self]

  have ground_north (q : Pt)
      (hq : q ∈ axisSegment (3, h, 0) (3, 19, 0)) :
      h < q.2.1 ∧ q.2.1 ≤ 19 ∧ q.1 = 3 ∧ q.2.2 = 0 := by
    by_cases hlt : h < 19
    · exact guide_north_bounds 3 0 h 19 hlt q hq
    · have heq : h = 19 := by omega
      rw [heq] at hq
      simp [axis_segment_self] at hq

  have inlet_region (q : Pt) (hq : q ∈ inlet) :
      q.1 = 0 ∧
      ((q.2.2 = 1 ∧ q.2.1 = y) ∨
       (q.2.2 = 2 ∧ y ≤ q.2.1 ∧ q.2.1 ≤ h)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (0, y, 0) (0, y, 2) ++
      axisSegment (0, y, 2) (0, h, 2) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have hbound := guide_up_bounds 0 y 0 2 (by omega) (x, t, z) ha
      change 0 < z ∧ z ≤ 2 ∧ x = 0 ∧ t = y at hbound
      change x = 0 ∧ ((z = 1 ∧ t = y) ∨
        (z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega
    · have hbound := guide_north_bounds 0 2 y h hyh (x, t, z) hb
      change y < t ∧ t ≤ h ∧ x = 0 ∧ z = 2 at hbound
      change x = 0 ∧ ((z = 1 ∧ t = y) ∨
        (z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega

  have high_region (q : Pt) (hq : q ∈ high) :
      (1 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2.1 = h ∧ q.2.2 = 2) ∨
      (q.1 = 2 ∧ q.2.1 = h ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (0, h, 2) (2, h, 2) ++
      axisSegment (2, h, 2) (2, h, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have hbound := guide_east_bounds 0 2 h 2 (by omega) (x, t, z) ha
      change 0 < x ∧ x ≤ 2 ∧ t = h ∧ z = 2 at hbound
      change (1 ≤ x ∧ x ≤ 2 ∧ t = h ∧ z = 2) ∨
        (x = 2 ∧ t = h ∧ 0 ≤ z ∧ z ≤ 1)
      omega
    · have hbound := guide_down_bounds 2 h 0 2 (by omega) (x, t, z) hb
      change 0 ≤ z ∧ z < 2 ∧ x = 2 ∧ t = h at hbound
      change (1 ≤ x ∧ x ≤ 2 ∧ t = h ∧ z = 2) ∨
        (x = 2 ∧ t = h ∧ 0 ≤ z ∧ z ≤ 1)
      omega

  have ground_region (q : Pt) (hq : q ∈ ground) :
      q.1 = 3 ∧ h ≤ q.2.1 ∧ q.2.1 ≤ 19 ∧ q.2.2 = 0 := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (2, h, 0) (3, h, 0) ++
      axisSegment (3, h, 0) (3, 19, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := unit_east_endpoint 2 h 0 (x, t, z) ha
      simp only [Prod.mk.injEq] at he
      change x = 3 ∧ h ≤ t ∧ t ≤ 19 ∧ z = 0
      omega
    · have he := ground_north (x, t, z) hb
      change h < t ∧ t ≤ 19 ∧ x = 3 ∧ z = 0 at he
      change x = 3 ∧ h ≤ t ∧ t ≤ 19 ∧ z = 0
      omega

  have rise_region (q : Pt) (hq : q ∈ rise) :
      q.1 = 3 ∧ q.2.1 = 19 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ 3 := by
    rcases q with ⟨x, t, z⟩
    have hb := guide_up_bounds 3 19 0 3 (by omega) (x, t, z) hq
    change 0 < z ∧ z ≤ 3 ∧ x = 3 ∧ t = 19 at hb
    change x = 3 ∧ t = 19 ∧ 1 ≤ z ∧ z ≤ 3
    omega

  have finish_region (q : Pt) (hq : q ∈ finish) :
      q.1 = 3 ∧
      ((q.2.2 = 3 ∧ 1 ≤ q.2.1 ∧ q.2.1 < 19) ∨
       (q.2.1 = 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 2)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (3, 19, 3) (3, 1, 3) ++
      axisSegment (3, 1, 3) (3, 1, 0) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := guide_south_bounds 3 3 1 19 (by omega) (x, t, z) ha
      change 1 ≤ t ∧ t < 19 ∧ x = 3 ∧ z = 3 at he
      change x = 3 ∧ ((z = 3 ∧ 1 ≤ t ∧ t < 19) ∨
        (t = 1 ∧ 0 ≤ z ∧ z ≤ 2))
      omega
    · have he := guide_down_bounds 3 1 0 3 (by omega) (x, t, z) hb
      change 0 ≤ z ∧ z < 3 ∧ x = 3 ∧ t = 1 at he
      change x = 3 ∧ ((z = 3 ∧ 1 ≤ t ∧ t < 19) ∨
        (t = 1 ∧ 0 ≤ z ∧ z ≤ 2))
      omega

  -- Each phase itself is simple; shared waypoints are excluded at the
  -- starts of later half-open segments.
  have inlet_nodup : inlet.Nodup := by
    change (axisSegment (0, y, 0) (0, y, 2) ++
      axisSegment (0, y, 2) (0, h, 2)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hleft := guide_up_bounds 0 y 0 2 (by omega) (x, t, z) ha
    have hright := guide_north_bounds 0 2 y h hyh (x, t, z) hb
    change 0 < z ∧ z ≤ 2 ∧ x = 0 ∧ t = y at hleft
    change y < t ∧ t ≤ h ∧ x = 0 ∧ z = 2 at hright
    omega

  have high_nodup : high.Nodup := by
    change (axisSegment (0, h, 2) (2, h, 2) ++
      axisSegment (2, h, 2) (2, h, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hleft := guide_east_bounds 0 2 h 2 (by omega) (x, t, z) ha
    have hright := guide_down_bounds 2 h 0 2 (by omega) (x, t, z) hb
    change 0 < x ∧ x ≤ 2 ∧ t = h ∧ z = 2 at hleft
    change 0 ≤ z ∧ z < 2 ∧ x = 2 ∧ t = h at hright
    omega

  have ground_nodup : ground.Nodup := by
    change (axisSegment (2, h, 0) (3, h, 0) ++
      axisSegment (3, h, 0) (3, 19, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have he := unit_east_endpoint 2 h 0 (x, t, z) ha
    simp only [Prod.mk.injEq] at he
    have hn := ground_north (x, t, z) hb
    change h < t ∧ t ≤ 19 ∧ x = 3 ∧ z = 0 at hn
    omega

  have rise_nodup : rise.Nodup := axisSegment_nodup _ _

  have finish_nodup : finish.Nodup := by
    change (axisSegment (3, 19, 3) (3, 1, 3) ++
      axisSegment (3, 1, 3) (3, 1, 0)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q ha hb
    rcases q with ⟨x, t, z⟩
    have hs := guide_south_bounds 3 3 1 19 (by omega) (x, t, z) ha
    have hd := guide_down_bounds 3 1 0 3 (by omega) (x, t, z) hb
    change 1 ≤ t ∧ t < 19 ∧ x = 3 ∧ z = 3 at hs
    change 0 ≤ z ∧ z < 3 ∧ x = 3 ∧ t = 1 at hd
    omega

  -- The coordinate regions remain disjoint under concatenation.
  have inlet_high_nodup : (inlet ++ high).Nodup := by
    apply nodup_append_fresh inlet_nodup high_nodup
    intro q hi hh'
    have ha := inlet_region q hi
    have hb := high_region q hh'
    omega

  have inlet_high_ground_nodup : ((inlet ++ high) ++ ground).Nodup := by
    apply nodup_append_fresh inlet_high_nodup ground_nodup
    intro q hprefix hg
    have hc := ground_region q hg
    rcases List.mem_append.mp hprefix with hi | hh'
    · have ha := inlet_region q hi
      omega
    · have ha := high_region q hh'
      omega

  have inlet_high_ground_rise_nodup :
      (((inlet ++ high) ++ ground) ++ rise).Nodup := by
    apply nodup_append_fresh inlet_high_ground_nodup rise_nodup
    intro q hprefix hr
    have hc := rise_region q hr
    rcases List.mem_append.mp hprefix with hprefix | hg
    · rcases List.mem_append.mp hprefix with hi | hh'
      · have ha := inlet_region q hi
        omega
      · have ha := high_region q hh'
        omega
    · have ha := ground_region q hg
      omega

  have all_nodup :
      ((((inlet ++ high) ++ ground) ++ rise) ++ finish).Nodup := by
    apply nodup_append_fresh inlet_high_ground_rise_nodup finish_nodup
    intro q hprefix hf
    have hc := finish_region q hf
    rcases List.mem_append.mp hprefix with hprefix | hr
    · rcases List.mem_append.mp hprefix with hprefix | hg
      · rcases List.mem_append.mp hprefix with hi | hh'
        · have ha := inlet_region q hi
          omega
        · have ha := high_region q hh'
          omega
      · have ha := ground_region q hg
        omega
    · have ha := rise_region q hr
      omega

  constructor
  · change (polyFrom (0, y, 0) (storeCorners false b bp)).Nodup
    rw [source_eq]
    simpa only [List.append_assoc] using all_nodup
  · intro q hq
    change q ∈ polyFrom (0, y, 0) (storeCorners false b bp) at hq
    rw [source_eq] at hq
    change q.1 ≤ 3 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = y) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1))
    have hq_normal : q ∈ (inlet ++ (high ++ (ground ++ (rise ++ finish)))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hi | hrest
    · have ha := inlet_region q hi
      omega
    · rcases List.mem_append.mp hrest with hh' | hrest
      · have ha := high_region q hh'
        omega
      · rcases List.mem_append.mp hrest with hg | hrest
        · have ha := ground_region q hg
          omega
        · rcases List.mem_append.mp hrest with hr | hf
          · have ha := rise_region q hr
            omega
          · have ha := finish_region q hf
            omega

theorem odd_store_phase (b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0) (storeCorners true b bp)).Nodup ∧
    ∀ q : Pt,
      q ∈ polyFrom (0, if b then 3 else -1, 0) (storeCorners true b bp) →
      q.1 ≤ 5 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  have hyh : y < h := by
    dsimp [y, h]
    cases b <;> cases bp <;> omega
  have hh : 17 ≤ h ∧ h < 20 := by
    dsimp [h]
    cases bp <;> omega

  -- The four short/long legs of the inlet duct.
  let mouth : List Pt := axisSegment (0, y, 0) (0, y, 1)
  let west : List Pt := axisSegment (0, y, 1) (-1, y, 1)
  let up : List Pt := axisSegment (-1, y, 1) (-1, y, 2)
  let climb : List Pt := axisSegment (-1, y, 2) (-1, h, 2)
  let inlet : List Pt := mouth ++ west ++ up ++ climb

  -- Upper elbow, rightward bridge, drop and eastward high-ground turn.
  let upper_down : List Pt := axisSegment (-1, h, 2) (-1, h, 1)
  let upper_east : List Pt := axisSegment (-1, h, 1) (2, h, 1)
  let ground_down : List Pt := axisSegment (2, h, 1) (2, h, 0)
  let ground_east : List Pt := axisSegment (2, h, 0) (4, h, 0)
  let upper : List Pt :=
    upper_down ++ upper_east ++ ground_down ++ ground_east

  let rise : List Pt :=
    axisSegment (4, h, 0) (4, h, 3) ++
    axisSegment (4, h, 3) (4, 20, 3)
  let return_run : List Pt :=
    axisSegment (4, 20, 3) (5, 20, 3) ++
    axisSegment (5, 20, 3) (5, 1, 3)
  let finish : List Pt := axisSegment (5, 1, 3) (5, 1, 0)

  have source_eq :
      polyFrom (0, y, 0) (storeCorners true b bp) =
        inlet ++ upper ++ rise ++ return_run ++ finish := by
    simp [storeCorners, polyFrom, inlet, upper, mouth, west, up, climb,
      upper_down, upper_east, ground_down, ground_east,
      rise, return_run, finish, y, h, List.append_assoc]

  have inlet_region (q : Pt) (hq : q ∈ inlet) :
      -1 ≤ q.1 ∧ q.1 ≤ 0 ∧
      ((q.2.1 = y ∧ q.2.2 = 1) ∨
       (q.1 = -1 ∧ q.2.2 = 2 ∧ y ≤ q.2.1 ∧ q.2.1 ≤ h)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ mouth ++ west ++ up ++ climb at hq
    have hq_normal : (x, t, z) ∈ (mouth ++ (west ++ (up ++ climb))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hm | hrest
    · have he := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
      change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at he
      change -1 ≤ x ∧ x ≤ 0 ∧
        ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
      omega
    · rcases List.mem_append.mp hrest with hw | hrest
      · have he := unit_west_endpoint 0 y 1 (x, t, z) hw
        simp only [Prod.mk.injEq] at he
        change -1 ≤ x ∧ x ≤ 0 ∧
          ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
        omega
      · rcases List.mem_append.mp hrest with hu | hc
        · have he := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
          change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at he
          change -1 ≤ x ∧ x ≤ 0 ∧
            ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
          omega
        · have he := guide_north_bounds (-1) 2 y h hyh (x, t, z) hc
          change y < t ∧ t ≤ h ∧ x = -1 ∧ z = 2 at he
          change -1 ≤ x ∧ x ≤ 0 ∧
            ((t = y ∧ z = 1) ∨ (x = -1 ∧ z = 2 ∧ y ≤ t ∧ t ≤ h))
          omega

  have upper_region (q : Pt) (hq : q ∈ upper) :
      q.2.1 = h ∧
      ((-1 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2.2 = 1) ∨
       (2 ≤ q.1 ∧ q.1 ≤ 4 ∧ q.2.2 = 0)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈
      upper_down ++ upper_east ++ ground_down ++ ground_east at hq
    have hq_normal : (x, t, z) ∈ (upper_down ++ (upper_east ++ (ground_down ++ ground_east))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hd | hrest
    · have hb := unit_down_endpoint (-1) h 2 (x, t, z) hd
      simp only [Prod.mk.injEq] at hb
      change t = h ∧
        ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
         (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
      omega
    · rcases List.mem_append.mp hrest with he | hrest
      · have hb := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
        change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at hb
        change t = h ∧
          ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
           (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
        omega
      · rcases List.mem_append.mp hrest with hg | ht
        · have hb := unit_down_endpoint 2 h 1 (x, t, z) hg
          simp only [Prod.mk.injEq] at hb
          change t = h ∧
            ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
             (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
          omega
        · have hb := guide_east_bounds 2 4 h 0 (by omega) (x, t, z) ht
          change 2 < x ∧ x ≤ 4 ∧ t = h ∧ z = 0 at hb
          change t = h ∧
            ((-1 ≤ x ∧ x ≤ 2 ∧ z = 1) ∨
             (2 ≤ x ∧ x ≤ 4 ∧ z = 0))
          omega

  have rise_region (q : Pt) (hq : q ∈ rise) :
      q.1 = 4 ∧
      ((q.2.1 = h ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ 3) ∨
       (q.2.2 = 3 ∧ h < q.2.1 ∧ q.2.1 ≤ 20)) := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (4, h, 0) (4, h, 3) ++
      axisSegment (4, h, 3) (4, 20, 3) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := guide_up_bounds 4 h 0 3 (by omega) (x, t, z) ha
      change 0 < z ∧ z ≤ 3 ∧ x = 4 ∧ t = h at he
      change x = 4 ∧ ((t = h ∧ 1 ≤ z ∧ z ≤ 3) ∨
        (z = 3 ∧ h < t ∧ t ≤ 20))
      omega
    · have he := guide_north_bounds 4 3 h 20 (by omega) (x, t, z) hb
      change h < t ∧ t ≤ 20 ∧ x = 4 ∧ z = 3 at he
      change x = 4 ∧ ((t = h ∧ 1 ≤ z ∧ z ≤ 3) ∨
        (z = 3 ∧ h < t ∧ t ≤ 20))
      omega

  have return_region (q : Pt) (hq : q ∈ return_run) :
      q.1 = 5 ∧ q.2.2 = 3 ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ 20 := by
    rcases q with ⟨x, t, z⟩
    change (x, t, z) ∈ axisSegment (4, 20, 3) (5, 20, 3) ++
      axisSegment (5, 20, 3) (5, 1, 3) at hq
    rcases List.mem_append.mp hq with ha | hb
    · have he := unit_east_endpoint 4 20 3 (x, t, z) ha
      simp only [Prod.mk.injEq] at he
      change x = 5 ∧ z = 3 ∧ 1 ≤ t ∧ t ≤ 20
      omega
    · have he := guide_south_bounds 5 3 1 20 (by omega) (x, t, z) hb
      change 1 ≤ t ∧ t < 20 ∧ x = 5 ∧ z = 3 at he
      change x = 5 ∧ z = 3 ∧ 1 ≤ t ∧ t ≤ 20
      omega

  have finish_region (q : Pt) (hq : q ∈ finish) :
      q.1 = 5 ∧ q.2.1 = 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 2 := by
    rcases q with ⟨x, t, z⟩
    have he := guide_down_bounds 5 1 0 3 (by omega) (x, t, z) hq
    change 0 ≤ z ∧ z < 3 ∧ x = 5 ∧ t = 1 at he
    change x = 5 ∧ t = 1 ∧ 0 ≤ z ∧ z ≤ 2
    omega

  -- Inlet is a monotone west elbow followed by a strict north ascent.
  have mouth_west_nodup : (mouth ++ west).Nodup := by
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hm hw
    rcases q with ⟨x, t, z⟩
    have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
    have hb := unit_west_endpoint 0 y 1 (x, t, z) hw
    change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
    simp only [Prod.mk.injEq] at hb
    omega

  have mouth_west_up_nodup : ((mouth ++ west) ++ up).Nodup := by
    apply nodup_append_fresh mouth_west_nodup (axisSegment_nodup _ _)
    intro q hprefix hu
    rcases q with ⟨x, t, z⟩
    have hc := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
    change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at hc
    rcases List.mem_append.mp hprefix with hm | hw
    · have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
      change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
      omega
    · have ha := unit_west_endpoint 0 y 1 (x, t, z) hw
      simp only [Prod.mk.injEq] at ha
      omega

  have inlet_nodup : inlet.Nodup := by
    have hr : (((mouth ++ west) ++ up) ++ climb).Nodup := by
      apply nodup_append_fresh mouth_west_up_nodup (axisSegment_nodup _ _)
      intro q hprefix hc
      rcases q with ⟨x, t, z⟩
      have hn := guide_north_bounds (-1) 2 y h hyh (x, t, z) hc
      change y < t ∧ t ≤ h ∧ x = -1 ∧ z = 2 at hn
      rcases List.mem_append.mp hprefix with hprefix | hu
      · rcases List.mem_append.mp hprefix with hm | hw
        · have ha := guide_up_bounds 0 y 0 1 (by omega) (x, t, z) hm
          change 0 < z ∧ z ≤ 1 ∧ x = 0 ∧ t = y at ha
          omega
        · have ha := unit_west_endpoint 0 y 1 (x, t, z) hw
          simp only [Prod.mk.injEq] at ha
          omega
      · have ha := guide_up_bounds (-1) y 1 2 (by omega) (x, t, z) hu
        change 1 < z ∧ z ≤ 2 ∧ x = -1 ∧ t = y at ha
        omega
    change (mouth ++ west ++ up ++ climb).Nodup
    simpa only [List.append_assoc] using hr

  -- Upper duct changes from z=1 to z=0 before the high-ground east run.
  have upper_down_east_nodup : (upper_down ++ upper_east).Nodup := by
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hd he
    rcases q with ⟨x, t, z⟩
    have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
    have hb := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
    simp only [Prod.mk.injEq] at ha
    change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at hb
    omega

  have upper_down_east_ground_nodup :
      ((upper_down ++ upper_east) ++ ground_down).Nodup := by
    apply nodup_append_fresh upper_down_east_nodup (axisSegment_nodup _ _)
    intro q hprefix hg
    rcases q with ⟨x, t, z⟩
    have hc := unit_down_endpoint 2 h 1 (x, t, z) hg
    simp only [Prod.mk.injEq] at hc
    rcases List.mem_append.mp hprefix with hd | he
    · have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
      simp only [Prod.mk.injEq] at ha
      omega
    · have ha := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he
      change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at ha
      omega

  have upper_nodup : upper.Nodup := by
    have hr :
        (((upper_down ++ upper_east) ++ ground_down) ++ ground_east).Nodup := by
      apply nodup_append_fresh upper_down_east_ground_nodup (axisSegment_nodup _ _)
      intro q hprefix he
      rcases q with ⟨x, t, z⟩
      have hc := guide_east_bounds 2 4 h 0 (by omega) (x, t, z) he
      change 2 < x ∧ x ≤ 4 ∧ t = h ∧ z = 0 at hc
      rcases List.mem_append.mp hprefix with hprefix | hg
      · rcases List.mem_append.mp hprefix with hd | he'
        · have ha := unit_down_endpoint (-1) h 2 (x, t, z) hd
          simp only [Prod.mk.injEq] at ha
          omega
        · have ha := guide_east_bounds (-1) 2 h 1 (by omega) (x, t, z) he'
          change -1 < x ∧ x ≤ 2 ∧ t = h ∧ z = 1 at ha
          omega
      · have ha := unit_down_endpoint 2 h 1 (x, t, z) hg
        simp only [Prod.mk.injEq] at ha
        omega
    change (upper_down ++ upper_east ++ ground_down ++ ground_east).Nodup
    simpa only [List.append_assoc] using hr

  have rise_nodup : rise.Nodup := by
    change (axisSegment (4, h, 0) (4, h, 3) ++
      axisSegment (4, h, 3) (4, 20, 3)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q hu hn
    rcases q with ⟨x, t, z⟩
    have ha := guide_up_bounds 4 h 0 3 (by omega) (x, t, z) hu
    have hb := guide_north_bounds 4 3 h 20 (by omega) (x, t, z) hn
    change 0 < z ∧ z ≤ 3 ∧ x = 4 ∧ t = h at ha
    change h < t ∧ t ≤ 20 ∧ x = 4 ∧ z = 3 at hb
    omega

  have return_nodup : return_run.Nodup := by
    change (axisSegment (4, 20, 3) (5, 20, 3) ++
      axisSegment (5, 20, 3) (5, 1, 3)).Nodup
    apply nodup_append_fresh (axisSegment_nodup _ _) (axisSegment_nodup _ _)
    intro q he hs
    rcases q with ⟨x, t, z⟩
    have ha := unit_east_endpoint 4 20 3 (x, t, z) he
    have hb := guide_south_bounds 5 3 1 20 (by omega) (x, t, z) hs
    simp only [Prod.mk.injEq] at ha
    change 1 ≤ t ∧ t < 20 ∧ x = 5 ∧ z = 3 at hb
    omega

  have finish_nodup : finish.Nodup := axisSegment_nodup _ _

  -- The five coordinate ducts are mutually disjoint.
  have inlet_upper_nodup : (inlet ++ upper).Nodup := by
    apply nodup_append_fresh inlet_nodup upper_nodup
    intro q hi hu
    have ha := inlet_region q hi
    have hb := upper_region q hu
    omega

  have inlet_upper_rise_nodup : ((inlet ++ upper) ++ rise).Nodup := by
    apply nodup_append_fresh inlet_upper_nodup rise_nodup
    intro q hprefix hr
    have hc := rise_region q hr
    rcases List.mem_append.mp hprefix with hi | hu
    · have ha := inlet_region q hi
      omega
    · have ha := upper_region q hu
      omega

  have inlet_upper_rise_return_nodup :
      (((inlet ++ upper) ++ rise) ++ return_run).Nodup := by
    apply nodup_append_fresh inlet_upper_rise_nodup return_nodup
    intro q hprefix hr
    have hc := return_region q hr
    rcases List.mem_append.mp hprefix with hprefix | hs
    · rcases List.mem_append.mp hprefix with hi | hu
      · have ha := inlet_region q hi
        omega
      · have ha := upper_region q hu
        omega
    · have ha := rise_region q hs
      omega

  have all_nodup :
      ((((inlet ++ upper) ++ rise) ++ return_run) ++ finish).Nodup := by
    apply nodup_append_fresh inlet_upper_rise_return_nodup finish_nodup
    intro q hprefix hf
    have hc := finish_region q hf
    rcases List.mem_append.mp hprefix with hprefix | hr
    · rcases List.mem_append.mp hprefix with hprefix | hs
      · rcases List.mem_append.mp hprefix with hi | hu
        · have ha := inlet_region q hi
          omega
        · have ha := upper_region q hu
          omega
      · have ha := rise_region q hs
        omega
    · have ha := return_region q hr
      omega

  constructor
  · change (polyFrom (0, y, 0) (storeCorners true b bp)).Nodup
    rw [source_eq]
    simpa only [List.append_assoc] using all_nodup
  · intro q hq
    change q ∈ polyFrom (0, y, 0) (storeCorners true b bp) at hq
    rw [source_eq] at hq
    change q.1 ≤ 5 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = y) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1))
    have hq_normal : q ∈ (inlet ++ (upper ++ (rise ++ (return_run ++ finish)))) := by
      simpa only [List.append_assoc] using hq
    rcases List.mem_append.mp hq_normal with hi | hrest
    · have ha := inlet_region q hi
      omega
    · rcases List.mem_append.mp hrest with hu | hrest
      · have ha := upper_region q hu
        omega
      · rcases List.mem_append.mp hrest with hr | hrest
        · have ha := rise_region q hr
          omega
        · rcases List.mem_append.mp hrest with hs | hf
          · have ha := return_region q hs
            omega
          · have ha := finish_region q hf
            omega

/-- Simplicity of the store phase for either source parity. -/
theorem store_phase_nodup (odd b bp : Bool) :
    (polyFrom (0, if b then 3 else -1, 0)
      (storeCorners odd b bp)).Nodup := by
  cases odd
  · exact (even_store_phase b bp).1
  · exact (odd_store_phase b bp).1

theorem store_phase_region (odd b bp : Bool) (q : Pt)
    (hq : q ∈ polyFrom (0, if b then 3 else -1, 0)
      (storeCorners odd b bp)) :
    q.1 ≤ (if odd then 5 else 3) ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 3 ∧
      (q.2.2 = 0 →
        (17 ≤ q.2.1 ∧ 2 ≤ q.1) ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) ∧
      (q.2.2 = 1 →
        ((q.2.1 = (if b then 3 else -1)) ∧ -1 ≤ q.1 ∧ q.1 ≤ 0) ∨
        17 ≤ q.2.1 ∨ (q.2.1 = 1 ∧ 3 ≤ q.1)) := by
  cases odd
  · exact (even_store_phase b bp).2 q hq
  · exact (odd_store_phase b bp).2 q hq

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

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

/-- The reader's upper rail and ground corridor have distinct heights. -/
theorem reader_phase_profile (b : Bool) (q : Pt)
    (hq : q ∈ polyline (readerCorners b)) :
    (q.2.2 = 1 ∧ q.2.1 = 1 ∧ q.1 ≤ 1) ∨
    (q.2.2 = 0 ∧ q.1 ≤ 2 ∧ q.2.1 ≤ 3) := by
  let y : Int := if b then 3 else -1
  let c : Int := if b then 2 else 0
  let ground : List Pt := (readerCorners b).drop 3
  change q ∈ ((-1, 1, 1) : Pt) ::
    (axisSegment (-1, 1, 1) (1, 1, 1) ++
      (axisSegment (1, 1, 1) (1, 1, 0) ++
        polyFrom (1, 1, 0) ground)) at hq
  rcases List.mem_cons.mp hq with hpoint | htail
  · subst q
    left
    exact ⟨rfl, rfl, by change (-1 : Int) ≤ 1; omega⟩
  · rcases List.mem_append.mp htail with heast | htail
    · have he := guide_east_bounds (-1) 1 1 1 (by omega) q heast
      rcases he with ⟨_, hx, hy, hz⟩
      exact Or.inl ⟨hz, hy, hx⟩
    · rcases List.mem_append.mp htail with hdown | hground
      · have hd := guide_down_bounds 1 1 0 1 (by omega) q hdown
        rcases hd with ⟨hzlo, hzhi, hx, hy⟩
        right
        exact ⟨by omega, by omega, by omega⟩
      · have hcorners :
            ∀ a ∈ ground, a.1 ≤ 2 ∧ a.2.1 ≤ 3 ∧ a.2.2 = 0 := by
          change ∀ a ∈ [((2 : Int), (1 : Int), (0 : Int)), (2, if b then 2 else 0, 0),
              (1, if b then 2 else 0, 0), (1, if b then 3 else -1, 0), (0, if b then 3 else -1, 0)],
            a.1 ≤ 2 ∧ a.2.1 ≤ 3 ∧ a.2.2 = 0
          cases b <;> decide
        have hstart :
            ((1, 1, 0) : Pt).1 ≤ 2 ∧
            ((1, 1, 0) : Pt).2.1 ≤ 3 ∧
            ((1, 1, 0) : Pt).2.2 = 0 := by
          change (1 : Int) ≤ 2 ∧ (1 : Int) ≤ 3 ∧ (0 : Int) = 0
          omega
        have hg := poly_from_ground_profile ground (1, 1, 0)
          hstart hcorners q hground
        exact Or.inr ⟨hg.2.2, hg.1, hg.2.1⟩

/-- A polyline through corners east of a bound stays east of it. -/
theorem poly_from_x_lower :
    ∀ (corners : List Pt) (start : Pt) (floor : Int),
      floor ≤ start.1 →
      (∀ c ∈ corners, floor ≤ c.1) →
      ∀ (q : Pt), q ∈ polyFrom start corners → floor ≤ q.1 := by
  intro corners
  induction corners with
  | nil =>
      intro start floor hs hc q hq
      simp only [polyFrom, List.not_mem_nil] at hq
  | cons next rest ih =>
      intro start floor hs hc q hq
      have hn : floor ≤ next.1 := hc next (by simp)
      have ht : ∀ c ∈ rest, floor ≤ c.1 := by
        intro c hm
        exact hc c (by simp [hm])
      change q ∈ axisSegment start next ++ polyFrom next rest at hq
      rcases List.mem_append.mp hq with hseg | htail
      · have hbox := axisSegment_inBox start next q hseg
        have hmin : floor ≤ min start.1 next.1 := le_min hs hn
        simp only [Tile.Geometry.Segments.InBox] at hbox
        omega
      · exact ih next floor hn ht q htail

/-- Every point of the guide after its entrance is east of its start. -/
theorem guide_phase_strict_x (start_x : Int) (hstart : start_x < 12)
    (q : Pt) (hq : q ∈ polyFrom (start_x, 1, 0) guideCorners) :
    start_x < q.1 := by
  let tail : List Pt := guideCorners.tail
  change q ∈ axisSegment (start_x, 1, 0) (12, 1, 0) ++
    polyFrom (12, 1, 0) tail at hq
  rcases List.mem_append.mp hq with hfirst | htail
  · exact (guide_east_bounds start_x 12 1 0 hstart q hfirst).1
  · have hcorners : ∀ a ∈ tail, 12 ≤ a.1 := by
      change ∀ a ∈ [((12 : Int), (6 : Int), (0 : Int)), (12, 6, 7), (31, 6, 7),
          (31, 9, 7), (31, 9, 6), (31, 7, 6),
          (26, 7, 6), (26, 7, 0), (26, 1, 0),
          (31, 1, 0)], (12 : Int) ≤ a.1
      decide
    have hx : 12 ≤ q.1 :=
      poly_from_x_lower tail (12, 1, 0) 12
        (by change (12 : Int) ≤ 12; omega) hcorners q htail
    omega

/-- Interpolation of the station is the concatenation of its source phases. -/
theorem station_phase_split (odd b bp : Bool) :
    polyline (stationCorners odd b bp) =
      polyline (readerCorners b) ++
        polyFrom (0, if b then 3 else -1, 0) (storeCorners odd b bp) ++
        polyFrom (if odd then 5 else 3, 1, 0) guideCorners := by
  cases odd <;> cases b <;> cases bp <;> rfl

/-- A station has no repeated cell by separation of its half-open runs. -/
theorem nodup_S (odd : Bool) (d : Bits) : ((cbpLevel odd).S d).Nodup := by
  rcases d with ⟨b, bp, k⟩
  let reader : List Pt := polyline (readerCorners b)
  let store : List Pt :=
    polyFrom (0, if b then 3 else -1, 0) (storeCorners odd b bp)
  let guide : List Pt :=
    polyFrom (if odd then 5 else 3, 1, 0) guideCorners
  have hread : reader.Nodup := reader_corners_nodup b
  have hstore : store.Nodup := store_phase_nodup odd b bp
  have hguide : guide.Nodup := guide_phase_nodup_station odd
  have hy_ne : (if b then (3 : Int) else -1) ≠ 1 :=
    reader_ground_levels b (if b then (3 : Int) else -1)
      (min_le_right _ _) (le_max_right _ _)
  have hend : (2 : Int) < (if odd then 5 else 3) := by
    cases odd <;> omega
  have hstart : (if odd then (5 : Int) else 3) < 12 := by
    cases odd <;> omega
  have reader_store_nodup : (reader ++ store).Nodup := by
    apply nodup_append_fresh hread hstore
    intro q hr hs
    have hp := reader_phase_profile b q hr
    have ht := store_phase_region odd b bp q hs
    rcases ht with ⟨_, _, _, hzground, hzupper⟩
    rcases hp with hupper | hground
    · rcases hupper with ⟨hz, hy, hx⟩
      have hcases := hzupper hz
      rcases hcases with hentry | hnorth | heast
      · have hyentry := hentry.1
        omega
      · omega
      · omega
    · rcases hground with ⟨hz, hx, hy⟩
      have hcases := hzground hz
      rcases hcases with hnorth | heast
      · omega
      · omega
  have station_nodup : ((reader ++ store) ++ guide).Nodup := by
    apply nodup_append_fresh reader_store_nodup hguide
    intro q hprefix hg
    have hxguide := guide_phase_strict_x
      (if odd then 5 else 3) hstart q hg
    rcases List.mem_append.mp hprefix with hr | hs
    · have hp := reader_phase_profile b q hr
      rcases hp with hupper | hground
      · have hx := hupper.2.2
        omega
      · have hx := hground.2.1
        omega
    · have hx := (store_phase_region odd b bp q hs).1
      omega
  change (slotPts 0 odd b bp).Nodup
  rw [slotPts_polyline, station_phase_split]
  simpa only [reader, store, guide, List.append_assoc] using station_nodup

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

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline nodup_S)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

/-- **The odd station slots after the elbow are the polyline through the odd corners.** -/
theorem odd_elbow_points (b bp : Bool) :
    (elbowSlots (BF0o.data.slots b bp)).map (fun s => toPt s.1) =
      polyline (stationCorners true b bp) :=
  slotPts_polyline true b bp

theorem toPt_pos (x y z : ℤ) : toPt (pos x y z) = (x, y, z) := by
  simp [toPt, pos]

theorem toPt_inj {p q : Position 3} (h : toPt p = toPt q) : p = q := by
  simp only [toPt, Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem mem_points {l : List Slot} {cs : List Segments.Pt}
    (hl : l.map (fun s => toPt s.1) = polyline cs) {x : Slot} (hx : x ∈ l) :
    toPt x.1 ∈ polyline cs := by
  rw [← hl]
  exact List.mem_map_of_mem hx

theorem storeMatch_pos {a b c : Slot} (h : storeMatch a b c = true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 := by
  unfold storeMatch at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.1.1.2⟩

theorem elbowSlots_match {a b c : Slot} {rest : List Slot} (h : storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) =
      (a.1, saKind a.2.1, a.2.2) :: (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
        (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by
  rw [elbowSlots, if_pos h]

theorem elbowSlots_skip {a b c : Slot} {rest : List Slot} (h : ¬ storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) = a :: elbowSlots (b :: c :: rest) := by
  rw [elbowSlots, if_neg h]

/-- **Every raw slot takes its `x` from one elbowed slot and its `y`, `z` from another.**  The
first store triple `SA, SA2, SB` (`SA2 = SA - x`, `SB = SA - x + z`) becomes `SA, SA + z, SB`;
so `SA2 = (SB.x, SA.y, SA.z)`, and every other slot is kept. -/
theorem raw_coords : ∀ (l : List Slot) (x : Slot), x ∈ l →
    ∃ a ∈ elbowSlots l, ∃ c ∈ elbowSlots l, x.1 0 = c.1 0 ∧ x.1 1 = a.1 1 ∧ x.1 2 = a.1 2
  | [], x, hx => absurd hx List.not_mem_nil
  | [_], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | [_, _], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, x, hx => by
      by_cases h : storeMatch a b c = true
      · obtain ⟨hb, hc⟩ := storeMatch_pos h
        rw [elbowSlots_match h]
        have ha' : (a.1, saKind a.2.1, a.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := List.mem_cons_self
        have hc' : (c.1, sbKind b.2.1 c.2.1, c.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by simp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, ha', _, ha', rfl, rfl, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨_, ha', _, hc', ?_, ?_, ?_⟩
          · simp [hb, hc, pos]
          · simp [hb, pos]
          · simp [hb, pos]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hc', _, hc', rfl, rfl, rfl⟩
        · exact ⟨x, by simp [hx], x, by simp [hx], rfl, rfl, rfl⟩
      · rw [elbowSlots_skip h]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl, rfl⟩
        · obtain ⟨a', ha', c', hc', h0, h1, h2⟩ := raw_coords (b :: c :: rest) x hx
          exact ⟨a', List.mem_cons_of_mem _ ha', c', List.mem_cons_of_mem _ hc', h0, h1, h2⟩

/-- **Every elbowed slot has the `y` of a raw slot** (the elbow cell `SA + z` that of `SA`). -/
theorem elbow_y : ∀ (l : List Slot) (p : Slot), p ∈ elbowSlots l → ∃ q ∈ l, q.1 1 = p.1 1
  | [], p, hp => absurd hp List.not_mem_nil
  | [_], p, hp => ⟨p, hp, rfl⟩
  | [_, _], p, hp => ⟨p, hp, rfl⟩
  | a :: b :: c :: rest, p, hp => by
      by_cases h : storeMatch a b c = true
      · rw [elbowSlots_match h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨a, List.mem_cons_self, ?_⟩
          simp [Pi.add_apply, pos]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨c, by simp, rfl⟩
        · exact ⟨p, by simp [hp], rfl⟩
      · rw [elbowSlots_skip h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hy⟩ := elbow_y (b :: c :: rest) p hp
          exact ⟨q, List.mem_cons_of_mem _ hq, hy⟩

/-- The even station corners lie in `[-1, 31] × [-1, 19] × [0, 7]`. -/
theorem even_corners (b bp : Bool) :
    ∀ c ∈ stationCorners false b bp, InReg (-1) 31 (-1) 19 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- The odd station corners lie in `[-1, 31] × [-1, 20] × [0, 7]`. -/
theorem odd_corners (b bp : Bool) :
    ∀ c ∈ stationCorners true b bp, InReg (-1) 31 (-1) 20 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- **Every even slot lies in `[-1, 31] × [-1, 19] × [0, 7]`.** -/
theorem even_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 19 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 :=
  SegmentCorners.polyline_inReg (even_corners b bp) _ (mem_points (even_points b bp) hx)

/-- **Every raw odd slot lies in `[-1, 31] × [-1, 20] × [0, 7]`.** -/
theorem odd_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF0o.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  obtain ⟨a, ha, c, hc, h0, h1, h2⟩ := raw_coords _ x hx
  have hA := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) ha)
  have hC := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) hc)
  simp only [InReg, toPt] at hA hC
  omega

theorem even_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners false false bp) := by
  cases bp <;> decide +kernel

theorem odd_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners true false bp) := by
  cases bp <;> decide +kernel

/-- **An even shape reading `0` has a slot at `y = -1`.** -/
theorem even_ym1 (bp : Bool) : ∃ x ∈ BF.data.slots false bp, x.1 1 = -1 := by
  have h := even_ym1_point bp
  rw [← even_points] at h
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
  refine ⟨x, hx, ?_⟩
  have := congrArg (fun q : Segments.Pt => q.2.1) hxe
  simpa [toPt] using this

/-- **A raw odd shape reading `0` has a slot at `y = -1`.** -/
theorem odd_ym1 (bp : Bool) : ∃ x ∈ BF0o.data.slots false bp, x.1 1 = -1 := by
  have h := odd_ym1_point bp
  rw [← odd_elbow_points] at h
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := elbow_y _ p hp
  refine ⟨q, hq, ?_⟩
  have := congrArg (fun r : Segments.Pt => r.2.1) hpe
  simp only [toPt] at this
  omega

/-- Every segment box of an even station either is the launch corner `(-1, 1, 1)` alone or
lies at `x ≥ 0`. -/
theorem even_west_boxes (b bp : Bool) :
    ∀ bx ∈ pieceBoxes (stationCorners false b bp),
      bx = (((-1 : ℤ), (1 : ℤ), (1 : ℤ)), ((-1 : ℤ), (1 : ℤ), (1 : ℤ))) ∨
        0 ≤ min bx.1.1 bx.2.1 := by
  cases b <;> cases bp <;> decide +kernel

theorem even_off_boxes (b bp : Bool) :
    PointOff (31, 1, 1) (pieceBoxes (stationCorners false b bp)) ∧
      PointOff (31, 2, 0) (pieceBoxes (stationCorners false b bp)) := by
  cases b <;> cases bp <;> decide +kernel

/-- **The only even slot at `x = -1` is the launch slot `(-1, 1, 1)`.** -/
theorem even_west (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    x.1 0 ≠ -1 ∨ x.1 = pos (-1) 1 1 := by
  obtain ⟨bx, hbx, hin⟩ := covers_polyline _ _ (mem_points (even_points b bp) hx)
  rcases even_west_boxes b bp bx hbx with rfl | hmin
  · right
    apply toPt_inj
    rw [toPt_pos]
    unfold Segments.InBox at hin
    simp only [min_self, max_self, toPt] at hin
    simp only [toPt, Prod.mk.injEq]
    omega
  · left
    unfold Segments.InBox at hin
    have h1 := hin.1
    simp only [toPt] at h1
    omega

/-- **No even slot is at `(31, 1, 1)` or `(31, 2, 0)`.** -/
theorem even_off (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    x.1 ≠ pos 31 1 1 ∧ x.1 ≠ pos 31 2 0 := by
  have hm := mem_points (even_points b bp) hx
  obtain ⟨h1, h2⟩ := even_off_boxes b bp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, toPt_pos] at hm
    exact Segments.notMem_of_covers (covers_polyline _) h1 hm
  · rw [h, toPt_pos] at hm
    exact Segments.notMem_of_covers (covers_polyline _) h2 hm

/-- **The even slot positions are distinct**
(`Tile.Construction.Passes.Cbp.Level.Boxes.nodup_S`). -/
theorem even_pos_nodup (b bp : Bool) : ((BF.data.slots b bp).map Prod.fst).Nodup := by
  have h : ((BF.data.slots b bp).map (fun s => toPt s.1)).Nodup := nodup_S false (b, bp, 0)
  have h' : (((BF.data.slots b bp).map Prod.fst).map toPt).Nodup := by
    rw [List.map_map]
    exact h
  exact h'.of_map toPt

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

theorem linked_of_serial {ctx : Move → Prop} {l : List Move} (hs : Serial l)
    (hfirst : ∀ h : 0 < l.length, ∃ a, ctx a ∧ SLink a (l[0]'h)) : Linked ctx l := by
  intro i
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => right; exact hfirst hk
  | succ k =>
    left
    exact ⟨⟨k, by omega⟩, by simp, hs k hk⟩

/-- Two serial chains joined at a link of the last entry to the first. -/
theorem Serial.append {l₁ l₂ : List Move} (h₁ : Serial l₁) (h₂ : Serial l₂)
    (hj : ∀ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length),
      SLink (l₁[l₁.length - 1]'(by omega)) (l₂[0]'h₂)) : Serial (l₁ ++ l₂) := by
  intro i h
  rw [List.length_append] at h
  by_cases hi : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
    exact h₁ i hi
  · by_cases hi' : i < l₁.length
    · have he : i = l₁.length - 1 := by omega
      rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
      have h0 : i + 1 - l₁.length = 0 := by omega
      simp only [h0]
      subst he
      exact hj (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h3 : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [h3]
      exact h₂ (i - l₁.length) (by omega)

/-- A serial chain stays serial under `take`. -/
theorem Serial.take {l : List Move} (h : Serial l) (k : Nat) : Serial (l.take k) := by
  intro i hi
  simp only [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact h i (by omega)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Chain.LiftOutBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.LiftOutBox

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Choice

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Model.Scale (Pt)

/-- The two shape checks read only the shapes. -/
theorem slotsB_congr {D E : Data} (h : D.slots = E.slots) :
    (slotsBoxB D && slotsYm1B D) = (slotsBoxB E && slotsYm1B E) := by
  unfold slotsBoxB slotsYm1B
  rw [h]

/-- The slot box check from a bound on every slot. -/
theorem slotsBoxB_of {D : Data}
    (h : ∀ b bp : Bool, ∀ x ∈ D.slots b bp,
      -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7) :
    slotsBoxB D = true := by
  unfold slotsBoxB
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  intro b _ bp _ x hx
  exact h b bp x hx

/-- The `y = -1` check from a slot at `y = -1` in each shape reading `0`. -/
theorem slotsYm1B_of {D : Data} (h : ∀ bp : Bool, ∃ x ∈ D.slots false bp, x.1 1 = -1) :
    slotsYm1B D = true := by
  unfold slotsYm1B
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro bp _
  exact h bp

/-- The tables of sides `1`, `2`, `3` have the shapes of the side-`0` table of their parity
(`Tile.Construction.Family.SelectStock`), so the check is made on `BF` and `BF0o` only, whose slot
positions are read off the station corners (`Tile.Construction.Select.SlotGeometry`). -/
theorem bfData_slots : bfData.all (fun D => slotsBoxB D && slotsYm1B D) = true := by
  have he :
      (slotsBoxB Tile.Construction.Select.Select.BF.data &&
          slotsYm1B Tile.Construction.Select.Select.BF.data) = true := by
    rw [Bool.and_eq_true]
    refine ⟨slotsBoxB_of fun b bp x hx => ?_, slotsYm1B_of
        Tile.Construction.Select.SlotGeometry.even_ym1⟩
    have := Tile.Construction.Select.SlotGeometry.even_slot_box b bp x hx
    omega
  have ho :
      (slotsBoxB Tile.Construction.Select.Select.BF0o.data &&
          slotsYm1B Tile.Construction.Select.Select.BF0o.data) = true := by
    rw [Bool.and_eq_true]
    exact ⟨slotsBoxB_of Tile.Construction.Select.SlotGeometry.odd_slot_box,
      slotsYm1B_of Tile.Construction.Select.SlotGeometry.odd_ym1⟩
  rw [List.all_eq_true]
  intro D hD
  simp only [bfData, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he
  · exact ho
  · exact (slotsB_congr BF1e.slots_eq).trans he
  · exact (slotsB_congr BF1o.slots_eq).trans ho
  · exact (slotsB_congr BF2e.slots_eq).trans he
  · exact (slotsB_congr BF2o.slots_eq).trans ho
  · exact (slotsB_congr BF3e.slots_eq).trans he
  · exact (slotsB_congr BF3o.slots_eq).trans ho

theorem slotsBox_mem {D : Data} (hD : slotsBoxB D = true) (b bp : Bool) {x : Slot}
    (hx : x ∈ D.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  simp only [slotsBoxB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hD
  cases b <;> cases bp
  · exact (by have := hD.1.1 x hx; tauto)
  · exact (by have := hD.1.2 x hx; tauto)
  · exact (by have := hD.2.1 x hx; tauto)
  · exact (by have := hD.2.2 x hx; tauto)

end Tile.Construction.Chain.LiftOutBox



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

theorem head?_append_of {l m : List Move} {y : Move} (h : l.head? = some y) :
    (l ++ m).head? = some y := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

section Root

variable (root : Root)

theorem seam_congr {l l' m m' : List Move} (h : Seam l m) (hl : l'.getLast? = l.getLast?)
    (hm : m'.head? = m.head?) : Seam l' m' := by
  intro a b ha hb
  rw [hl] at ha; rw [hm] at hb
  exact h a b ha hb

theorem serial_append_of_seam {l m : List Move} (hl : Serial l) (hm : Serial m)
    (hs : Seam l m) : Serial (l ++ m) := by
  refine Tile.Construction.Intake.DeliveryLinks.Serial.append hl hm ?_
  intro h₁ h₂
  apply hs
  · rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  · cases m with
    | nil => simp at h₂
    | cons b t => rfl

/-- Serial pieces with seams along `Fin (n+1)`. -/
theorem serial_flatMap_succ : ∀ (n : Nat) (g : Fin (n+1) → List Move),
    (∀ c, Serial (g c)) → (∀ c, g c ≠ []) → (∀ c : Fin n, Seam (g c.castSucc) (g c.succ)) →
    Serial ((List.finRange (n+1)).flatMap g) ∧
      ((List.finRange (n+1)).flatMap g).getLast? = (g (Fin.last n)).getLast?
  | 0, g, h1, _, _ => by
    simpa [List.finRange_succ] using h1 0
  | n + 1, g, h1, hne, h3 => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := serial_flatMap_succ n (fun c => g c.succ) (fun c => h1 c.succ) (fun c => hne c.succ)
      (fun c => by
        have h := h3 c.succ
        have hc : c.succ.castSucc = c.castSucc.succ := Fin.ext (by simp)
        rw [hc] at h
        exact h)
    have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext (by simp)
    rw [hlast] at ih
    obtain ⟨y, hy⟩ : ∃ y, (g (1 : Fin (n+2))).head? = some y := by
      cases h : g (1 : Fin (n+2)) with
      | nil => exact absurd h (hne _)
      | cons y t => exact ⟨y, rfl⟩
    have hrest : ((List.finRange (n+1)).flatMap fun c => g c.succ).head? = some y := by
      rw [List.finRange_succ, List.flatMap_cons]
      exact head?_append_of hy
    refine ⟨serial_append_of_seam (h1 0) ih.1 ?_, ?_⟩
    · have h := h3 0
      have h0 : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
      have h1' : (0 : Fin (n+1)).succ = 1 := Fin.ext (by simp)
      rw [h0, h1'] at h
      exact seam_congr h rfl (hrest.trans hy.symm)
    · rw [List.getLast?_append, ih.2]
      cases hg : (g (Fin.last (n+1))).getLast? with
      | none =>
        exfalso
        exact hne _ (List.getLast?_eq_none_iff.mp hg)
      | some z => rfl

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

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

/-- On `Tile.Construction.Encoding.GridLayout.slice` the planar step embeds as `vec (dirOf s)`. -/
theorem embed_sideStep (s : Side) : slice.embed (sideStep s) = vec (dirOf s) := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

/-- **The destination is the geometric neighbour across the face** used by
`Tile.Construction.Chain.RetentionCommit.transit_strip`. -/
theorem embed_destination (e : Edge) :
    slice.embed (destination e) = slice.embed e.1 + vec (dirOf e.2) := by
  simp only [destination, Position.translate, map_add, embed_sideStep]
  exact add_comm _ _

theorem rot_eq_rotSide (s : Side) (p : Pt) : rot p s.val = rotSide s p := by
  fin_cases s
  · rfl
  · rfl
  · rfl
  · show (-p.2.1, -(-p.1), p.2.2) = (-p.2.1, p.1, p.2.2)
    rw [neg_neg]

/-- Chain 0's final landing (`leg n .c0tdn).landing 12`) in the sender's
unrotated frame: `(px L − 1, 17h + 285, 0)`. -/
theorem landing12_eq (n : ℕ) :
    (leg n .c0tdn).landing 12 = (-32 * Lz n - 18, 17 * hz n + 285, 0) := by
  simp only [leg, Leg.landing, rot, Nat.zero_mod, Function.iterate_zero, id,
    Tile.Construction.Model.Scale.px]
  ext <;> simp <;> ring

theorem recv_rotSide (n : ℕ) (s : Side) (z : ℤ) :
    recv (Tile.Construction.Model.Scale.scaleR5 n) s (rotSide s
        (-32 * Lz n - 18, 17 * hz n + 285, z)) =
      rotSide s (gX n, gY n, z) := by
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  fin_cases s <;>
    simp only [recv, rotSide, dirOf, gX, gY,
      Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The gate as a cube offset of the destination block. -/
theorem gateCell_eq_at (n : ℕ) (b : Macro) (s : Side) :
    gateCell n b s = at_ n (slice.embed (destination (b, s))) (rotSide s (gX n, gY n, 0)) := by
  rw [gateCell, Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n _ s,
    embed_destination, rot_eq_rotSide, landing12_eq, recv_rotSide]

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

theorem laneCell_gate (n : ℕ) (e : Edge) {q : Position 3} (h0 : q 0 = -1) (h1 : q 1 = 1)
    (h2 : q 2 = 0) : laneCell n e q = gateCell n e.1 e.2 := by
  rw [gateCell_eq_at, laneCell, lanePt, h0, h1, h2]
  have : ((gX n + -1 + 1, gY n + 1 - 1, (0 : ℤ)) : Pt) = (gX n, gY n, 0) :=
    Prod.ext (by ring) (Prod.ext (by ring) rfl)
  rw [this]

variable {SL : Type} [DecidableEq SL]

section Cube

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

end Cube

end

end Tile.Construction.Intake.Lane

namespace Tile.Construction.Intake.Lane

end Tile.Construction.Intake.Lane



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell laneCell_gate)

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

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



end

-- source: Tile.Construction.Seed.MacroSeedValid
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedValid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed Tile.Simulation

open Tile.Construction.Seed.Columns (Entry physics dirOf dirIndex opp dx dy dz decodePort seedManifest cellPos colCell colTemplate)

open Tile.Construction.Seed.MacroSeedGlue (moveCell movedM move mapTile Reach)

open Tile.Construction.Seed.MacroSeedCensus (pos rho trunk lanePath laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin)

open Tile.Construction.Seed.MacroSeedProgram (seedRelM r5SeedList r5Program posCode centreRel)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedBranch (branchTemplates headEntry)

open Tile.Construction.Chain.RetentionHome (Lz)

theorem rho_eq (k : Fin 4) (p : Position 3) : rho k p = (qt k).rotatePosition p := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem placeR5_eq_translate (n : ℕ) (y₀ : Position 2) (r : Position 3) :
    placeR5 n y₀ r = Position.translate (vOff n y₀) r := by
  funext i
  simp only [vOff, placeR5, Position.translate_apply, Pi.zero_apply, add_zero]
  ring

theorem move_eq (n : ℕ) (y₀ : Position 2) (k : Fin 4) (p : Position 3) :
    move (qt k) (vOff n y₀) p = placeR5 n y₀ (rho k p) := by
  rw [placeR5_eq_translate, rho_eq]; rfl

section Centre

variable (mask : Fin 4 → Bool) (hC : ((centreM mask).map SeedCell.position).Nodup)

include hC

end Centre

section Piece

variable (n : ℕ) (w : List Bool) (hP : ((pieceM n w).map SeedCell.position).Nodup)

include hP

end Piece

section Platform

variable {L : Type} [DecidableEq L]

variable (ι : ℕ × Fin 4 → L) (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool)
  (words : Fin 4 → List Bool)

variable {ι n y₀ mask words}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)

include hlen

end Platform

section Hub

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

variable {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}

end Hub

section Connect

variable {L : Type} [DecidableEq L] {G : GluePhysics L}
  {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2} {mask : Fin 4 → Bool}
  {words : Fin 4 → List Bool}
  (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hglue : ∀ a, 0 < G.strength (ι a))

include hlen hglue

end Connect

section Program

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

variable {index : PlatformTileIndex platform} {ι : ℕ × Fin 4 → L} {n : ℕ} {y₀ : Position 2}
  {mask : Fin 4 → Bool} {words : Fin 4 → List Bool}

variable (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
  (hstockC : ∀ t ∈ centreTiles mask, mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
  (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
    mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)

include hlen hstockC hstockS

end Program

end Tile.Construction.Seed.MacroSeedValid



end

-- source: Tile.Construction.Seed.InputsNative
section

set_option autoImplicit false

set_option linter.style.longLine false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Seed.InputsNative

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSeed

open Tile.Construction.Seed.MacroSeedValid

open Tile.Construction.Seed.MacroSeedGlue (move moveCell movedM mapTile)

open Tile.Construction.Seed.MacroSeedCensus (pos rho trunk lanePath laneX laneY)

open Tile.Construction.Seed.MacroSeedLane (resOrigin sideIdx)

open Tile.Construction.Seed.MacroSeedDecode (placeR5)

open Tile.Construction.Seed.MacroSeedProgram (centreRel seedRelM)

section Geometry

/-- **The residue gate of branch `k` is the gate cell of the edge `(y₀, sideIdx k)`.** -/
theorem gate_move (n : ℕ) (y₀ : Position 2) (k : Fin 4) :
    move (qt k) (vOff n y₀) (Tile.Construction.Seed.Columns.gateCell (resOrigin n)) =
      Tile.Construction.Model.ServiceInstallLayout.gateCell n y₀ (sideIdx k) := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  unfold Tile.Construction.Model.ServiceInstallLayout.gateCell
      Tile.Construction.Chain.RetentionHome.place
  rw [Tile.Construction.Model.ServiceInstallLayout.rot_eq_rotSide,
      Tile.Construction.Model.ServiceInstallLayout.landing12_eq]
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [Tile.Construction.Seed.MacroSeedGlue.move, vOff,
        Tile.Construction.Seed.MacroSeedDecode.placeR5, Tile.Construction.Model.Repr.frameShift,
      Blocks.origin, Tile.Construction.Seed.Columns.gateCell, resOrigin,
          Tile.Construction.Seed.MacroSeedCensus.pos, Tile.Construction.Seed.Columns.pos, qt,
      QuarterTurn.rotatePosition, Tile.Construction.Seed.MacroSeedLane.sideIdx,
          Tile.Construction.Model.ServiceInstallLayout.rotSide,
      Tile.Construction.Chain.RetentionHome.vec, Position.translate,
      Tile.Construction.Race.Generated.pos, Tile.Construction.Model.ServiceInstallLayout.slice,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring_nf <;> omega

variable {n : ℕ} {words : Fin 4 → List Bool} {mask : Fin 4 → Bool}

end Geometry

section Native

open Tile.ATAM.R5Service (Macro Side Edge)

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.ServiceInstallLayout (Payload destination receivingSide incoming incoming_destination)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Native.KeyData (tdnGate)

open Tile.Construction.Family.F0TaggedCore (render)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

end Native

section Input15

open Tile.ATAM.R5Service (Macro Side Edge)

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.ServiceInstallLayout (Payload destination receivingSide incoming destination_incoming)

open Tile.Construction.Model.PayloadScale (r5C r5M)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ)) (frame : Fin 4) (par : Fin 4 → Bool)

end Input15

end Tile.Construction.Seed.InputsNative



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

-- source: Tile.Construction.Select.BondGraph
section

set_option autoImplicit false

namespace Tile.Construction.Select.BondGraph

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind Slot Sel pos xm xp ym yp zm zp)

open Tile.Construction.Native.SelectClassifier (installedData)

/-- The installed even leaf of every side has the station shapes of side `0`. -/
theorem installed_slots (i : Fin 4) :
    (installedData i false).slots = Tile.Construction.Select.Select.BF.data.slots :=
  Tile.Construction.Family.Select.evenData_slots i

/-- The positions are those of the station polyline, which repeats no cell
(`Tile.Construction.Select.SlotGeometry.even_pos_nodup`). -/
theorem shape_pos_nodup (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp).map Prod.fst).Nodup := by
  rw [installed_slots i]
  exact Tile.Construction.Select.SlotGeometry.even_pos_nodup b bp

end Tile.Construction.Select.BondGraph



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

theorem mem_shapes (b bp : Bool) : (b, bp) ∈ shapes := by
  cases b <;> cases bp <;> decide

/-- The position ranges of the even shapes, read off the station corners
(`Tile.Construction.Select.SlotGeometry`). -/
theorem posAll_eq (i : Fin 4) : posAll (Tile.Construction.Family.Select.evenData i) = true := by
  unfold posAll
  rw [Tile.Construction.Family.Select.evenData_slots i]
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  intro bb _ z hz
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Tile.Construction.Select.SlotGeometry.even_slot_box bb.1 bb.2 z
      hz
  obtain ⟨h8, h9⟩ := Tile.Construction.Select.SlotGeometry.even_off bb.1 bb.2 z hz
  exact ⟨h1, h2, h3, h4, h5, h6, Tile.Construction.Select.SlotGeometry.even_west bb.1 bb.2 z hz, h8,
      h9⟩

end Tile.Construction.Select.ShapeFacts



end

-- source: Tile.Construction.Select.RowGeom
section

set_option autoImplicit false

namespace Tile.Construction.Select.RowGeom

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (pos Slot)

open Tile.Construction.Select.Sites (rotQ rotQn Bounded)

open Tile.Construction.Native.QT (rhoPow)

/-- The range facts of `posAll_eq`, as a Prop. -/
theorem slotPos_range (i : Fin 4) (p : Position 3) (hp : SlotPos i p) :
    (-1 ≤ p 0 ∧ p 0 ≤ 31 ∧ -1 ≤ p 1 ∧ p 1 ≤ 19 ∧ 0 ≤ p 2 ∧ p 2 ≤ 7) ∧
      (p 0 ≠ -1 ∨ p = pos (-1) 1 1) ∧ p ≠ pos 31 1 1 ∧ p ≠ pos 31 2 0 := by
  obtain ⟨b, bp, y, hy, rfl⟩ := hp
  have h := Tile.Construction.Select.ShapeFacts.posAll_eq i
  unfold Tile.Construction.Select.ShapeFacts.posAll at h
  rw [List.all_eq_true] at h
  have h1 := h (b, bp) (Tile.Construction.Select.ShapeFacts.mem_shapes b bp)
  rw [List.all_eq_true] at h1
  have h2 := h1 y hy
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h2
  exact ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8, a9⟩

end Tile.Construction.Select.RowGeom



end

-- source: Tile.Construction.Passes.Lift.SemanticWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Spelling

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

theorem station_head (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    (station T u s b).head? = some (first T u s b) := rfl

end Tile.Construction.Passes.Lift.SemanticWord



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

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

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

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

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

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

/-- Normalize the seed-state projection at an abstract system first, so
specialization never unfolds the concrete native manifest. -/
theorem seedState_raw (system : System 3 String) : system.seedState.val = system.seed := rfl

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Intake.DeliveryLinks
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History

/-- **Linked entries have parents**: with the actual state as context, every entry of a linked
list has `ParentAt` in the repaired simulator. -/
theorem parentAt_of_linked (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (X : RawAssembly 3 (GluePort String)) (l : List Move)
    (h : Linked (fun a => X a.1 = some a.2) l) (i : Fin l.length) :
    Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) X l i := by
  have hglue : (simulator code hcode hseed).glue = Tile.Construction.Platform.TileNumbering.glue :=
    Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []
  have htemp : (simulator code hcode hseed).temperature = 1 :=
    Tile.Construction.Platform.Construction.simulator_temperature code hcode hseed 0 []
  rcases h i with ⟨j, hj, e, hpos, hb⟩ | ⟨a, ha, e, hpos, hb⟩
  · refine ⟨e, (l.get j).2, ?_, Or.inl ⟨j, hj, hpos.symm, rfl⟩⟩
    rw [htemp, hglue]; exact hb
  · refine ⟨e, a.2, ?_, Or.inr ?_⟩
    · rw [htemp, hglue]; exact hb
    · rw [hpos]; exact ha

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Transport.WitnessTransport
section

set_option autoImplicit false

namespace Tile.Construction.Transport.WitnessTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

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
  {block : Position 2} {target : TileType 2 (GluePort code.Label)}

/-- **ReprDecode.** A witness in a state is the exact represented value of its block. -/
theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.represented_eq
    {st : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        block = some target := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  exact w.decode

end

end Tile.Construction.Transport.WitnessTransport



end

-- source: Tile.Construction.Select.ExitTake
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

end Tile.Construction.Select.ExitTake



end

-- source: Tile.Construction.Native.SeedGate
section

set_option autoImplicit false

namespace Tile.Construction.Native.SeedGate

open Tile.Geometry Tile.Simulation

open Tile.Construction.Prefix.Source

/-- The position in SeedQ6Anchor is literally the native gate cell
of the side served by the supplied branch. -/
theorem seed_gate_position_eq
    (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1)
    (branch : Fin 4) :
    seedQ6GatePosition code hseed branch =
      Tile.Construction.Model.ServiceInstallLayout.gateCell code.tiles.length
        (nativeSeedInput code hseed).origin
        (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) := by
  exact
    (Tile.Construction.Seed.MacroSeedValid.move_eq code.tiles.length
      (nativeSeedInput code hseed).origin branch
      (Tile.Construction.Seed.Columns.gateCell
        (Tile.Construction.Seed.MacroSeedLane.resOrigin code.tiles.length))).symm.trans
    (Tile.Construction.Seed.InputsNative.gate_move code.tiles.length
      (nativeSeedInput code hseed).origin branch)

end Tile.Construction.Native.SeedGate



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem step_zm : zm.step = pos 0 0 (-1) := by
  funext i; fin_cases i <;> simp [Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem pos_ext {a b c a' b' c' : ℤ} (ha : a = a') (hb : b = b') (hc : c = c') :
    pos a b c = pos a' b' c' := by
  subst ha hb hc; rfl

theorem tpos (a b c : ℤ) : Tile.Checker.TreeStock.pos a b c = pos a b c := rfl

theorem kchain_get : ∀ (l : List Slot), KChain l →
    ∀ (i : Nat) (h : i + 1 < l.length), KLink (l[i]'(by omega)) (l[i + 1]'h)
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | x :: y :: rest, hc, i, h => by
    have hc' : KLink x y ∧ KChain (y :: rest) := hc
    cases i with
    | zero => exact hc'.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact kchain_get (y :: rest) hc'.2 i (by simp only [List.length_cons] at h ⊢; omega)

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

/-- **The installed CBP data are good**: even data by its route certificate, odd data
through the elbow rewrite. -/
theorem cbp_good (side : Fin 4) (odd : Bool) : Good (cbpData side odd) := by
  unfold cbpData
  cases odd with
  | false => exact good_of_wf (even_wf side)
  | true => exact good_elbow (odd_wf side)

theorem frame_sLink_j (f : NativeFrame) (j : Fin 4) (hj : f.turn = j) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile j ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile j tb) := by
  subst hj; exact frame_sLink f pa pb ta tb e hpos l hb ha

theorem kLink_sLink (f : NativeFrame) (j : Fin 4) (hj : f.turn = j) (O : Position 3)
    (φ : ℕ × List Sel → String)
    (ev : Kind → TileType 3 (GluePort String)) (hev : ∀ κ q, ev κ q = (κ.face q).map φ)
    {x y : Slot} (h : KLink x y) :
    SLink (f.place (Position.translate O x.1), Tile.Construction.Frames.Frozen.tile j (ev x.2.1))
      (f.place (Position.translate O y.1), Tile.Construction.Frames.Frozen.tile j (ev y.2.1)) := by
  subst hj
  obtain ⟨o, hpos, F, hx, hy⟩ := h
  refine frame_sLink f _ _ _ _ o.opposite ?_ (φ F) ?_ ?_
  · rw [← hpos]
    simp only [nbr, Position.translate, Direction.step_opposite]
    abel
  · rw [hev, hy]; rfl
  · rw [hev, Direction.opposite_opposite, hx]; rfl

theorem spell_tile (side : Fin 4) (odd : Bool) (r : Row) (κ : Kind) (q : Direction 3) :
    GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
        ((cbpData side odd).tile κ r) q =
      (κ.face q).map fun F => Tile.Construction.Family.SelectSpelling.spell side
        (odd, (F.1, F.2.map (evalSel (cbpData side odd).keyOf r))) := by
  rw [GlueLift.liftTile_apply, Data.tile_apply, Option.map_map]; rfl

theorem serial_map (g : Slot → Move) (l : List Slot) (hc : KChain l)
    (hg : ∀ x y, KLink x y → SLink (g x) (g y)) : Serial (l.map g) := by
  intro i h
  simp only [List.getElem_map]
  exact hg _ _ (kchain_get l hc i (by simpa using h))

/-- **(a) Every CBP station is a serial chain.** -/
theorem station_serial (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c : Nat) (r : Row) :
    Serial (stationMoves side odd f L c r) :=
  serial_map _ _ ((cbp_good side odd).chain r.b r.bp)
    (fun _ _ h => kLink_sLink f _ hf _ _ _ (spell_tile side odd r) h)

theorem map_last {α β : Type} (g : α → β) (l : List α) (x : α) (hx : l.getLast? = some x)
    (h : 0 < (l.map g).length) : (l.map g)[(l.map g).length - 1]'(by omega) = g x := by
  have hl : (l.map g).getLast? = some (g x) := by rw [List.getLast?_map, hx]; rfl
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
  exact Option.some.inj hl

theorem map_head {α β : Type} (g : α → β) (l : List α) (y : α) (hy : l.head? = some y)
    (h : 0 < (l.map g).length) : (l.map g)[0]'h = g y := by
  cases l with
  | nil => exact absurd hy (by simp)
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy; rfl

theorem station_last (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (r : Row)
    (x : Slot) (hx : ((cbpData side odd).slots r.b r.bp).getLast? = some x)
    (h₁ : 0 < (stationMoves side odd f L c r).length) :
    (stationMoves side odd f L c r)[(stationMoves side odd f L c r).length - 1]'(by omega) =
      (f.place (Position.translate (cbpStationOrigin side odd L c) x.1),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            ((cbpData side odd).tile x.2.1 r))) :=
  map_last _ _ x hx h₁

theorem station_head (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (r : Row)
    (y : Slot) (hy : ((cbpData side odd).slots r.b r.bp).head? = some y)
    (h₂ : 0 < (stationMoves side odd f L c r).length) :
    (stationMoves side odd f L c r)[0]'h₂ =
      (f.place (Position.translate (cbpStationOrigin side odd L c) y.1),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            ((cbpData side odd).tile y.2.1 r))) :=
  map_head _ _ y hy h₂

/-- **(b) Column seam**: the fork of column `c` links the launch of column `c+1`, for every
row `r'` read from the target `r.t`. -/
theorem column_seam (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c : Nat)
        (hc : c + 1 < L) (r r' : Row)
    (hs : r'.s = r.t) (h₁ : 0 < (stationMoves side odd f L c r).length)
    (h₂ : 0 < (stationMoves side odd f L (c + 1) r').length) :
    SLink ((stationMoves side odd f L c r)[(stationMoves side odd f L c r).length - 1]'(by omega))
      ((stationMoves side odd f L (c + 1) r')[0]'h₂) := by
  obtain ⟨x, hxl, hx1, hxzp, -⟩ := (cbp_good side odd).last r.b r.bp
  obtain ⟨y, hyh, hy1, hyzm⟩ := (cbp_good side odd).head r'.b r'.bp
  rw [station_last side odd f L c r x hxl h₁, station_head side odd f L (c + 1) r' y hyh h₂]
  refine frame_sLink_j f _ hf _ _ _ _ zm ?_
    (Tile.Construction.Family.SelectSpelling.spell side
        (odd, ((cbpData side odd).launchClass, [r.t]))) ?_ ?_
  · rw [hx1, hy1, Tile.Construction.Tower.PredCell.cbpStationOrigin_val side odd L c (by omega),
      Tile.Construction.Tower.PredCell.cbpStationOrigin_val side odd L (c + 1) hc, step_zm]
    simp only [Position.translate, tpos, pos_add]
    apply pos_ext <;> push_cast <;> ring
  · rw [spell_tile, hyzm]; simp [evalSel, hs]
  · rw [spell_tile, show zm.opposite = zp from rfl, hxzp]; simp [evalSel]

end Tile.Construction.Passes.Cbp.StationLinks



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

/-- A quarter turn keeps a symmetric horizontal bound and the z coordinate. -/
theorem rotate_bounds (r : QuarterTurn) (p : Position 3) (B : ℤ)
    (h0 : -B ≤ p 0 ∧ p 0 ≤ B) (h1 : -B ≤ p 1 ∧ p 1 ≤ B) :
    (-B ≤ r.rotatePosition p 0 ∧ r.rotatePosition p 0 ≤ B) ∧
      (-B ≤ r.rotatePosition p 1 ∧ r.rotatePosition p 1 ≤ B) ∧
        r.rotatePosition p 2 = p 2 := by
  cases r <;> simp [QuarterTurn.rotatePosition] <;> omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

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

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- The source station origin of column `j` is `32 j` east of the first station. -/
theorem q6_station_coords (L j : ℕ) (hj : j < L) (p : Position 3) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 0 =
        p 0 + 32 * j ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 1 =
        p 1 ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 2 =
        p 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = j + 1 + k := ⟨L - j - 1, by omega⟩
  have e1 : j + 1 + k - 1 = j + k := by omega
  have e2 : j + k - j = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp [Tile.Construction.Prefix.PrefixReader.q6serDriver, Tile.Checker.TreeStock.pos] <;> ring

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Select.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Select.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube (receiverC_eq receiverM_eq receiverHeight_eq context_centre rotate_bounds translate_centre_eq_at)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A displacement within the cube half-width keeps the centre's block. -/
theorem blockIndex_translate_centre_wide (n : ℕ) (q v : Position 3)
    (h0 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 0 ∧ v 0 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h1 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 1 ∧ v 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h2 : -100 ≤ v 2 ∧ v 2 ≤ 100) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Position.translate v (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
            (Tile.Construction.Model.Repr.centerOff n))) =
      q := by
  rw [translate_centre_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, -, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

/-- **A SELECT-frame point of the SELECT/dispatch local box is in the receiver cube.** -/
theorem select_point_cube (context : ReceiverContext code) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -100 ≤ u 1 ∧ u 1 ≤ 34 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) +
        180)
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((context.selectFrame hcode hseed).place u) =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  set w : Position 3 :=
    Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
        receiverM code.tiles.length) + 0 -
      Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
          (receiverHeight code.tiles.length) +
        u with hw
  have heq : (context.selectFrame hcode hseed).place u =
      Position.translate (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w)
        (context.centre hcode hseed) := by
    rw [selectFrame_place, hw]
    simp only [Position.translate, map_add, map_sub]
    abel
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hA := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).1
  have e0 : w 0 = -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e1 : w 1 = -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 +
      u 1 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e2 : w 2 = 14 + u 2 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
  obtain ⟨-, hsc, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  unfold Tile.Construction.Chain.RetentionHome.Lz at hsc
  have hhz : Tile.Construction.Chain.RetentionHome.hz code.tiles.length =
      (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) := rfl
  have hrb := rotate_bounds (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) w
    (17 * Tile.Construction.Chain.RetentionHome.hz code.tiles.length + 150)
    ⟨by rw [e0]; push_cast [← hC2] at hsc; omega, by rw [e0]; omega⟩
    ⟨by rw [e1]; omega, by rw [e1]; omega⟩
  rw [heq, context_centre]
  apply blockIndex_translate_centre_wide
  · exact hrb.1
  · exact hrb.2.1
  · have hz2 : (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w) 2 = w 2 := hrb.2.2
    rw [hz2, e2]
    omega

/-- Every slot of an even CBP row lies in `[-1,31]×[-1,20]×[0,7]`. -/
theorem even_slot_box (side : Fin 4) (odd : Bool) (hodd : odd = false) (b bp : Bool)
    {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  subst hodd
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false ∈
      Tile.Construction.Chain.LiftOutBox.bfData := by
    show Tile.Construction.Family.Select.evenData side ∈ _
    fin_cases side <;> simp [Tile.Construction.Family.Select.evenData,
        Tile.Construction.Chain.LiftOutBox.bfData]
  have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
  simp only [Bool.and_eq_true] at hB
  exact Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hx

/-- **Every anchored SELECT station lies in its receiver's cube.** -/
theorem selectCube : Tile.Construction.Labels.EnvelopeInduction.SelectCube code hcode hseed := by
  rintro role ⟨context, hw, -, hodd, hframe⟩
  have hs : role.word.sender = context.receiver := by rw [hw]; rfl
  rw [hs]
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact selectWord_length context
  have hcol : role.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq role.column.isLt hbits
  have hloc : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + role.station.localPosition := by
    unfold SelectStationRole.localPosition
    rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.column.isLt]
    rfl
  have hx := even_slot_box role.side role.odd hodd role.trace.row.b role.trace.row.bp
    (x := role.station.sourceSlot) (List.getElem_mem _)
  obtain ⟨x0, x1, y0, y1, z0, z1⟩ := hx
  have hl : role.station.localPosition = role.station.sourceSlot.1 := rfl
  unfold SelectStationRole.position
  rw [hframe, hloc, hl]
  apply select_point_cube
  · simp only [Pi.add_apply, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; omega

end Tile.Construction.Select.Cube



end

end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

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

theorem at_inj (n : ℕ) (D : Position 3) {w w' : Tile.Construction.Model.Scale.Pt}
    (h : at_ n D w = at_ n D w') :
    w = w' := by
  rw [← Tile.Construction.Model.ServiceModel.centred_at n D w, h,
      Tile.Construction.Model.ServiceModel.centred_at]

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

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at at_inj)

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

theorem rotSide_inj (k : Fin 4) {u v : Tile.Construction.Model.Scale.Pt}
    (h : rotSide k u = rotSide k v) : u = v := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  fin_cases k <;> simp [rotSide] at h ⊢ <;> omega

/-- The context's lane placement is injective. -/
theorem place_inj (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q = q' := by
  rw [place_eq_at, place_eq_at] at h
  have h' := rotSide_inj _ (at_inj _ _ h)
  simp only [Prod.mk.injEq] at h'
  funext i
  fin_cases i
  · show q 0 = q' 0; omega
  · show q 1 = q' 1; omega
  · show q 2 = q' 2; omega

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

-- source: Tile.Construction.Select.Clearance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Clearance

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands Tile.Construction.Seed.Interior

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- SELECT's local origin is lane point `(0,17,0)`. -/
theorem selectFrame_lane (context : ReceiverContext code) (u : Position 3) :
    (context.selectFrame hcode hseed).place u =
      context.place (Position.translate ![0,17,0] u) := by
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val)
      u =
      Tile.Construction.Return.RetNativeJ.rotP 2 context.side u :=
    (Tile.Construction.Return.CdCoherence.rotP_tie 2 context.side (2 + context.side) htie u).symm
  have heq : (context.selectFrame hcode hseed).place u =
      context.cdPlace hcode hseed u := by
    unfold ReceiverContext.selectFrame Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
      ReceiverContext.cdPlace
    simp only
    rw [hrot]
    unfold ReceiverContext.retFrame Tile.Construction.Return.RetNativeJ.retFrame
    simp only [Position.translate, add_zero, Tile.Construction.Return.RetNativeJ.rotP_add]
    abel
  rw [heq]
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    exact_mod_cast Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C
        code.tiles.length)
  show context.place _ = _
  congr 1
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Checker.TreeStock.pos] <;>
    omega

/-- Every anchored station is its own incoming lane point, at height 16--37. -/
theorem station_lane (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) :
    role.position = context.place (Position.translate ![0,17,0] role.localPosition) := by
  unfold SelectStationRole.position
  rw [hr.2.2.2, selectFrame_lane]

end

end Tile.Construction.Select.Clearance



end

-- source: Tile.Construction.Intake.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Chain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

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

attribute [local irreducible] Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem strength_pos (l : String) : 0 < (simulator code hcode hseed).glue.strength l := by
  have h := Tile.Construction.Platform.Platform.glue_positive l
  rw [show (simulator code hcode hseed).glue = Tile.Construction.Platform.TileNumbering.glue from
    Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []]
  exact h

theorem stationOrigin_eq (L k : ℕ) (hk : k < L) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L k = colOrigin k := by
  funext i
  obtain ⟨c0,c1,c2⟩ := Tile.Construction.Intake.ReceiverCube.q6_station_coords L k hk 0
  fin_cases i
  · have := c0
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this
  · have := c1
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this
  · have := c2
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this

theorem q6Moves_eq (c : ReceiverContext code) (col : Fin c.original.bits.length) :
    c.q6Moves col = (Tile.Construction.Passes.Lift.SemanticWord.station (simulator code hcode hseed)
        (colOrigin col.val)
      (q6Run .head (c.original.bits.take col.val)).2 (c.original.bits.get col)).map (frame c) := by
  rw [← stationOrigin_eq _ _ col.isLt]
  unfold ReceiverContext.q6Moves
  simp only [q6SourcePiece,if_true,Tile.Construction.Passes.Lift.SemanticWord.station,List.map_map]
  rfl

end

end Tile.Construction.Intake.Chain



end

-- source: Tile.Construction.Select.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Intake.OwnIntakeRet

open Tile.Construction.Select.Clearance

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

theorem slotPos (r : SelectStationRole) (hodd : r.odd = false) :
    Tile.Construction.Select.RowGeom.SlotPos r.side r.station.localPosition := by
  refine ⟨r.trace.row.b,r.trace.row.bp,r.station.sourceSlot,?_,rfl⟩
  have h : r.station.sourceSlot ∈
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.trace.row.b
          r.trace.row.bp :=
    List.getElem_mem _
  simpa only [Tile.Construction.Passes.Out.OutgoingSource.cbpData,hodd,Bool.false_eq_true,
      ↓reduceIte] using h

theorem station_origin (r : SelectStationRole) :
    r.localPosition = ![32 * (r.column.val : ℤ),0,0] + r.station.localPosition := by
  unfold SelectStationRole.localPosition
  rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ r.column.isLt]
  rfl

/-- Equal anchored station positions fix both the column and the local source slot. -/
theorem anchored_position_eq (c : ReceiverContext code) (a b : SelectStationRole)
    (ha : ScriptRole hcode hseed c a) (hb : ScriptRole hcode hseed c b)
    (h : a.position = b.position) :
    a.column.val = b.column.val ∧ a.station.localPosition = b.station.localPosition := by
  rw [station_lane c a ha,station_lane c b hb] at h
  have hq := place_inj c h
  have hloc : a.localPosition = b.localPosition := by
    funext i
    have hi := congrFun hq i
    simp only [Position.translate_apply] at hi
    omega
  rw [station_origin a,station_origin b] at hloc
  have h0 := congrFun hloc 0
  have h1 := congrFun hloc 1
  have h2 := congrFun hloc 2
  simp only [Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.tail_cons,Matrix.head_cons,zero_add] at h0 h1 h2
  obtain ⟨⟨ax0,ax1,-⟩,aw,a31,-⟩ := Tile.Construction.Select.RowGeom.slotPos_range _ _
      (slotPos a ha.2.2.1)
  obtain ⟨⟨bx0,bx1,-⟩,bw,b31,-⟩ := Tile.Construction.Select.RowGeom.slotPos_range _ _
      (slotPos b hb.2.2.1)
  have hc : a.column.val = b.column.val := by
    by_contra hn
    rcases Nat.lt_or_gt_of_ne hn with hlt | hlt
    · have hb0 : b.station.localPosition 0 = -1 := by omega
      have ha0 : a.station.localPosition 0 = 31 := by omega
      rcases bw with bw | bw
      · exact bw hb0
      · apply a31
        funext i
        fin_cases i
        · simpa [Tile.Construction.Select.Select.pos] using ha0
        · have := congrFun bw 1
          simp [Tile.Construction.Select.Select.pos] at this ⊢
          omega
        · have := congrFun bw 2
          simp [Tile.Construction.Select.Select.pos] at this ⊢
          omega
    · have ha0 : a.station.localPosition 0 = -1 := by omega
      have hb0 : b.station.localPosition 0 = 31 := by omega
      rcases aw with aw | aw
      · exact aw ha0
      · apply b31
        funext i
        fin_cases i
        · simpa [Tile.Construction.Select.Select.pos] using hb0
        · have := congrFun aw 1
          simp [Tile.Construction.Select.Select.pos] at this ⊢
          omega
        · have := congrFun aw 2
          simp [Tile.Construction.Select.Select.pos] at this ⊢
          omega
  refine ⟨hc,?_⟩
  funext i
  fin_cases i <;> simp at * <;> omega

/-- A shared anchored position in the same complete row has the same full tile. -/
theorem sameRow_tile_eq (c : ReceiverContext code) (a b : SelectStationRole)
    (ha : ScriptRole hcode hseed c a) (hb : ScriptRole hcode hseed c b)
    (hpos : a.position = b.position) (hrow : a.trace.row = b.trace.row) :
    a.tile = b.tile := by
  obtain ⟨hcol,hloc⟩ := anchored_position_eq c a b ha hb hpos
  have hside : a.side = b.side := ha.2.1.trans hb.2.1.symm
  have hDa : Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd =
      Tile.Construction.Family.Select.evenData a.side := by
    rw [ha.2.2.1]; rfl
  have hDb : Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd =
      Tile.Construction.Family.Select.evenData a.side := by
    rw [hb.2.2.1,← hside]; rfl
  have hga : ((Tile.Construction.Family.Select.evenData a.side).slots a.trace.row.b
      a.trace.row.bp)[a.slot.val]? =
      some a.station.sourceSlot := by
    have h : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd).slots
        a.trace.row.b a.trace.row.bp)[a.slot.val]? = some a.station.sourceSlot :=
      List.getElem?_eq_getElem a.slot.isLt
    simpa only [hDa] using h
  have hgb : ((Tile.Construction.Family.Select.evenData a.side).slots a.trace.row.b
      a.trace.row.bp)[b.slot.val]? =
      some b.station.sourceSlot := by
    have h : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd).slots
        b.trace.row.b b.trace.row.bp)[b.slot.val]? = some b.station.sourceSlot :=
      List.getElem?_eq_getElem b.slot.isLt
    simpa only [hDb,← hrow] using h
  have hn : (((Tile.Construction.Family.Select.evenData a.side).slots a.trace.row.b
      a.trace.row.bp).map Prod.fst).Nodup :=
    Tile.Construction.Select.BondGraph.shape_pos_nodup a.side a.trace.row.b a.trace.row.bp
  have hi : a.slot.val < (((Tile.Construction.Family.Select.evenData a.side).slots
      a.trace.row.b a.trace.row.bp).map Prod.fst).length := by
    simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp hga).1
  have hidx : a.slot.val = b.slot.val := by
    apply (List.getElem?_inj hi hn).mp
    rw [List.getElem?_map,hga,List.getElem?_map,hgb]
    exact congrArg some hloc
  have hslot : a.station.sourceSlot = b.station.sourceSlot := by
    apply Option.some.inj
    exact hga.symm.trans (by rw [hidx]; exact hgb)
  have hraw : a.station.rawTile = b.station.rawTile := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile
    change (Tile.Construction.Passes.Out.OutgoingSource.cbpData a.side a.odd).tile
        a.station.sourceSlot.2.1 a.trace.row =
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData b.side b.odd).tile
          b.station.sourceSlot.2.1 b.trace.row
    rw [hDa,hDb,hrow,hslot]
  unfold SelectStationRole.tile Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      a.side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell a.side (a.odd,l))
          a.station.rawTile) =
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex b.side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell b.side (b.odd,l))
          b.station.rawTile)
  rw [ha.2.2.1,hb.2.2.1,hside,hraw]

end

end Tile.Construction.Select.PrefixGeometry



end

-- source: Tile.Construction.Intake.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.OwnIntakeRet (place_inj)

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem map_get_comp {α β : Type} (l : List α) (f : Fin l.length → β) (g : β → α)
    (hf : ∀ i, g (f i) = l.get i) : ((List.finRange l.length).map f).map g = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hf]
    rfl

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

end

end Tile.Construction.Intake.Sites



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

end

end Tile.Construction.Return.Take



end

-- source: Tile.Construction.Intake.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ForwardBoundaries

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Chain.Render

open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT headA exitT)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2}

end

end Tile.Construction.Intake.ForwardBoundaries

namespace Tile.Construction.Intake.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Prefix.ProbeState (State step)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem context_word_length (c : ReceiverContext code) :
    c.original.bits.length = c.C + 2 := by
  rw [c.word_eq]
  exact c.fields.full_length

theorem finRange_first {n : Nat} (hn : 0 < n) :
    ∃ (i : Fin n) (rest : List (Fin n)), List.finRange n = i :: rest ∧ i.val = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst n
  exact ⟨0, (List.finRange m).map Fin.succ, List.finRange_succ, rfl⟩

/-- The first intake role is the original HEAD, for every actual context. -/
theorem intake_first_role (c : ReceiverContext code)
    (i : Fin (intakeRoles hcode hseed c).length) (hi : i.val = 0) :
    IsHeadRole ((intakeRoles hcode hseed c).get i) := by
  have hn : 0 < c.original.bits.length := by rw [context_word_length]; omega
  obtain ⟨col, cols, hcols, hcol⟩ := finRange_first hn
  have hh := congrArg List.head? (q6Moves_eq (hcode := hcode) (hseed := hseed) c col)
  rw [List.head?_map, Tile.Construction.Passes.Lift.SemanticWord.station_head] at hh
  have hpos : 0 < (c.q6Moves col).length := by
    cases he : c.q6Moves col with
    | nil => simp only [he, List.head?_nil] at hh; cases hh
    | cons a rest => simp only [he, List.length_cons]; omega
  obtain ⟨idx, idxs, hidxs, hidx⟩ := finRange_first hpos
  have hlist : ∃ rest, intakeRoles hcode hseed c =
      (ReceiverRole.q6 col idx) :: rest := by
    simp only [intakeRoles, hcols, List.flatMap_cons, hidxs, List.map_cons,
      List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hlist⟩ := hlist
  have he : (intakeRoles hcode hseed c).get i = .q6 col idx := by
    simp only [List.get_eq_getElem, hi, hlist, List.getElem_cons_zero]
  rw [he]
  exact ⟨hcol, hidx⟩

end

end Tile.Construction.Intake.Parents



end

-- source: Tile.Construction.Intake.DeliveryGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame HandoffTarget)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz)

open Tile.Construction.Model.ServiceInstallLayout (sideStep destination incoming opp exitSide)

variable {code : CanonicalTargetCode 2}

/-- **LanePlace.** The first native frame of a receiver context places every local point at its
lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (incoming c.receiver c.side) v 0
  rw [show Position.translate v (0 : Position 3) = v from add_zero v] at h
  show Position.translate (c.place 0) _ = Tile.Construction.Intake.Lane.laneCell _ _ v
  rw [h]
  show c.place 0 + _ = Tile.Construction.Family.FamNativeIntake.laneRot _ v + c.place 0
  rw [add_comm]
  rfl

variable {hcode : code.Valid} {hseed : code.seed.length = 1}

end Tile.Construction.Intake.DeliveryGeometry



end

-- source: Tile.Construction.Progress.CaseEntrySf
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySf

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem prefixColumn_bp (role : SelectStationRole) (j : Nat) (hj : j < role.column.val) :
    role.trace.writtenPrefix[j]? = some (prefixColumn role j hj).row.bp :=
  (Classical.choose_spec (prefixColumn_exists role j hj)).2.1

/-- The complete output history is retained, so each column belongs to the same option path. -/
theorem prefixColumn_writtenPrefix (role : SelectStationRole) (j : Nat)
    (hj : j < role.column.val) :
    (prefixColumn role j hj).writtenPrefix = role.trace.writtenPrefix.take j :=
  (Classical.choose_spec (prefixColumn_exists role j hj)).1

/-- A positive finite range starts at zero. -/
theorem finRange_first {n : Nat} (hn : 0 < n) :
    ∃ (j : Fin n) (rest : List (Fin n)), List.finRange n = j :: rest ∧ j.val = 0 := by
  cases n with
  | zero => omega
  | succ n => exact ⟨0, (List.finRange n).map Fin.succ, List.finRange_succ, rfl⟩

/-- The prospective role list begins with column zero, slot zero. -/
theorem rolesThroughTake_first (take : SelectStationRole) (hcol : 0 < take.column.val) :
    ∃ (r : SelectStationRole) (rest : List SelectStationRole),
      rolesThroughTake take = r :: rest ∧ r.column.val = 0 ∧ r.slot.val = 0 := by
  obtain ⟨j,js,hjs,hj⟩ := finRange_first hcol
  let tr := prefixColumn take j.val j.isLt
  have hn : 0 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
      tr.row.b tr.row.bp).length := by
    obtain ⟨y,hy,-⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good take.side take.odd).head
      tr.row.b tr.row.bp
    by_contra h
    have he : (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
        tr.row.b tr.row.bp = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he] at hy
    simp only [List.head?_nil, reduceCtorEq] at hy
  obtain ⟨i,is,his,hi⟩ := finRange_first hn
  refine ⟨prefixStation take j.val j.isLt i,
    is.map (prefixStation take j.val j.isLt) ++
      (js.flatMap (priorColumnRoles take) ++ currentColumnRoles take), ?_, hj, hi⟩
  simp only [rolesThroughTake, hjs, List.flatMap_cons, priorColumnRoles, tr, his,
    List.map_cons, List.cons_append, List.append_assoc]

/-- An empty-input installed path emits nothing and keeps its control. -/
theorem outputPath_nil {D : Tile.Construction.Select.Select.Data} {s t : Nat} {out : List Bool}
    (h : Tile.Construction.Select.PrefixEffect.OutputPath D s [] out t) : out = [] ∧ s = t := by
  cases h
  exact ⟨rfl,rfl⟩

/-- Two consecutive columns that retain the same complete output history have
matching control states. This uses option functionality, not output-only station aliases. -/
theorem column_state_join (side : Fin 4) (odd : Bool) (hW :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).WF) (word : List Bool) (j : Nat)
    (hj : j < word.length) (hnext : j + 1 < word.length)
    (a : SelectColumn side odd word ⟨j,hj⟩)
    (b : SelectColumn side odd word ⟨j+1,hnext⟩)
    (hout : b.writtenPrefix = a.writtenPrefix ++ [a.row.bp]) :
    b.row.s = a.row.t := by
  have hpath := b.path
  rw [List.take_succ_eq_append_getElem hj] at hpath
  obtain ⟨o₁,o₂,u,ho,P₁,P₂⟩ := Tile.Construction.Select.PrefixStations.outputPath_split _ _ hpath
  cases P₂ with
  | cons _ _ _ out _ r hr hs hb hk hn =>
    obtain ⟨ho0,hend⟩ := outputPath_nil hn
    have hlen : a.writtenPrefix.length = o₁.length := by rw [a.path.length, P₁.length]
    have hp := List.append_inj (hout.symm.trans (by simpa only [ho0] using ho)) hlen
    have hstate := Tile.Construction.Return.Take.outputPath_unique hW a.path P₁ hp.1
    have hbp : r.bp = a.row.bp := by exact (List.cons.inj hp.2).1.symm
    have hrow : r = a.row := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop
      a.row r a.row_mem hr (hs.trans (hstate.symm.trans a.source_eq.symm))
      (hb.trans a.read_eq.symm) hbp
    exact b.source_eq.trans (hend.symm.trans (congrArg Tile.Construction.Select.Select.Row.t hrow))

theorem columnTrace_of_lt (take : SelectStationRole) (j : Nat) (hj : j < take.column.val) :
    columnTrace take j (Nat.le_of_lt hj) = prefixColumn take j hj := by
  simp only [columnTrace, dif_pos hj]

theorem columnTrace_last (take : SelectStationRole) :
    columnTrace take take.column.val le_rfl = take.trace := by
  simp only [columnTrace, dif_neg (Nat.lt_irrefl _)]

/-- Every selected column retains the complete emitted prefix of the final TAKE. -/
theorem columnTrace_writtenPrefix (take : SelectStationRole) (j : Nat)
    (hj : j ≤ take.column.val) :
    (columnTrace take j hj).writtenPrefix = take.trace.writtenPrefix.take j := by
  by_cases hlt : j < take.column.val
  · simpa only [columnTrace, dif_pos hlt] using prefixColumn_writtenPrefix take j hlt
  · have he : j = take.column.val := le_antisymm hj (Nat.le_of_not_gt hlt)
    subst j
    rw [columnTrace_last]
    have hlen : take.trace.writtenPrefix.length = take.column.val := by
      rw [take.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact (List.take_of_length_le (Nat.le_of_eq hlen)).symm

/-- Consecutive retained columns are consecutive states of the same installed path. -/
theorem columnTrace_join (take : SelectStationRole) (hodd : take.odd = false)
    (j : Nat) (hj : j < take.column.val) :
    (columnTrace take (j+1) (Nat.succ_le_iff.mpr hj)).row.s =
      (columnTrace take j (Nat.le_of_lt hj)).row.t := by
  apply column_state_join take.side take.odd
    (by rw [hodd]; exact Tile.Construction.Select.ExitTake.evenData_wf take.side)
    take.word.bits j (lt_trans hj take.column.isLt)
    (lt_of_le_of_lt (Nat.succ_le_iff.mpr hj) take.column.isLt)
  rw [columnTrace_writtenPrefix, columnTrace_writtenPrefix]
  have hjout : j < take.trace.writtenPrefix.length := by
    rw [take.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt take.column.isLt)]
    exact hj
  rw [List.take_succ_eq_append_getElem hjout]
  have hb := prefixColumn_bp take j hj
  rw [List.getElem?_eq_getElem hjout] at hb
  rw [columnTrace_of_lt, Option.some.inj hb]

/-- Every retained column is nonempty, by the installed launch slot. -/
theorem columnMoves_pos (take : SelectStationRole) (j : Fin (take.column.val+1)) :
    0 < (columnMoves take j).length := by
  unfold columnMoves Tile.Construction.Passes.Cbp.StationLinks.stationMoves
  rw [List.length_map]
  obtain ⟨y,hy,-⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good take.side take.odd).head
    (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.b
    (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.bp
  by_contra hn
  have he : (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
      (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.b
      (columnTrace take j.val (Nat.lt_succ_iff.mp j.isLt)).row.bp = [] :=
    List.length_eq_zero_iff.mp (by omega)
  simp only [he, List.head?_nil, reduceCtorEq] at hy

/-- All full columns through the final TAKE form one serial chain. -/
theorem fullColumns_serial (take : SelectStationRole) (hodd : take.odd = false) :
    Tile.Construction.Intake.DeliveryLinks.Serial ((List.finRange (take.column.val+1)).flatMap
        (columnMoves take)) := by
  refine (Tile.Construction.Passes.Fup.Links.serial_flatMap_succ take.column.val (columnMoves take)
    (fun j => Tile.Construction.Passes.Cbp.StationLinks.station_serial take.side take.odd take.frame
        take.frame_eq
      take.word.bits.length j.val _)
    (fun j => List.ne_nil_of_length_pos (columnMoves_pos take j)) ?_).1
  intro j a b ha hb
  have h₁ := columnMoves_pos take j.castSucc
  have h₂ := columnMoves_pos take j.succ
  have hg₁ : (columnMoves take j.castSucc)[(columnMoves take j.castSucc).length-1]'(by omega) =
      a := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
    exact Option.some.inj ha
  have hg₂ : (columnMoves take j.succ)[0]'h₂ = b := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h₂] at hb
    exact Option.some.inj hb
  rw [← hg₁, ← hg₂]
  exact Tile.Construction.Passes.Cbp.StationLinks.column_seam take.side take.odd take.frame
      take.frame_eq
    take.word.bits.length j.val (lt_of_le_of_lt (Nat.succ_le_iff.mpr j.isLt) take.column.isLt)
    _ _ (columnTrace_join take hodd j.val j.isLt) h₁ h₂

/-- Enumerating a list by its finite indices preserves its mapped contents. -/
theorem map_finRange_get {α β : Type*} (l : List α) (f : α → β) :
    (List.finRange l.length).map (fun i : Fin l.length => f (l.get i)) = l.map f := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_finRange, List.get_eq_getElem]
    rfl

/-- Finite indices through a cut enumerate precisely the corresponding list prefix. -/
theorem map_finRange_take {α β : Type*} (l : List α) (f : α → β)
    (k : Nat) (hk : k ≤ l.length) :
    (List.finRange k).map (fun i : Fin k => f (l.get ⟨i.val,Nat.lt_of_lt_of_le i.isLt hk⟩)) =
      (l.map f).take k := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_take,
      Nat.min_eq_left hk]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_take, List.get_eq_getElem]
    rfl

/-- A completed earlier role column is exactly its positioned station list. -/
theorem entryScript_priorColumn (take : SelectStationRole) (j : Fin take.column.val) :
    entryScript (priorColumnRoles take j) = columnMoves take j.castSucc := by
  let tr := prefixColumn take j.val j.isLt
  let f := fun slot : Tile.Construction.Select.Select.Slot =>
    (take.frame.place (Position.translate
        (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin take.side take.odd
            take.word.bits.length j.val)
        slot.1),
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          take.side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell take.side
            (take.odd,l))
          ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).tile slot.2.1
              tr.row)))
  have he := map_finRange_get
    ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots tr.row.b
        tr.row.bp) f
  calc
    entryScript (priorColumnRoles take j) =
        (List.finRange ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side
            take.odd).slots
          tr.row.b tr.row.bp).length).map (fun i => f
            (((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
                tr.row.b tr.row.bp).get i)) := by
      unfold entryScript priorColumnRoles
      rw [List.map_map]
      rfl
    _ = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots tr.row.b
        tr.row.bp).map f := he
    _ = columnMoves take j.castSucc := by
      unfold columnMoves
      simp only [Fin.val_castSucc]
      rw [columnTrace_of_lt take j.val j.isLt]
      rfl

/-- The roles in the TAKE column enumerate its positioned station prefix. -/
theorem entryScript_currentColumn (take : SelectStationRole) :
    entryScript (currentColumnRoles take) =
      (columnMoves take (Fin.last take.column.val)).take (take.slot.val+1) := by
  let f := fun slot : Tile.Construction.Select.Select.Slot =>
    (take.frame.place (Position.translate
        (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin take.side take.odd
            take.word.bits.length
          take.column.val) slot.1),
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          take.side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell take.side
            (take.odd,l))
          ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).tile slot.2.1
              take.trace.row)))
  have he := map_finRange_take
    ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots take.trace.row.b
        take.trace.row.bp)
    f (take.slot.val+1) (Nat.succ_le_iff.mpr take.slot.isLt)
  calc
    entryScript (currentColumnRoles take) =
        (List.finRange (take.slot.val+1)).map (fun i => f
          (((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
            take.trace.row.b take.trace.row.bp).get
              ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_iff.mpr take.slot.isLt)⟩)) := by
      unfold entryScript currentColumnRoles
      rw [List.map_map]
      rfl
    _ = (((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
      take.trace.row.b take.trace.row.bp).map f).take (take.slot.val+1) := he
    _ = (columnMoves take (Fin.last take.column.val)).take (take.slot.val+1) := by
      congr 1
      unfold columnMoves
      simp only [Fin.val_last,columnTrace_last]
      rfl

/-- The prescribed physical list is a prefix of all full columns through the TAKE. -/
theorem entryScript_throughTake_prefix (take : SelectStationRole) :
    ∃ k, entryScript (rolesThroughTake take) =
      ((List.finRange (take.column.val+1)).flatMap (columnMoves take)).take k := by
  let prior := entryScript ((List.finRange take.column.val).flatMap (priorColumnRoles take))
  have hprior : prior = (List.finRange take.column.val).flatMap
      (fun j => columnMoves take j.castSucc) := by
    simp only [prior, entryScript, List.map_flatMap]
    congr 1
    funext j
    exact entryScript_priorColumn take j
  have hfull : (List.finRange (take.column.val+1)).flatMap (columnMoves take) =
      prior ++ columnMoves take (Fin.last take.column.val) := by
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hprior]
  refine ⟨prior.length + (take.slot.val+1), ?_⟩
  rw [hfull, List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [← entryScript_currentColumn]
  simp only [rolesThroughTake, entryScript, List.map_append, prior]

/-- Every prescribed move links positively to its predecessor in the physical list. -/
theorem rolesThroughTake_serial (take : SelectStationRole) (hodd : take.odd = false) :
    Tile.Construction.Intake.DeliveryLinks.Serial (entryScript (rolesThroughTake take)) := by
  obtain ⟨k,hk⟩ := entryScript_throughTake_prefix take
  rw [hk]
  exact (fullColumns_serial take hodd).take k

end

end Tile.Construction.Progress.CaseEntrySf



end

-- source: Tile.Construction.Intake.PreEntryScript
section

set_option autoImplicit false

namespace Tile.Construction.Intake.PreEntryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseClaimNoEntry

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Shared installed labels give the positive simulator bond required by a script. -/
theorem shared_link {a b : PhysicalMove 3 String} (h : Shared a b) :
    Tile.Construction.Intake.Chain.Link hcode hseed a b := by
  obtain ⟨e, hp, l, hl, hr⟩ := h
  refine ⟨e, hp, (GluePhysics.bond_pos_iff _ _ _).mpr ?_⟩
  exact ⟨l, hl, hr, Tile.Construction.Intake.Chain.strength_pos l⟩

/-- Splice two chains sharing exactly their boundary entry. -/
theorem chain_splice {α : Type*} {R : α → α → Prop} (l : List α) (x : α) (r : List α)
    (hl : List.IsChain R (l ++ [x])) (hr : List.IsChain R (x :: r)) :
    List.IsChain R (l ++ x :: r) := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hl ⊢
      exact ⟨hl.1, hr⟩
    | cons b l =>
      simp only [List.cons_append, List.isChain_cons_cons] at hl ⊢
      exact ⟨hl.1, ih hl.2⟩

/-- Normalize the existing role list to its actual physical source schedules. -/
theorem script_eq (c : ReceiverContext code) (lu : SelectStationRole) :
    preEntryScript hcode hseed c lu = (c.centre hcode hseed, c.claimTile) ::
      (c.retMoves hcode hseed ++ c.cdMoves hcode hseed ++ [(lu.position, lu.tile)]) := by
  unfold preEntryScript preEntryRoles
  simp only [List.map_cons, List.map_append]
  rw [Tile.Construction.Intake.Sites.map_get_comp (c.retMoves hcode hseed)
    (fun i => ReceiverRole.ret i) ReceiverRole.move (fun _ => rfl),
    Tile.Construction.Intake.Sites.map_get_comp (c.cdMoves hcode hseed)
    (fun i => ReceiverRole.cd i) ReceiverRole.move (fun _ => rfl)]
  rfl

end

end Tile.Construction.Intake.PreEntryScript



end

-- source: Tile.Construction.Select.SeamReification
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamReification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

open Tile.Checker.TreeStock (pos)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2}

/-- The suffix-indexed station origin rebases the first station to `0`. -/
theorem stationOrigin_zero {L : Type} (driver : Tile.Construction.Passes.Driver.Driver 3 L)
    (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin driver len 0 = 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [Nat.sub_zero]
  funext i
  simp [Position.translate]

/-- The first element of the odd HEAD station piece is the reader LU at `(-1,1,1)`. -/
theorem stationPiece_head (b : Bool) :
    (Tile.Construction.Prefix.Station.stationPiece true .head b)[0]? =
      some (pos (-1) 1 1, Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head
          b .lu) := by
  have hr : 0 < (Tile.Construction.Prefix.PrefixStructuralReader.readerPiece true .head
      b).length := by
    simp [Tile.Construction.Prefix.PrefixStructuralReader.readerPiece]
  have hn : 0 < (Tile.Construction.Prefix.Station.nativePiece true .head b).length := by
    unfold Tile.Construction.Prefix.Station.nativePiece
    simp only [List.length_append]
    omega
  unfold Tile.Construction.Prefix.Station.stationPiece
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left hn]
  unfold Tile.Construction.Prefix.Station.nativePiece
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left hr]
  rfl

/-- The reader LU of the odd HEAD does not read the bit. -/
theorem readerTile_lu_head (b : Bool) :
    Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head b .lu =
      Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu := by
  cases b <;> rfl

/-- A receiver's original word is nonempty (its delivered word has length `C + 2`). -/
theorem bits_pos (r : ReceiverContext code) : 0 < r.original.bits.length := by
  rw [r.word_eq]
  have h := r.fields.full_length
  change r.fields.word.length = _ at h
  rw [h]
  omega

/-- **`Q6FirstMove`** (the source analysis §7.3): the Q6 role at column `0`, index `0`, moves to the
HEAD site with the HEAD tile. -/
theorem q6FirstMove (hcode : code.Valid) (hseed : code.seed.length = 1) (r : ReceiverContext code) :
    ∃ (column : Fin r.original.bits.length) (index : Fin (r.q6Moves column).length),
      column.val = 0 ∧ index.val = 0 ∧
      (ReceiverRole.q6 column index : ReceiverRole hcode hseed r).move =
        (r.headPosition, AuthSource.receiverHeadTile r) := by
  have h0 : 0 < r.original.bits.length := bits_pos r
  let column : Fin r.original.bits.length := ⟨0, h0⟩
  have hmoves : r.q6Moves column =
      (Tile.Construction.Prefix.Station.stationPiece true .head (r.original.bits.get column)).map
        (fun qt => (r.place
                    (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
            Tile.Construction.Prefix.PrefixReader.q6serDriver r.original.bits.length 0) qt.1),
          Tile.Construction.Frames.Frozen.tile r.turn
              (Tile.Construction.Prefix.Spelling.physicalSpell qt.2))) := by
    unfold ReceiverContext.q6Moves
    simp only [q6SourcePiece, if_true, List.map_map]
    rfl
  have hhead := stationPiece_head (r.original.bits.get column)
  have hlen : 0 < (r.q6Moves column).length := by
    rw [hmoves, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hhead).1
  refine ⟨column, ⟨0, hlen⟩, rfl, rfl, ?_⟩
  show (r.q6Moves column).get ⟨0, hlen⟩ = _
  rw [List.get_eq_getElem, List.getElem_eq_iff]
  show (r.q6Moves column)[0]? = some (r.headPosition, AuthSource.receiverHeadTile r)
  rw [hmoves, List.getElem?_map, hhead, Option.map_some, stationOrigin_zero, readerTile_lu_head]
  show some (r.place (0 + pos (-1) 1 1), _) = _
  rw [zero_add]
  rfl

end

end Tile.Construction.Select.SeamReification



end

-- source: Tile.Construction.Intake.DesiredTakeContinuation
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DesiredTakeContinuation

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.Chain Tile.Construction.Progress.ColoredOneStep

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem chosen_roles_native (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    ∀ r ∈ Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take,
        ScriptRole hcode hseed c r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj.2
    simpa only [ScriptRole, Tile.Construction.Progress.CaseEntrySf.prefixStation] using hrole
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    simpa only [ScriptRole, Tile.Construction.Progress.CaseEntrySf.currentStation] using hrole

/-- Equal sites in this single coherent option path carry the same installed row. -/
theorem chosen_select_functional (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    ∀ r ∈ Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take,
      ∀ r' ∈ Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take,
        r.position = r'.position → r.tile = r'.tile := by
  intro r hr r' hr' hpos
  have ha := chosen_roles_native c take hrole r hr
  have hb := chosen_roles_native c take hrole r' hr'
  have hc := (Tile.Construction.Select.PrefixGeometry.anchored_position_eq c r r' ha hb hpos).1
  have hrow : r.trace.row = r'.trace.row := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨j, hj⟩ := List.mem_flatMap.mp hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj.2
      rcases List.mem_append.mp hr' with hr' | hr'
      · obtain ⟨j', hj'⟩ := List.mem_flatMap.mp hr'
        obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hj'.2
        change j.val = j'.val at hc
        have he : j = j' := Fin.ext hc
        subst j'
        rfl
      · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hr'
        change j.val = take.column.val at hc
        exact False.elim (Nat.ne_of_lt j.isLt hc)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      rcases List.mem_append.mp hr' with hr' | hr'
      · obtain ⟨j', hj'⟩ := List.mem_flatMap.mp hr'
        obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hj'.2
        change take.column.val = j'.val at hc
        exact False.elim (Nat.ne_of_lt j'.isLt hc.symm)
      · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hr'
        rfl
  exact Tile.Construction.Select.PrefixGeometry.sameRow_tile_eq c r r' ha hb hpos hrow

/-- The chosen SELECT block is internally consistent; arbitrary alternate paths are not used. -/
theorem select_consistent (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    SiteConsistent (entryScript (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake
        take)) := by
  intro a ha b hb hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
  exact chosen_select_functional c take hrole r hr r' hr' hp

open Tile.Construction.Progress.CaseClaimNoEntry

theorem receiverRoles_moves (c : ReceiverContext code) :
    (receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move =
      intakeScript hcode hseed c ++ c.retMoves hcode hseed ++ c.cdMoves hcode hseed := by
  simp only [receiverRoles, List.map_append, intakeScript]
  rw [Tile.Construction.Intake.Sites.map_get_comp (c.retMoves hcode hseed)
    ReceiverRole.ret ReceiverRole.move (fun _ => rfl),
    Tile.Construction.Intake.Sites.map_get_comp (c.cdMoves hcode hseed)
    ReceiverRole.cd ReceiverRole.move (fun _ => rfl)]

theorem desiredList_eq (c : ReceiverContext code) (take : SelectStationRole) :
    desiredList (hcode := hcode) (hseed := hseed) c take =
      (receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move ++
        entryScript (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take) := by
  rw [receiverRoles_moves]
  simp only [desiredList, List.append_assoc]

theorem consistent (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    SiteConsistent (desiredList (hcode := hcode) (hseed := hseed) c take) := by
  rw [desiredList_eq]
  intro a ha b hb hp
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp hb with hb | hb
    · exact receiver_consistent c a ha b hb hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
      exact False.elim (Tile.Construction.Select.OwnClearance.station_ne_receiver c s
        (chosen_roles_native c take hrole s hs) r hp.symm)
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      exact False.elim (Tile.Construction.Select.OwnClearance.station_ne_receiver c s
        (chosen_roles_native c take hrole s hs) r hp)
    · exact select_consistent c take hrole a ha b hb hp

theorem cube (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    ∀ a ∈ desiredList (hcode := hcode) (hseed := hseed) c take,
      Tile.Construction.Progress.FiniteEnvelope.InCube code c.receiver a.1 := by
  rw [desiredList_eq]
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact Tile.Construction.Intake.ReceiverCube.receiverCube c r
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have hn := chosen_roles_native c take hrole r hr
    have hc := Tile.Construction.Select.Cube.selectCube r ⟨c, hn⟩
    have hs : r.word.sender = c.receiver := by rw [hn.1]; rfl
    simpa only [Tile.Construction.Progress.FiniteEnvelope.InCube, hs] using hc

theorem intake_ends_claim (c : ReceiverContext code) :
    ∃ front : List Move, intakeScript hcode hseed c = front ++
        [(c.centre hcode hseed,c.claimTile)] := by
  simp only [intakeScript, intakeRoles, List.map_append, List.map_cons, List.map_nil]
  exact ⟨_, rfl⟩

theorem link_sLink {a b : Move} (h : Link hcode hseed a b) :
    Tile.Construction.Intake.DeliveryLinks.SLink a b := by
  obtain ⟨e, hp, hb⟩ := h
  exact ⟨e, hp, by simpa only [Tile.Construction.Platform.Construction.simulator_glue] using hb⟩

/-- The two splices are at the very same claim tile and the chosen prefix's own LU. -/
theorem serial (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) (hcol : 0 < take.column.val) :
    Tile.Construction.Intake.DeliveryLinks.Serial (desiredList (hcode := hcode) (hseed := hseed) c
        take) := by
  obtain ⟨lu, tail, hs, hc, hi⟩ := Tile.Construction.Progress.CaseEntrySf.rolesThroughTake_first
      take hcol
  have hlu0 := chosen_roles_native c take hrole lu (by rw [hs]; exact List.mem_cons_self)
  have hlu : IsEntryRole hcode hseed c lu :=
    ⟨hlu0.1,hlu0.2.1,hlu0.2.2.1,hlu0.2.2.2,hc,hi⟩
  have hselect : List.IsChain Tile.Construction.Intake.DeliveryLinks.SLink
      ((lu.position,lu.tile) :: entryScript tail) := by
    have hh := Tile.Construction.Progress.CaseEntrySf.rolesThroughTake_serial take hrole.2.2.1
    have hh' := List.isChain_iff_getElem.mpr hh
    simpa only [entryScript, hs, List.map_cons] using hh'
  have hpre := (Tile.Construction.Intake.PreEntryScript.script_chain c lu hlu).imp
    (fun _ _ h => link_sLink (hcode := hcode) (hseed := hseed)
      (Tile.Construction.Intake.PreEntryScript.shared_link (hcode := hcode) (hseed := hseed) h))
  rw [Tile.Construction.Intake.PreEntryScript.script_eq] at hpre
  have hpre' : List.IsChain Tile.Construction.Intake.DeliveryLinks.SLink
      (((c.centre hcode hseed,c.claimTile) :: (c.retMoves hcode hseed ++ c.cdMoves hcode hseed)) ++
        [(lu.position,lu.tile)]) := by
    simpa only [List.cons_append, List.append_assoc] using hpre
  have hm := Tile.Construction.Intake.PreEntryScript.chain_splice
    ((c.centre hcode hseed,c.claimTile) :: (c.retMoves hcode hseed ++ c.cdMoves hcode hseed))
    (lu.position,lu.tile) (entryScript tail) hpre' hselect
  obtain ⟨front,hfront⟩ := intake_ends_claim c
  have hint : List.IsChain Tile.Construction.Intake.DeliveryLinks.SLink
      (front ++ [(c.centre hcode hseed,c.claimTile)]) := by
    rw [← hfront]
    exact (Tile.Construction.Intake.Parents.intake_chain c).imp (fun _ _ h => link_sLink h)
  have hall := Tile.Construction.Intake.PreEntryScript.chain_splice front
      (c.centre hcode hseed,c.claimTile)
    (c.retMoves hcode hseed ++ c.cdMoves hcode hseed ++
      ((lu.position,lu.tile) :: entryScript tail)) hint
    (by simpa only [List.cons_append, List.append_assoc] using hm)
  have hd : List.IsChain Tile.Construction.Intake.DeliveryLinks.SLink
      (desiredList (hcode := hcode) (hseed := hseed) c take) := by
    simpa only [desiredList, hfront, entryScript, hs, List.map_cons,
      List.append_assoc, List.singleton_append] using hall
  exact List.isChain_iff_getElem.mp hd

theorem headRole_move (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hr : IsHeadRole r) :
    r.move = Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length c.receiver
        c.side := by
  obtain ⟨col,i,hcol,hi,he⟩ := Tile.Construction.Select.SeamReification.q6FirstMove hcode hseed c
  cases r with
  | q6 col' i' =>
    have hc : col' = col := Fin.ext (hr.1.trans hcol.symm)
    subst col'
    have hit : i' = i := Fin.ext (hr.2.trans hi.symm)
    subst i'
    exact he
  | _ => exact hr.elim

/-- HEAD is the first full tile, irrespective of its present occupancy. -/
theorem head_first (c : ReceiverContext code) (take : SelectStationRole) :
    (desiredList (hcode := hcode) (hseed := hseed) c take).head? =
      some (Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length c.receiver
          c.side) := by
  have hn : intakeRoles hcode hseed c ≠ [] := by
    intro he
    have hm : (ReceiverRole.claim : ReceiverRole hcode hseed c) ∈ intakeRoles hcode hseed c := by
      simp [intakeRoles]
    rw [he] at hm
    exact List.not_mem_nil hm
  cases he : intakeRoles hcode hseed c with
  | nil => exact False.elim (hn he)
  | cons r rs =>
    have hr := Tile.Construction.Intake.Parents.intake_first_role c ⟨0,by rw [he]; simp⟩ rfl
    have hr' : IsHeadRole r := by
        simpa only [List.get_eq_getElem, he, List.getElem_cons_zero] using hr
    simp only [desiredList, intakeScript, he, List.map_cons, List.cons_append, List.head?_cons]
    exact congrArg some (headRole_move c r hr')

/-- A syntactic HEAD/rest split of the exact list. -/
theorem head_split (c : ReceiverContext code) (take : SelectStationRole) :
    ∃ rest : List Move, desiredList (hcode := hcode) (hseed := hseed) c take =
      Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length c.receiver c.side ::
          rest := by
  have hh := head_first (hcode := hcode) (hseed := hseed) c take
  cases he : desiredList (hcode := hcode) (hseed := hseed) c take with
  | nil => simp only [he, List.head?_nil, reduceCtorEq] at hh
  | cons a rest =>
    have ha : a = Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length c.receiver
        c.side := by
      simpa only [he, List.head?_cons, Option.some.injEq] using hh
    exact ⟨rest, congrArg (fun a => a :: rest) ha⟩

end

end Tile.Construction.Intake.DesiredTakeContinuation



end

-- source: Tile.Construction.Seed.DesiredReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Seed.DesiredReceiver

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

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

/-- The context's launch parent is the literal native gate position. -/
theorem context_gatePosition (branch : Fin 4) (futureHead : EntryRef) :
    (context (hcode := hcode) (hseed := hseed) branch futureHead).gatePosition=
      seedQ6GatePosition code hseed branch := by
  change Tile.Construction.Intake.Lane.laneCell code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming
      (Tile.Construction.Model.ServiceInstallLayout.destination
          ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx branch))
      (Tile.Construction.Model.ServiceInstallLayout.receivingSide
          ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx
          branch))) _=_
  rw [Tile.Construction.Model.ServiceInstallLayout.incoming_destination,
      Tile.Construction.Intake.Lane.laneCell_gate _ _ rfl rfl rfl]
  exact (Tile.Construction.Native.SeedGate.seed_gate_position_eq code hseed branch).symm

/-- The native centre decoder identifies the unique singleton target seed
entry through the already checked seed representation. -/
theorem seed_centre_identifies {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed x)
          (Tile.Construction.Model.Repr.centerOff code.tiles.length))=some tau)
    (hd : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf tau=some
        u) :
    x=(nativeSeedInput code hseed).origin ∧ u=code.tileOfId
        (nativeSeedInput code hseed).tileId := by
  have hw : Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness code hcode hseed
      (simulator code hcode hseed).seedState x u := .seed tau (by
        rw [Blocks.extract_apply,Tile.Construction.Invariant.RootOwnership.layout_center]
        exact hp) hd
  have hr := hw.represented_eq
  rw [Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw] at hr
  have hs := Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed).seed=(code.system hcode).seed at hs
  rw [hs,CanonicalTargetCode.system_seed] at hr
  obtain ⟨entry,hentry,hx,hu⟩ := CanonicalTargetCode.decodeSeed_eq_some hr
  rw [(nativeSeedInput code hseed).seed_eq,List.mem_singleton] at hentry
  subst entry
  exact ⟨hx.symm,hu.symm⟩

end

end Tile.Construction.Seed.DesiredReceiver



end

-- source: Tile.Construction.Seed.ReceiverAmbient
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ReceiverAmbient

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Seed.DesiredReceiver (context)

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

theorem compatible (cert : LineageCertificate code hcode hseed G alpha)
    (branch : Fin 4) (futureHead : EntryRef)
    (hy : alpha.1 (seedQ6Receiver code hseed branch)=none)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take) :
    Tile.Construction.Progress.FirstMissing.Compatible G.1
      (Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
          (hseed := hseed)
        (context (hcode := hcode) (hseed := hseed) branch futureHead) take) := by
  intro a ha
  exact Or.inl (vacant cert branch futureHead hy take htake a ha)

end

end Tile.Construction.Seed.ReceiverAmbient



end

-- source: Tile.Construction.Seed.Delivery
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Delivery

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryScript

open Tile.Construction.Seed.DesiredReceiver (context)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
    Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- The literal seed gate is directly below this context's HEAD. -/
theorem head_gate_position (branch : Fin 4) (futureHead :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    Position.translate Tile.Checker.TreeStock.zm.step
      (Tile.Construction.Progress.CaseNoHead.headSite code.tiles.length
          (seedQ6Receiver code hseed branch)
        (context (hcode := hcode) (hseed := hseed) branch futureHead).side)=
      seedQ6GatePosition code hseed branch := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  have ht : Tile.Construction.Family.OwnedFrame.turnJ c.firstFrame.turn
      Tile.Checker.TreeStock.zm=Tile.Checker.TreeStock.zm := by
    fin_cases branch <;> rfl
  have hp := Tile.Construction.Intake.DeliveryLinks.place_step c.firstFrame
    (Tile.Checker.TreeStock.pos (-1) 1 1) Tile.Checker.TreeStock.zm
  rw [ht,Tile.Construction.Intake.DeliveryGeometry.firstFrame_place,
      Tile.Construction.Intake.DeliveryGeometry.firstFrame_place] at hp
  have hl : Position.translate Tile.Checker.TreeStock.zm.step (Tile.Checker.TreeStock.pos (-1) 1 1)=
      Tile.Checker.TreeStock.pos (-1) 1 0 := by decide
  rw [hl] at hp
  exact hp.symm.trans (Tile.Construction.Seed.DesiredReceiver.context_gatePosition branch
      futureHead)

/-- The initialized full gate tile makes a positive link to the HEAD. -/
theorem gate_head_link (branch : Fin 4) (futureHead :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    Tile.Construction.Intake.DeliveryLinks.SLink
      (seedQ6GatePosition code hseed branch,Tile.Construction.Native.KeyData.tdnGate
          (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false)
      (headEntry code.tiles.length (seedQ6Receiver code hseed branch)
        (context (hcode := hcode) (hseed := hseed) branch futureHead).side) := by
  obtain ⟨g,hgate,hreader⟩ := Tile.Construction.Native.SeedGate.native_gate_odd_reader_port
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
  apply Tile.Construction.Intake.DeliveryLinks.sLink_of_port Tile.Checker.TreeStock.zm
      (head_gate_position branch futureHead) g
  · change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Model.ServiceInstallLayout.opp
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)+2)
      (Tile.Construction.Prefix.Spelling.physicalSpell
          (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu))
      Tile.Checker.TreeStock.zm=some g
    have ht : Tile.Construction.Model.ServiceInstallLayout.opp
        (Tile.Construction.Seed.MacroSeedLane.sideIdx
        branch)+2=Tile.Construction.Seed.MacroSeedLane.sideIdx branch := by
      fin_cases branch <;> rfl
    rw [ht]
    exact hreader
  · exact hgate

/-- Serial list parents can be assembled while the list and its first
entry are abstract, avoiding expansion of the literal native word. -/
theorem parents_of_serial_head (script : List Tile.Construction.Intake.DeliveryLinks.Move)
    (head gate : Tile.Construction.Intake.DeliveryLinks.Move)
        (hs : Tile.Construction.Intake.DeliveryLinks.Serial script)
    (hh : script.head?=some head) (hg : G.1 gate.1=some gate.2)
    (hl : Tile.Construction.Intake.DeliveryLinks.SLink gate head) :
    ∀ i : Fin script.length,
      Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) G.1 script
          i := by
  have hf : ∀ hlen : 0<script.length, ∃ a : Tile.Construction.Intake.DeliveryLinks.Move,
      G.1 a.1=some a.2 ∧ Tile.Construction.Intake.DeliveryLinks.SLink a (script[0]'hlen) := by
    intro hlen
    refine ⟨gate,hg,?_⟩
    have he : script[0]'hlen=head := by
      cases script with
      | nil => simp at hlen
      | cons a tail =>
        exact Option.some.inj hh
    rw [he]
    exact hl
  exact Tile.Construction.Intake.DeliveryLinks.parentAt_of_linked code hcode hseed G.1 script
    (Tile.Construction.Intake.DeliveryLinks.linked_of_serial hs hf)

/-- Parents for the complete desired list, with its first parent supplied
by the actual seed gate and every later parent by the serial continuation. -/
theorem parents (cert : LineageCertificate code hcode hseed G alpha)
    (branch : Fin 4) (futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (ha : (nativeSeedInput code hseed).mask hcode branch=true)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take)
    (hcol : 0<take.column.val) :
    ∀ i : Fin (Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed)
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take).length,
      Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) G.1
        (Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
            (hseed := hseed)
          (context (hcode := hcode) (hseed := hseed) branch futureHead) take) i := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  let script := Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
      (hseed := hseed) c take
  have hs := Tile.Construction.Intake.DesiredTakeContinuation.serial (hcode := hcode)
      (hseed := hseed) c take htake hcol
  have hp : G.1 (seedQ6GatePosition code hseed branch)=
      some (Tile.Construction.Native.KeyData.tdnGate (Tile.Construction.Seed.MacroSeedLane.sideIdx
          branch) false) :=
    Tile.Construction.Tower.HseExtraction.seed_sub cert.history.producible
      (Tile.Construction.Native.SeedGate.active_gate_present code hcode hseed branch ha)
  exact parents_of_serial_head script
    (headEntry code.tiles.length c.receiver c.side)
    (seedQ6GatePosition code hseed branch,Tile.Construction.Native.KeyData.tdnGate
        (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false)
    hs (Tile.Construction.Intake.DesiredTakeContinuation.head_first (hcode := hcode)
        (hseed := hseed) c take)
    hp (gate_head_link branch futureHead)

/-- Complete seed-neighbour branch of DeliveryScript, with pre=[] and no
future occurrence or carried ambient-compatibility hypothesis. -/
theorem delivery_of_seedCentre_proof (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (e : Direction 2) (u t : TileType 2 (GluePort code.Label))
    (hy : alpha.1 y=none) (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e)
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed (Position.translate e.step y))
          (Tile.Construction.Model.Repr.centerOff code.tiles.length))=some tau)
    (hd : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf tau=some
        u) :
    ∃ w : DeliveryWitness (hcode := hcode) G y e t,w.pre=[] := by
  let futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef := .birth 0
  obtain ⟨branch,ha,hrecv,hanchor,take,k,hrole,htake,hk,hcol,hcand,hdecode⟩ :=
    Tile.Construction.Seed.DesiredReceiver.seedContextAndSpecifiedTake_of_seedCentre y e t u ht
        hbond tau hp hd futureHead
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  change c.receiver=y at hrecv
  obtain ⟨rest,hsplit⟩ := Tile.Construction.Intake.DesiredTakeContinuation.head_split c take
  have hpos : 0<take.column.val := by
      rw [hcol]; unfold Tile.Construction.Select.Sites.siteBit; omega
  have hyc : alpha.1 c.receiver=none := by rw [hrecv]; exact hy
  have hhead := Tile.Construction.Intake.DesiredTakeContinuation.head_first (hcode := hcode)
      (hseed := hseed) c take
  have hheadmem : headEntry code.tiles.length c.receiver c.side∈
      Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
          c take := by
    rw [hsplit]; exact List.mem_cons_self
  have hv := Tile.Construction.Seed.ReceiverAmbient.vacant cert branch futureHead hyc take hrole
  have hc := Tile.Construction.Intake.DesiredTakeContinuation.cube c take hrole
  have hlist : (([] ++ [headEntry code.tiles.length y c.side]) ++ rest)=
      Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
          c take := by
    rw [hsplit,hrecv]; rfl
  refine ⟨{
    pre := []
    side := c.side
    rest := rest
    edge := ?_
    head_vacant := ?_
    head_cube := ?_
    stock := ?_
    parent := ?_
    compatible := ?_
    consistent := ?_
    pre_cube := by simp
    rest_cube := ?_
    decodes := ?_
  },rfl⟩
  · have hx := (Tile.Construction.Seed.DesiredReceiver.seed_centre_identifies tau hp hd).1
    have he : (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver
        c.side).1=(nativeSeedInput code hseed).origin :=
      congrArg Prod.fst (Tile.Construction.Model.ServiceInstallLayout.incoming_destination
        ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx branch))
    simpa only [hrecv] using he.trans hx.symm
  · have hh := hv _ hheadmem
    simpa only [headEntry,hrecv] using hh
  · have hh := hc _ hheadmem
    simpa only [headEntry,hrecv] using hh
  · rw [hlist]
    exact Tile.Construction.Intake.DesiredTakeContinuation.stock c take
  · rw [hlist]
    exact parents cert branch futureHead ha take hrole hpos
  · rw [hlist]
    exact Tile.Construction.Seed.ReceiverAmbient.compatible cert branch futureHead hyc take hrole
  · rw [hlist]
    exact Tile.Construction.Intake.DesiredTakeContinuation.consistent c take hrole
  · intro a hm
    have hh := hc a (by rw [hsplit]; exact List.mem_cons_of_mem _ hm)
    simpa only [hrecv] using hh
  · intro X hsub hall
    rw [hlist] at hall
    exact hdecode X hall

end

end Tile.Construction.Seed.Delivery



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Seed in
open Tile.Construction.Seed.Delivery in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Intake.DeliveryScript in
open Tile.Construction.Seed.DesiredReceiver (context) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (e : Direction 2) (u t : TileType 2 (GluePort code.Label))
    (hy : alpha.1 y=none) (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e)
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed (Position.translate e.step y))
          (Tile.Construction.Model.Repr.centerOff code.tiles.length))=some tau)
    (hd : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf tau=some
        u),
    ∃ w : DeliveryWitness (hcode := hcode) G y e t,w.pre=[] :=
  @Tile.Construction.Seed.Delivery.delivery_of_seedCentre_proof
end
