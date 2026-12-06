-- Prove2me | solution 1 for Tile.Construction.Native.Writers.cross_not_recv
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:02:25.166723+00:00
-- url     : https://prove2.me/submissions/d423827b-aeac-4ddd-bd53-2f473d3d9185

import Definitions.hex_c7.hex_02.Def_Tile_Construction_Chain_CrossSplit
import Definitions.hex_eb.hex_8e.Def_Tile_Construction_Chain_CrossTdnPairs
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Definitions.hex_a4.hex_0f.Def_Tile_Construction_Native_Writers
import Definitions.hex_ad.hex_ac.Def_Tile_Geometry_SegmentCorners
import Definitions.hex_e4.hex_14.Def_Tile_Construction_Chain_CrossFaceNormalize
import Definitions.hex_93.hex_58.Def_Tile_Construction_Chain_CrossTdnPhysicalShape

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

theorem axisSegment_inBounds {r : Bounds} {a b q : Pt} (ha : InBounds r a) (hb : InBounds r b)
    (hq : q ∈ axisSegment a b) : InBounds r q := by
  unfold InBounds at ha hb ⊢
  exact axisSegment_inReg ha hb hq

theorem polyFrom_pairsIn {rs : List Bounds} : ∀ (a : Pt) (cs : List Pt), PairsIn rs (a :: cs) →
    ∀ q ∈ polyFrom a cs, ∃ r ∈ rs, InBounds r q
  | _, [], _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, h, q, hq => by
    simp only [PairsIn] at h
    obtain ⟨⟨r, hr, ha, hc⟩, hrest⟩ := h
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ⟨r, hr, axisSegment_inBounds ha hc hq⟩
    · exact polyFrom_pairsIn c rest hrest q hq

/-- **A polyline lies in the union of regions that hold its consecutive corner pairs**: every
segment stays in the closed box of its two ends, hence in a region holding both. -/
theorem polyline_pairsIn {rs : List Bounds} :
    ∀ xs : List Pt, PairsIn rs xs → ∀ q ∈ polyline xs, ∃ r ∈ rs, InBounds r q
  | [], _, q, hq => by simp [polyline] at hq
  | [a], h, q, hq => by
    simp only [polyline, polyFrom, List.mem_singleton] at hq
    subst hq
    simp only [PairsIn] at h
    exact h
  | a :: b :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp only [PairsIn] at h
      obtain ⟨⟨r, hr, ha, -⟩, -⟩ := h
      exact ⟨r, hr, ha⟩
    · exact polyFrom_pairsIn a (b :: rest) h q hq

end Tile.Geometry.SegmentCorners



end

-- source: Tile.Construction.Passes.Tdn.KSep
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.KSep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Geometry.Segments (pieceBoxes Covers InReg BoxIn region_of_covers ClipApart)

end Tile.Construction.Passes.Tdn.KSep

namespace Tile.Construction.Passes.Tdn.Chain

open Tile.Geometry

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero stationRunCells segRunCells fullCells)

open Tile.Construction.Passes.Tdn.KSep

/-- The stations of a row: the station with `k` symbols after it places the template of the
bit it reads at slot `k`. -/
theorem mem_stationRunCells {p : Bool} {u : Position 3} {q : Position 3} :
    ∀ (v : List Bool), q ∈ stationRunCells p u v →
      ∃ k < v.length, ∃ c ∈ stationCells p (v.getD (v.length - 1 - k) false),
        q = cAt u (slot c k)
  | [], h => by simp [stationRunCells] at h
  | x :: l, h => by
      simp only [stationRunCells, List.mem_append, List.mem_map] at h
      rcases h with ⟨c, hc, rfl⟩ | h
      · refine ⟨l.length, by simp, c, ?_, rfl⟩
        simpa using hc
      · obtain ⟨k, hk, c, hc, rfl⟩ := mem_stationRunCells l h
        refine ⟨k, by simp only [List.length_cons]; omega, c, ?_, rfl⟩
        have he : (x :: l).length - 1 - k = (l.length - 1 - k) + 1 := by
          simp only [List.length_cons]; omega
        rw [he, List.getD_cons_succ]
        exact hc

/-- The west segments of a row (state `false`): the segment of the station with `m` symbols
after it sits at slot `n - m`. -/
theorem mem_segRunCells_false {p : Bool} {u : Position 3} {n : ℕ} {q : Position 3} :
    ∀ (l : List Bool), q ∈ segRunCells p u n false l →
      ∃ m < l.length, ∃ c ∈ segCells p false, q = cAt u (slot c (n - m))
  | [], h => by simp [segRunCells] at h
  | _ :: l, h => by
      simp only [segRunCells, List.mem_append, List.mem_map] at h
      rcases h with ⟨c, hc, rfl⟩ | h
      · exact ⟨l.length, by simp, c, hc, rfl⟩
      · obtain ⟨m, hm, c, hc, rfl⟩ := mem_segRunCells_false l h
        exact ⟨m, by simp only [List.length_cons]; omega, c, hc, rfl⟩

/-- **Where the position schedule places** (row-free form of `placed_kind`): every position of
the pass over `b :: w` at `u` is a template cell of a piece at an admissible slot, a station
reading the row's bit at its slot. -/
theorem fullCells_kind {p b : Bool} {w : List Bool} {u : Position 3} {q : Position 3}
    (h : q ∈ fullCells p b w u) :
    ∃ κ k c, c ∈ kCells p κ ∧ PieceAt b w κ k ∧ q = cAt u (slot c k) := by
  simp only [fullCells, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨k, hk, c, hc, rfl⟩ := mem_stationRunCells (b :: w) h
    simp only [List.length_cons] at hk
    refine ⟨.st ((b :: w).getD (w.length - k) false), k, c, ?_, ⟨?_, ?_⟩, rfl⟩
    · have he : (b :: w).length - 1 - k = w.length - k := by
        simp only [List.length_cons]; omega
      rw [he] at hc
      exact hc
    · show k ≤ w.length
      omega
    · intro c' hc'
      cases hc'
      exact ⟨by omega, rfl⟩
  · simp only [List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨.pre, 0, c, hc, ⟨rfl, fun _ h => by cases h⟩, by rw [slot_zero]⟩
  · simp only [segRunCells, List.mem_append, List.mem_map] at h
    rcases h with ⟨c, hc, rfl⟩ | h
    · refine ⟨.segE, _, c, hc, ⟨?_, fun _ h => by cases h⟩, rfl⟩
      show _ = 0
      omega
    · obtain ⟨m, hm, c, hc, rfl⟩ := mem_segRunCells_false w h
      refine ⟨.segW, w.length - m, c, hc, ⟨?_, fun _ h => by cases h⟩, rfl⟩
      show 1 ≤ w.length - m ∧ w.length - m ≤ w.length
      omega
  · simp only [List.mem_map] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨.head, w.length, c, hc, ⟨rfl, fun _ h => by cases h⟩, rfl⟩

end Tile.Construction.Passes.Tdn.Chain



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

theorem rot1_iterate_z (k : ℕ) (p : Pt) : (rot1^[k] p).2.2 = p.2.2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem rot_z (p : Pt) (j : ℕ) : (rot p j).2.2 = p.2.2 := rot1_iterate_z _ p

theorem leg_place_z (n : ℕ) (s : Site) (i : ℤ) (u : Pt) :
    ((leg n s).place i u).2.2 = (leg n s).z + (leg n s).dz * i + u.2.2 := by
  cases s <;> simp [leg, Leg.place, rot_z]

theorem place_z (n : ℕ) (b : Position 3) (side : ℕ) (v : Pt) :
    place n b side v 2 = scaleInt (Tile.Construction.Model.Repr.blockScale n) * b 2 +
        Tile.Construction.Model.Repr.halfScale n + v.2.2 := by
  simp [place, vec, rot_z]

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

/-- The station row fits inside half a block: `32L + 20 < H`. -/
theorem width_lt_half (n : ℕ) : 32 * Lz n + 20 < 17 * hz n + 170 := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Lz hz
  omega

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

theorem inCube_of_inStrip {H : ℤ} (hH : 124 ≤ H) {f : Fin 4} {w : Pt} (h : InStrip H f w) :
    InCube H w := by
  fin_cases f <;> simp only [InStrip, InCube] at h ⊢ <;> omega

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem half_ge' (n : ℕ) : 124 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have := half_ge n; omega

/-- **The strip certificate** (affine, pass index explicit, every `n`, all four
sides): a crossing-pass cell that leaves its sender's cube lies in the receiving
strip of the face it crosses. -/
theorem strip_of_outside (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side)) :
    InStrip (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side)) := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout ⊢
  rw [hc]
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, InStrip, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout ⊢ <;>
    omega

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

-- source: Tile.Construction.Native.RetentionNotch
section

set_option autoImplicit false

namespace Tile.Construction.Native.RetentionNotch

open Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- **Only TDN_12 reaches the notch** (affine, pass index explicit, every `n`, all
four sides, box templates).  A crossing cell outside its sender at receiver depth
at least 113 is a cell of the last TDN pass of chain 0, 1 or 3, at depth
`97 + u.y`, so `u.y ≥ 16`. -/
theorem notch_is_tdn12 (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side))
    (hd : 113 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side))) :
    ((s = .c0tdn ∧ i = 11) ∨ (s = .c1tdn ∧ i = 8) ∨ (s = .c3tdn ∧ i = 2)) ∧
      depthOf (Tile.Construction.Model.Repr.halfScale n) (face side s)
        (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
            (rot ((leg n s).place i u) side)) =
          97 + u.2.1 ∧
      16 ≤ u.2.1 := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout hd ⊢
  rw [hc] at hd ⊢
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, depthOf, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout hd ⊢ <;>
    omega

end Tile.Construction.Native.RetentionNotch



end

-- source: Tile.Construction.Chain.TdnBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TdnBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero fullCells)

/-- A station-frame cell `k` pitches west, in the leg-local frame. -/
theorem legLocal_cAt_slot (w : List Bool) (u : Position 3) (c : Cell) (k : ℕ) :
    legLocal w u (cAt u (slot c k)) =
      (c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ), c.2.1, c.2.2) := by
  simp only [legLocal, cAt, slot, Position.translate_apply, cellPos_zero, cellPos_one,
    cellPos_two, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end Tile.Construction.Chain.TdnBox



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

theorem cellsK_covers (k : CKind) : Covers (cellsK k) (pieceBoxes (chainTurns k)) := by
  rw [cellsK_poly]
  exact covers_polyline _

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

/-- `chainRouteIdx` distributes over list append: it is a `flatMap`. -/
theorem chainRouteIdx_append : ∀ (L1 L2 : List (CKind × ℤ)),
    chainRouteIdx (L1 ++ L2) = chainRouteIdx L1 ++ chainRouteIdx L2
  | [], L2 => by simp [chainRouteIdx]
  | part :: L1, L2 => by
      simp only [List.cons_append, chainRouteIdx, chainRouteIdx_append L1 L2,
        List.append_assoc]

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

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Chain.ProbeTailScheduleEntryPieces
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailScheduleEntryPieces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset (colT)

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

theorem mem_mtail : ∀ (C : ℕ) (k : CKind) (c : ℤ),
    (k, c) ∈ mtail C ↔ (k = .M ∧ 0 ≤ c ∧ c ≤ C) ∨ (k = .HE ∧ c = 1)
  | 0, k, c => by
      simp only [mtail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        Nat.cast_zero]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_rfl, le_rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_antisymm h2 h1⟩
        · exact Or.inr ⟨rfl, rfl⟩
  | i + 1, k, c => by
      rw [show mtail (i + 1) = (.M, ((i + 1 : ℕ) : ℤ)) :: mtail i from rfl,
        List.mem_cons, mem_mtail i k c, Prod.mk.injEq]
      push_cast
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | h)
        · exact Or.inl ⟨rfl, by omega, le_rfl⟩
        · exact Or.inl ⟨rfl, h1, by omega⟩
        · exact Or.inr h
      · rintro (⟨rfl, h1, h2⟩ | h)
        · by_cases hc : c = (i : ℤ) + 1
          · exact Or.inl ⟨rfl, hc⟩
          · exact Or.inr (Or.inl ⟨rfl, h1, by omega⟩)
        · exact Or.inr (Or.inr h)

theorem mem_qtail : ∀ (K : ℕ) (c0 : ℤ) (k : CKind) (c : ℤ),
    (k, c) ∈ qtail c0 K ↔ (k = .Q ∧ c0 ≤ c ∧ c ≤ c0 + K) ∨ (k = .TC ∧ c = c0 + K - 1)
  | 0, c0, k, c => by
      simp only [qtail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        Nat.cast_zero, add_zero]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_rfl, le_rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_antisymm h2 h1⟩
        · exact Or.inr ⟨rfl, rfl⟩
  | K + 1, c0, k, c => by
      rw [show qtail c0 (K + 1) = (.Q, c0) :: qtail (c0 + 1) K from rfl,
        List.mem_cons, mem_qtail K (c0 + 1) k c, Prod.mk.injEq]
      push_cast
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h⟩)
        · exact Or.inl ⟨rfl, le_rfl, by omega⟩
        · exact Or.inl ⟨rfl, by omega, by omega⟩
        · exact Or.inr ⟨rfl, by omega⟩
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h⟩)
        · by_cases hc : c = c0
          · exact Or.inl ⟨rfl, hc⟩
          · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨rfl, by omega⟩)

theorem mem_wtail : ∀ (K : ℕ) (c0 : ℤ) (k : CKind) (c : ℤ),
    (k, c) ∈ wtail c0 K ↔ (k = .W ∧ c0 - K ≤ c ∧ c ≤ c0) ∨ (k = .HS ∧ c = c0 - K)
  | 0, c0, k, c => by
      simp only [wtail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        Nat.cast_zero, sub_zero]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_rfl, le_rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, le_antisymm h2 h1⟩
        · exact Or.inr ⟨rfl, rfl⟩
  | K + 1, c0, k, c => by
      rw [show wtail c0 (K + 1) = (.W, c0) :: wtail (c0 - 1) K from rfl,
        List.mem_cons, mem_wtail K (c0 - 1) k c, Prod.mk.injEq]
      push_cast
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h⟩)
        · exact Or.inl ⟨rfl, by omega, le_rfl⟩
        · exact Or.inl ⟨rfl, by omega, by omega⟩
        · exact Or.inr ⟨rfl, by omega⟩
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h⟩)
        · by_cases hc : c = c0
          · exact Or.inl ⟨rfl, hc⟩
          · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨rfl, by omega⟩)

/-- **The chain pieces**, by kind and column. -/
theorem mem_chainParts (C M : ℕ) (k : CKind) (c : ℤ) :
    (k, c) ∈ chainParts C M ↔
      (k = .P ∧ c = C + 2) ∨ (k = .F ∧ c = C + 1) ∨ (k = .M ∧ 0 ≤ c ∧ c ≤ C) ∨
      (k = .HE ∧ c = 1) ∨ (k = .Q ∧ 2 ≤ c ∧ c ≤ C + 2) ∨ (k = .TC ∧ c = C + 1) ∨
      (k = .W ∧ C - M ≤ c ∧ c ≤ C) ∨ (k = .HS ∧ c = C - M) := by
  rw [chainParts, List.mem_cons, List.mem_cons, List.mem_append, List.mem_append,
    mem_mtail, mem_qtail, mem_wtail, Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro (h | h | (h | h) | (h | h) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · obtain ⟨h1, h2, h3⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by omega⟩))))
    · obtain ⟨h1, h2⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rintro (h | h | h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · obtain ⟨h1, h2, h3⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h1, h2, by omega⟩))))
    · obtain ⟨h1, h2⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨h1, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

end Tile.Construction.Chain.ProbeTailScheduleEntryPieces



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

/-- On `Tile.Construction.Encoding.GridLayout.slice` the planar step embeds as `vec (dirOf s)`. -/
theorem embed_sideStep (s : Side) : slice.embed (sideStep s) = vec (dirOf s) := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

/-- **The destination is the geometric neighbour across the face** used by
`Tile.Construction.Chain.RetentionCommit.transit_strip`. -/
theorem embed_destination (e : Edge) :
    slice.embed (destination e) = slice.embed e.1 + vec (dirOf e.2) := by
  simp only [destination, Position.translate, map_add, embed_sideStep]
  exact add_comm _ _

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

theorem embed_injective : Function.Injective slice.embed :=
  slice.project_embed.injective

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

/-- **Sender side of the seam** (affine, every `n`): a transit cell of sender
`q` lies in the neighbour across some face `f` at receiver depth at most 122. -/
theorem transit_depth_le {n : ℕ} {tpl : Tile.Construction.Chain.RetentionHome.PassTemplates n}
    {q p : Position 3}
    (h : Tile.Construction.Chain.RetentionHome.r5Transit n tpl q p) :
    ∃ f : Fin 4,
      blockIndex (Tile.Construction.Model.Repr.blockScale n) p = q +
          Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Chain.RetentionCommit.dirOf
          f) ∧
      Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (centred n (q + Tile.Construction.Chain.RetentionHome.vec
            (Tile.Construction.Chain.RetentionCommit.dirOf f)) p) ≤ 122 := by
  obtain ⟨⟨side, s, i, hlo, hhi, u, hu, rfl⟩, hne⟩ := h
  have hout : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s).place i u)
          side) := by
    intro hin
    exact hne (by rw [Tile.Construction.Chain.RetentionCommit.place_eq_at]; exact
                    Tile.Construction.Chain.RetentionCommit.blockIndex_at n q hin)
  have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n side s i u hlo hhi
      (tpl.box s i u hu) hout
  refine ⟨Tile.Construction.Chain.RetentionCommit.face side s, ?_, ?_⟩
  · rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n q
      (Tile.Construction.Chain.RetentionCommit.face side s)]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
          (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)
  · rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n q
      (Tile.Construction.Chain.RetentionCommit.face side s),
      centred_at]
    have hy := (tpl.box s i u hu).2.2.2.1
    by_cases hd : 113 ≤ Tile.Construction.Native.RetentionNotch.depthOf
        (Tile.Construction.Model.Repr.halfScale n) (Tile.Construction.Chain.RetentionCommit.face
        side s)
        (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
            (Tile.Construction.Chain.RetentionCommit.face side s)
          (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s).place
              i u) side))
    · obtain ⟨-, heq, -⟩ :=
        Tile.Construction.Native.RetentionNotch.notch_is_tdn12 n side s i u hlo hhi
            (tpl.box s i u hu) hout hd
      rw [heq]; omega
    · omega

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Chain.CrossTdnPhysicalShape
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossTdnPhysicalShape

open Tile.Construction.Passes.Tdn.KPass (fullCells)

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Chain.TdnBox

open Tile.Construction.Chain.Templates

open Tile.Construction.Chain.RetentionHome (Lz)

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

/-- Every original generated TDN cell has a literal source phase and its
physical slot; the result remains uniform over all generated words. -/
theorem tdnCells_physical_shape (n : ℕ)
    {v : Tile.Construction.Model.Scale.Pt}
    (hv : v ∈ tdnCells n) :
    ∃ (m k : ℕ) (c : Cell), (m : ℤ) + 1 = Lz n ∧ k ≤ m ∧
      TdnPieceAt m k c ∧
      v = (c.1 - 32 * (k : ℤ) + 32 * (m : ℤ), c.2.1, c.2.2) := by
  obtain ⟨p, b, w, u, hw, q, hq, rfl⟩ := hv
  obtain ⟨κ, k, c, hc, ⟨hk, -⟩, rfl⟩ := Tile.Construction.Passes.Tdn.Chain.fullCells_kind hq
  refine ⟨w.length, k, c, hw, ?_, ?_, legLocal_cAt_slot w u c k⟩
  · cases κ <;> simp only [Tile.Construction.Passes.Tdn.KSep.slotOK] at hk <;> omega
  · cases κ <;> simp only [Tile.Construction.Passes.Tdn.KSep.slotOK,
                  Tile.Construction.Passes.Tdn.KSep.kCells] at hk hc
    · exact Or.inl ⟨p, _, hc⟩
    · exact Or.inr (Or.inl ⟨p, hc, hk⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, true, hc, Or.inl ⟨rfl, hk⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨p, false, hc, Or.inr ⟨rfl, hk.1⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, hc, hk⟩))

end Tile.Construction.Chain.CrossTdnPhysicalShape



end

-- source: Tile.Construction.Chain.CrossSiteKinds
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSiteKinds

open Tile.Construction.Chain.RetentionHome (Site)

open Tile.Construction.Chain.CrossSplit (siteLeg)

open Tile.Construction.Chain.CrossSplit (passTemplates)

open Tile.Construction.Chain.TemplatesAll (genBoxes)

open Tile.Construction.Chain.RetentionHome (leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice portOwn)

open Tile.Construction.Chain.Templates

open Tile.Construction.Chain.Footprint

/-- A crossing site's leg cannot be matched to a different generator role. -/
theorem siteLeg_role_kind (n : ℕ) (s : Site) {k : GenKind}
    (h : (siteLeg n s, k) ∈ chainRoles n) : k = siteTag s := by
  cases s <;>
    simp [siteTag, siteLeg, chainRoles, chain0, chain1, chain3,
      kinds0, kinds1, kinds3] at h ⊢ <;>
    tauto

/-- The actual pass template at a crossing site has exactly that site's
generated kind; no other generator family is hidden in its cell set. -/
theorem passTemplates_site_kind (n : ℕ) (s : Site) (i : ℤ)
    {u : Tile.Construction.Model.Scale.Pt}
    (hu : u ∈ (passTemplates n).cells s i) :
    u ∈ kindCells n (genBoxes n) (siteTag s) i := by
  change (∃ k, (siteLeg n s, k) ∈ chainRoles n ∧
    u ∈ kindCells n (genBoxes n) k i) at hu
  obtain ⟨k, hk, hv⟩ := hu
  rw [siteLeg_role_kind n s hk] at hv
  exact hv

end Tile.Construction.Chain.CrossSiteKinds



end

-- source: Tile.Construction.Chain.CrossSiteExact
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSiteExact

open Tile.Construction.Chain.RetentionHome (Site)

open Tile.Construction.Chain.CrossSplit (siteLeg passTemplates)

open Tile.Construction.Chain.CrossSiteKinds (siteTag passTemplates_site_kind)

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.Templates

open Tile.Construction.Chain.TemplatesAll (genBoxes)

/-- The advertised generator role really occurs in the source's role table. -/
theorem siteRole_mem (n : ℕ) (s : Site) :
    (siteLeg n s, siteTag s) ∈ chainRoles n := by
  cases s <;>
    simp [siteTag, siteLeg, chainRoles, chain0, chain1, chain3,
      kinds0, kinds1, kinds3]

/-- Exact source membership at each of the five crossing sites, all n and
all legal or illegal pass indices alike (pass range is checked separately). -/
theorem passTemplates_cells_exact (n : ℕ) (s : Site) (i : ℤ)
    (u : Tile.Construction.Model.Scale.Pt) :
    u ∈ (passTemplates n).cells s i ↔
      u ∈ kindCells n (genBoxes n) (siteTag s) i := by
  constructor
  · exact passTemplates_site_kind n s i
  · intro hu
    change ∃ k, (siteLeg n s, k) ∈ chainRoles n ∧
      u ∈ kindCells n (genBoxes n) k i
    exact ⟨siteTag s, siteRole_mem n s, hu⟩

end Tile.Construction.Chain.CrossSiteExact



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

/-- **`static_cross_recv` on the deep part**: a deep lane cell is no crossing cell
of any sender, for any templates. -/
theorem deep_not_cross {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : 9 ≤ q 1)
    (e : Edge) (tpl : Tile.Construction.Chain.RetentionHome.PassTemplates n) (b : Macro) :
    laneCell n e q ∉ crossCells n tpl b := by
  intro h
  obtain ⟨f, hblk, hd⟩ := transit_depth_le h.1
  rw [deep_home hb e] at hblk
  rw [← hblk] at hd
  unfold laneCell at hd
  rw [centred_at] at hd
  have := deep_depth hb hy e.2 f
  omega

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

/-- The cell of a template entry lies on the polyline through the template's turning points
(`Tile.Construction.Chain.Chain.cellsK_poly`). -/
theorem tmpl_cell_mem {K : CKind} {t : ℤ × ℤ × ℤ × ℕ} (ht : t ∈ chainTmpl K) :
    (t.1, t.2.1, t.2.2.1) ∈ Segments.polyline (Tile.Construction.Chain.Chain.chainTurns K) := by
  rw [← Tile.Construction.Chain.Chain.cellsK_poly]
  exact List.mem_map_of_mem ht

/-- The chain templates are polylines through their turning points, so their box is read off
the corners. -/
theorem chainTmpl_box (K : CKind) : (chainTmpl K).all (yzBox 2) = true := by
  have hc : ∀ c ∈ Tile.Construction.Chain.Chain.chainTurns K,
      Segments.InReg (-100) 100 2 30 (-20) 20 c := by
    cases K <;> simp [Tile.Construction.Chain.Chain.chainTurns, Segments.InReg]
  refine List.all_eq_true.mpr fun e he => ?_
  have hr := SegmentCorners.polyline_inReg hc _ (tmpl_cell_mem he)
  unfold Segments.InReg at hr
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hr
  exact decide_eq_true ⟨h3, h4, h5, h6⟩

theorem chainRouteIdx_box : ∀ (L : List (CKind × ℤ)) (e : IdxEntry), e ∈ chainRouteIdx L →
    2 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 30 ∧ -20 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 20
  | [], e, h => by simp [chainRouteIdx] at h
  | part :: L, e, h => by
      simp only [chainRouteIdx, List.mem_append, chainPieceIdx, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · have hb := List.all_eq_true.mp (chainTmpl_box part.1) t ht
        simp only [yzBox, decide_eq_true_eq] at hb
        simp only [addKey, Tile.Construction.Chain.Chain.Entry.cell,
            Tile.Construction.Chain.Chain.col]
        omega
      · exact chainRouteIdx_box L e h

theorem tmpl_regions {K : CKind} {rs : List SegmentCorners.Bounds}
    (hK : SegmentCorners.PairsIn rs (Tile.Construction.Chain.Chain.chainTurns K))
        {t : ℤ × ℤ × ℤ × ℕ}
    (ht : t ∈ chainTmpl K) : ∃ r ∈ rs, SegmentCorners.InBounds r (t.1, t.2.1, t.2.2.1) :=
  SegmentCorners.polyline_pairsIn _ hK _ (tmpl_cell_mem ht)

theorem mem_chainRouteIdx : ∀ (L : List (CKind × ℤ)) (e : IdxEntry), e ∈ chainRouteIdx L →
    ∃ part ∈ L, ∃ t ∈ chainTmpl part.1, e.1 = (32 * part.2 + t.1, t.2.1, t.2.2.1)
  | [], e, h => by simp [chainRouteIdx] at h
  | part :: L, e, h => by
      simp only [chainRouteIdx, List.mem_append, chainPieceIdx, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · refine ⟨part, List.mem_cons_self, t, ht, ?_⟩
        simp [addKey, Tile.Construction.Chain.Chain.Entry.cell, Tile.Construction.Chain.Chain.col]
      · obtain ⟨p, hp, t, ht, he⟩ := mem_chainRouteIdx L e h
        exact ⟨p, List.mem_cons_of_mem _ hp, t, ht, he⟩

end Tile.Construction.Intake.LaneExtra



end

-- source: Tile.Construction.Chain.CrossFaceNormalize
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFaceNormalize

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane

open Tile.Construction.Chain.RegionOwned

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

open Tile.Construction.Native.RetentionNotch (depthOf)

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Chain.ProbeTailScheduleEntryPieces (chainParts)

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Intake.LaneExtra (keyPos)

/-- Every exact source literal satisfies its kind-specific shallow bound. -/
theorem chainTmpl_shallow_check (K : CKind) :
    (chainTmpl K).all (shallowRowOK K) = true := by
  refine List.all_eq_true.mpr fun t ht => ?_
  cases K
  case F =>
    -- the only cells east of `x = 31` are at depth `y = 18`
    refine decide_eq_true ?_
    have hq := Tile.Construction.Intake.LaneExtra.tmpl_regions
      (rs := [(-100, 100, 9, 100, -100, 100), (-1, 31, 2, 100, -100, 100)])
      (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
        Tile.Construction.Chain.Chain.chainTurns]) ht
    simp [SegmentCorners.InBounds, Segments.InReg] at hq
    omega
  case TC =>
    -- the westbound run of the terminal is at depth `y = 16`
    refine decide_eq_true ?_
    have hq := Tile.Construction.Intake.LaneExtra.tmpl_regions
      (rs := [(-100, 100, 9, 100, -100, 100), (31, 33, 2, 100, -100, 100)])
      (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
        Tile.Construction.Chain.Chain.chainTurns]) ht
    simp [SegmentCorners.InBounds, Segments.InReg] at hq
    omega
  all_goals
    -- the other templates: their boxes suffice
    refine decide_eq_true ?_
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box _ t ht
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Tile.Construction.Chain.Chain.Entry.cell] at h
    omega

theorem chainTmpl_shallow_of_mem {K : CKind}
    {t : ℤ × ℤ × ℤ × ℕ}
    (ht : t ∈ chainTmpl K) (hy : t.2.1 ≤ 8) :
    ShallowLocal K t := by
  have h := List.all_eq_true.mp (chainTmpl_shallow_check K) t ht
  cases K <;> simp [shallowRowOK, ShallowLocal] at h ⊢ <;> omega

/-- The actual chain route with C = r5C n, at shallow height, has
x in [-3, 32*L+1] and y in [2,8].  M is arbitrary. -/
theorem chainIdx_shallow_xy {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8) :
    (-3 : ℤ) ≤ keyPos x.1 0 ∧
      keyPos x.1 0 ≤ 32 * Lz n + 1 ∧
      2 ≤ keyPos x.1 1 ∧ keyPos x.1 1 ≤ 8 := by
  simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
      Tile.Construction.Intake.LaneExtra.keyPos_1]
  have hx' :
      x ∈ chainRouteIdx
        (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
            (Tile.Construction.Model.PayloadScale.r5C n) M) := by
    simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
        Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
  obtain ⟨part, hpart, t, ht, hcoord⟩ :=
    Tile.Construction.Intake.LaneExtra.mem_chainRouteIdx
      (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
          (Tile.Construction.Model.PayloadScale.r5C n) M) x hx'
  rcases part with ⟨K, c⟩
  have hty : t.2.1 ≤ 8 := by
    rw [hcoord] at hy
    simpa using hy
  have hs := chainTmpl_shallow_of_mem ht hty
  have hcol :=
    (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainParts
      (Tile.Construction.Model.PayloadScale.r5C n) M K c).1 hpart
  have hCL :
      (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 = Lz n := by
    have h :=
      congrArg (fun z : ℕ => (z : ℤ))
        (Tile.Construction.Model.PayloadScale.r5C_add_two n)
    simpa [Tile.Construction.Chain.RetentionHome.Lz] using h
  rw [hcoord]
  change
    (-3 : ℤ) ≤ 32 * c + t.1 ∧
      32 * c + t.1 ≤ 32 * Lz n + 1 ∧
      2 ≤ t.2.1 ∧ t.2.1 ≤ 8
  cases K <;>
    simp [ShallowLocal] at hs <;>
    simp at hcol <;>
    omega

/-- The same shallow chain cell satisfies the existing P7 lane box.
The z bound is reused from the existing finite chainRouteIdx_box check. -/
theorem chainIdx_shallow_inLaneBox {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8) :
    InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n) 0 (keyPos x.1) := by
  have hxy := chainIdx_shallow_xy hx hy
  have hx' :
      x ∈ chainRouteIdx
        (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
            (Tile.Construction.Model.PayloadScale.r5C n) M) := by
    simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
        Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
  have hyz :=
    Tile.Construction.Intake.LaneExtra.chainRouteIdx_box
      (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
          (Tile.Construction.Model.PayloadScale.r5C n) M) x hx'
  have hCL :
      (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 = Lz n := by
    have h :=
      congrArg (fun z : ℕ => (z : ℤ))
        (Tile.Construction.Model.PayloadScale.r5C_add_two n)
    simpa [Tile.Construction.Chain.RetentionHome.Lz] using h
  have hh : (0 : ℤ) ≤ hz n := (Tile.Construction.Chain.RegionOwned.scale_facts n).2.2.2
  rcases hxy with ⟨hxlo, hxhi, hylo, hyhi⟩
  simp only [Tile.Construction.Intake.LaneExtra.keyPos_0] at hxlo hxhi
  rcases hyz with ⟨_, _, hzlo, hzhi⟩
  refine ⟨Tile.Construction.Model.PayloadScale.r5C_le_Lz n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hh
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_0]
    omega
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_0]
    omega
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_1]
    omega
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_1]
    omega
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_2]
    omega
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_2]
    omega

/-- If q is in the shallow chain rectangle, every face other than the
lane's selected face has receiver depth at least 123. -/
theorem offFace_depth {n : ℕ} {q : Position 3}
    (hxlo : (-3 : ℤ) ≤ q 0)
    (hxhi : q 0 ≤ 32 * Lz n + 1)
    (hylo : (2 : ℤ) ≤ q 1)
    (hyhi : q 1 ≤ 8)
    (s f : Fin 4) (hne : f ≠ s) :
    123 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) f (lanePt n s q) := by
  obtain ⟨hH, hgap, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  fin_cases s <;> fin_cases f <;>
    simp [Tile.Construction.Native.RetentionNotch.depthOf, Tile.Construction.Intake.Lane.lanePt,
      Tile.Construction.Model.ServiceInstallLayout.rotSide,
      Tile.Construction.Model.ServiceInstallLayout.gX,
          Tile.Construction.Model.ServiceInstallLayout.gY] at hne ⊢ <;>
    omega

/-- A shallow lane cell that is in a sender crossing footprint can cross only
through the lane-selected face.  Therefore the sender macro is e.1.

No hypothesis b = e.1 is used. -/
theorem cross_source_of_shallow
    {n C K : ℕ} {q : Position 3}
    (hb : InLaneBox n C K q)
    (hxlo : (-3 : ℤ) ≤ q 0)
    (hxhi : q 0 ≤ 32 * Lz n + 1)
    (hylo : (2 : ℤ) ≤ q 1)
    (hyhi : q 1 ≤ 8)
    (e : Edge) (b : Macro)
    (hc :
      laneCell n e q ∈
        crossCells n (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    b = e.1 := by
  obtain ⟨f, hblk, hd⟩ :=
    Tile.Construction.Model.ServiceModel.transit_depth_le hc.1
  -- deep_home is the existing box_inCube -> laneCell_blockIndex bridge.
  have hhome := Tile.Construction.Chain.RegionOwned.deep_home hb e
  rw [hhome] at hblk
  -- Rebase transit_depth_le's centred coordinate to the actual destination.
  have hd' := hd
  rw [← hblk] at hd'
  unfold Tile.Construction.Intake.Lane.laneCell at hd'
  rw [Tile.Construction.Model.ServiceModel.centred_at] at hd'
  have hf : f = e.2 := by
    by_contra hne
    have hfar :=
      offFace_depth hxlo hxhi hylo hyhi e.2 f hne
    omega
  -- With f normalized, both sides name the same embedded neighbour.
  rw [hf, Tile.Construction.Model.ServiceInstallLayout.embed_destination e] at hblk
  have hemb : slice.embed e.1 = slice.embed b :=
    add_right_cancel hblk
  exact (Tile.Construction.Model.ServiceInstallLayout.embed_injective hemb).symm

/-- The requested source-level corollary for an actual shallow chain entry.
It is uniform in n, M, e, b and all four rotations. -/
theorem chain_cross_source
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Edge) (b : Macro)
    (hc :
      laneCell n e (keyPos x.1) ∈
        crossCells n (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    b = e.1 := by
  have hxy := chainIdx_shallow_xy hx hy
  have hb := chainIdx_shallow_inLaneBox hx hy
  exact cross_source_of_shallow
    hb hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2 e b hc

end Tile.Construction.Chain.CrossFaceNormalize



end

-- source: Tile.Construction.Native.RegionShallow
section

set_option autoImplicit false

namespace Tile.Construction.Native.RegionShallow

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Tile3 SpatialOwner Model)

open Tile.Construction.Model.ServiceInstallLayout (destination)

open Tile.Construction.Passes.Tdn.KSep (Kind kinds kCells slotOK)

open Tile.Construction.Passes.Tdn.KPass (cAt consumerBase slot)

open Tile.Construction.Model.ServiceSeam (recvCell recvCell_injective guardCells qGeo isGuard)

open Tile.Construction.Probe.ScheduleIdx (chainIdx IdxEntry)

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Intake.LaneExtra (keyPos mem_chainRouteIdx)

theorem mem_allK (K : CKind) : K ∈ allK := by cases K <;> simp [allK]

section Boxes

open Tile.Construction.Probe.Word (val probeWord rowWord)

open Tile.Construction.Chain.RegionOwned (InLaneBox)

end Boxes

end Tile.Construction.Native.RegionShallow



end

-- source: Tile.Construction.Chain.CrossFaceSource
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFaceSource

open Tile.Construction.Chain.RetentionHome (Site leg place vec)

open Tile.Construction.Model.ServiceInstallLayout (slice)

open Tile.Construction.Intake.Lane (laneCell)

open Tile.Construction.Intake.LaneExtra (keyPos)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)

theorem face_of_vec_eq (f g : Fin 4)
    (h : vec (Tile.Construction.Chain.RetentionCommit.dirOf f) =
      vec (Tile.Construction.Chain.RetentionCommit.dirOf g)) : f = g := by
  fin_cases f <;> fin_cases g <;>
    simp [Tile.Construction.Chain.RetentionCommit.dirOf, vec] at h ⊢

/-- The actual source occurrence of a shallow chain crossing has the
lane-selected receiving face, for arbitrary sender block and all turns. -/
theorem cross_source_face
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : Tile.Construction.Model.Scale.Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
      u ∈ (Tile.Construction.Chain.CrossSplit.passTemplates n).cells s i ∧
      laneCell n e (keyPos x.1) =
        place n (slice.embed b) side ((leg n s).place i u) ∧
      Tile.Construction.Chain.RetentionCommit.face side s = e.2 := by
  have hb : b = e.1 :=
    Tile.Construction.Chain.CrossFaceNormalize.chain_cross_source hx hy e b hc
  have hbox := Tile.Construction.Chain.CrossFaceNormalize.chainIdx_shallow_inLaneBox hx hy
  obtain ⟨side, s, i, hlo, hhi, u, hu, hp⟩ := hc.1.1
  have hne := hc.1.2
  have hout : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) := by
    intro hin
    apply hne
    rw [hp, Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
  have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n side s i u hlo hhi
    ((Tile.Construction.Chain.CrossSplit.passTemplates n).box s i u hu) hout
  have hsrc :
      Tile.Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (laneCell n e (keyPos x.1)) =
      slice.embed b + vec (Tile.Construction.Chain.RetentionCommit.dirOf
        (Tile.Construction.Chain.RetentionCommit.face side s)) := by
    rw [hp, Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n (slice.embed b)
        (Tile.Construction.Chain.RetentionCommit.face side s)]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
        (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)
  have hhome := Tile.Construction.Chain.RegionOwned.deep_home hbox e
  rw [hhome, Tile.Construction.Model.ServiceInstallLayout.embed_destination e, hb] at hsrc
  have hdir :
      vec (Tile.Construction.Chain.RetentionCommit.dirOf e.2) =
      vec (Tile.Construction.Chain.RetentionCommit.dirOf
          (Tile.Construction.Chain.RetentionCommit.face side s)) :=
    add_left_cancel hsrc
  exact ⟨side, s, i, u, hlo, hhi, hu, hp,
    (face_of_vec_eq e.2 (Tile.Construction.Chain.RetentionCommit.face side s) hdir).symm⟩

end Tile.Construction.Chain.CrossFaceSource



end

-- source: Tile.Construction.Chain.CrossStageDepth
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossStageDepth

open Tile.Construction.Native.RegionShallow (allK mem_allK)

open Tile.Construction.Probe.ScheduleIdx (chainIdx IdxEntry)

open Tile.Construction.Prefix.Q6serGen (chainTmpl)

open Tile.Construction.Chain.RetentionHome (Site leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice)

open Tile.Construction.Intake.Lane (laneCell)

open Tile.Construction.Intake.LaneExtra (keyPos)

/-- Every side of an intake preserves the chain cell's z-coordinate. -/
theorem laneCell_z (n : ℕ) (e : Tile.ATAM.R5Service.Edge)
    (q : Tile.Geometry.Position 3) :
    laneCell n e q 2 = Tile.Construction.Model.Repr.halfScale n + q 2 := by
  obtain ⟨b, s⟩ := e
  fin_cases s <;>
    simp [laneCell, Tile.Construction.Intake.Lane.lanePt,
        Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Model.ServiceInstallLayout.rotSide, slice,
      Tile.Construction.Encoding.GridLayout.slice,
      Tile.Blocks.SliceEmbedding.plane2In3, Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Chain.CrossStageDepth



end

-- source: Tile.Construction.Chain.CrossTdnPairs
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossTdnPairs

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Native.RegionShallow (allK)

theorem pairOK_of {K : CKind} {t : ℤ × ℤ × ℤ × ℕ} {phase : Phase} {c : Cell}
    (h : (t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧ t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) →
      OffOK (allowedOff K phase) (c.1 - t.1)) :
    pairOK K t phase c = true := by
  unfold pairOK
  by_cases hc : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧ t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0
  · have h' := h hc
    rw [decide_eq_true hc, Bool.not_true, Bool.false_or]
    cases K <;> cases phase <;> (try (rename_i e; cases e)) <;>
      simp only [allowedOff, OffOK] at h' <;> simp only [decide_eq_true_eq] <;> omega
  · rw [decide_eq_false hc, Bool.not_false, Bool.true_or]

theorem noMult_sound {a b m : ℤ} (h : noMult a b = true) (h1 : a ≤ m) (h2 : m ≤ b)
    (h3 : m % 32 = 0) : False := by
  unfold noMult at h
  rw [decide_eq_true_eq] at h
  omega

theorem offBoxOK_sound {v : Option ℤ} {lo hi d : ℤ} (h : offBoxOK v lo hi = true)
    (h1 : lo ≤ d) (h2 : d ≤ hi) (h3 : d % 32 = 0) : OffOK v d := by
  cases v with
  | none => exact noMult_sound h h1 h2 h3
  | some v =>
    have h' := Bool.and_eq_true_iff.mp h
    show d = v
    rcases lt_trichotomy d v with hl | he | hg
    · exact (noMult_sound h'.1 h1 (by omega) h3).elim
    · exact he
    · exact (noMult_sound h'.2 (by omega) h2 h3).elim

theorem pairOK_of_box {K : CKind} {t : ℤ × ℤ × ℤ × ℕ} {phase : Phase} {c : Cell}
    {bt bc : Cell × Cell} (ht : Tile.Geometry.Segments.InBox bt.1 bt.2 (t.1, t.2.1, t.2.2.1))
    (hc : Tile.Geometry.Segments.InBox bc.1 bc.2 c)
    (h : pairBoxOK (allowedOff K phase) bt bc = true) :
    pairOK K t phase c = true := by
  apply pairOK_of
  intro hg
  obtain ⟨h1, h2, h3, h4⟩ := hg
  unfold Tile.Geometry.Segments.InBox at ht hc
  dsimp only at ht
  unfold pairBoxOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [decide_eq_true_eq] at h
    unfold Apart at h
    exfalso
    omega
  · exact offBoxOK_sound h (by omega) (by omega) h4

/-- One kernel check per kind, on the corners. -/
theorem boxesOK_all (K : CKind) : boxesOK K = true := by
  cases K <;> decide +kernel

theorem finitePairsOK_true : finitePairsOK = true := by
  unfold finitePairsOK
  refine List.all_eq_true.mpr fun K _ => List.all_eq_true.mpr fun t ht => ?_
  have htc : (t.1, t.2.1, t.2.2.1) ∈ Tile.Construction.Chain.Chain.cellsK K :=
      List.mem_map.mpr ⟨t, ht, rfl⟩
  obtain ⟨bt, hbt, htin⟩ := Tile.Construction.Chain.Chain.cellsK_covers K _ htc
  have hB := List.all_eq_true.mp (boxesOK_all K) bt hbt
  simp only [Bool.and_eq_true, List.all_eq_true] at hB
  obtain ⟨⟨⟨hS, hP⟩, hG⟩, hH⟩ := hB
  have key : ∀ {phase : Phase} {turns L : List Cell},
      Tile.Geometry.Segments.Covers L (Tile.Geometry.Segments.pieceBoxes turns) →
      (∀ bc ∈ Tile.Geometry.Segments.pieceBoxes turns,
        pairBoxOK (allowedOff K phase) bt bc = true) →
      ∀ c ∈ L, pairOK K t phase c = true := by
    intro phase turns L hL hb c hc
    obtain ⟨bc, hbc, hcin⟩ := hL c hc
    exact pairOK_of_box htin hcin (hb bc hbc)
  refine List.all_eq_true.mpr fun p hp => ?_
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨fun b hb => key (stationCells_covers p b) (hS p hp b hb), key (prefixCells_covers p) hP⟩,
    fun east he => key (segCells_covers p east) (hG east he)⟩, key (headCells_covers p) hH⟩

theorem bool_mem (b : Bool) : b ∈ [false, true] := by
  cases b <;> simp

theorem finitePairsOK_row (K : CKind) (t : ℤ × ℤ × ℤ × ℕ)
    (hK : K ∈ allK) (ht : t ∈ chainTmpl K) (p : Bool) :
    (([false, true].all fun b =>
        (stationCells p b).all fun c => pairOK K t .station c) &&
      (prefixCells p).all (pairOK K t .pre) &&
      ([false, true].all fun east =>
        (segCells p east).all fun c => pairOK K t (.segment east) c) &&
      (headCells p).all (pairOK K t .head)) = true := by
  have h := finitePairsOK_true
  simp only [finitePairsOK, List.all_eq_true] at h
  exact h K hK t ht p (bool_mem p)

/-- The finite certificate applies to every actual literal source cell, not
only to the aggregate Boolean checked above. -/
theorem pairOK_source (K : CKind) (t : ℤ × ℤ × ℤ × ℕ)
    (p b : Bool) (phase : Phase) (c : Cell)
    (hK : K ∈ allK) (ht : t ∈ chainTmpl K)
    (hc : SourcePiece p b phase c) : pairOK K t phase c = true := by
  have h := finitePairsOK_row K t hK ht p
  cases phase with
  | station =>
      have hABC := (Bool.and_eq_true_iff.mp h).1
      have hAB := (Bool.and_eq_true_iff.mp hABC).1
      have hA := (Bool.and_eq_true_iff.mp hAB).1
      have hb := List.all_eq_true.mp hA b (bool_mem b)
      exact List.all_eq_true.mp hb c hc
  | pre =>
      have hABC := (Bool.and_eq_true_iff.mp h).1
      have hAB := (Bool.and_eq_true_iff.mp hABC).1
      have hB := (Bool.and_eq_true_iff.mp hAB).2
      exact List.all_eq_true.mp hB c hc
  | segment east =>
      have hABC := (Bool.and_eq_true_iff.mp h).1
      have hC := (Bool.and_eq_true_iff.mp hABC).2
      have he := List.all_eq_true.mp hC east (bool_mem east)
      exact List.all_eq_true.mp he c hc
  | head =>
      have hD := (Bool.and_eq_true_iff.mp h).2
      exact List.all_eq_true.mp hD c hc

/-- A matching station literal must be a P cell with equal local x. -/
theorem station_match_forces_P
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p b : Bool) (c : Cell) (hc : c ∈ stationCells p b)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    K = .P ∧ t.1 = c.1 := by
  have h := pairOK_source K t p b .station c
    (Tile.Construction.Native.RegionShallow.mem_allK K) ht hc
  cases K <;> simp_all [pairOK, hgeom] <;> omega

/-- No prefix literal matches the cooriented shallow final-pass equation. -/
theorem prefix_match_impossible
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p : Bool) (c : Cell) (hc : c ∈ prefixCells p)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    False := by
  have h := pairOK_source K t p false .pre c
    (Tile.Construction.Native.RegionShallow.mem_allK K) ht hc
  cases K <;> simp_all [pairOK, hgeom] <;> omega

/-- A matching segment literal is west, against P, with x residue +32. -/
theorem segment_match_forces_P_west
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p east : Bool) (c : Cell) (hc : c ∈ segCells p east)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    east = false ∧ K = .P ∧ c.1 - t.1 = 32 := by
  have h := pairOK_source K t p false (.segment east) c
    (Tile.Construction.Native.RegionShallow.mem_allK K) ht hc
  cases east <;> cases K <;> simp_all [pairOK, hgeom] <;> omega

/-- A matching head literal is F or M, with x residue -32. -/
theorem head_match_forces_F_or_M
    (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) (ht : t ∈ chainTmpl K)
    (p : Bool) (c : Cell) (hc : c ∈ headCells p)
    (hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0) :
    (K = .F ∨ K = .M) ∧ t.1 - c.1 = 32 := by
  have h := pairOK_source K t p false .head c
    (Tile.Construction.Native.RegionShallow.mem_allK K) ht hc
  cases K <;> simp_all [pairOK, hgeom] <;> omega

end Tile.Construction.Chain.CrossTdnPairs



end

-- source: Tile.Construction.Chain.CrossSelectedDepth
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSelectedDepth

open Tile.Construction.Intake.Lane (lanePt)

open Tile.Construction.Native.RetentionNotch (depthOf)

open Tile.Construction.Model.ServiceInstallLayout (rotSide gX gY)

/-- The selected face is exactly 114 plus the lane's local y coordinate deep. -/
theorem selected_depth (n : ℕ) (s : Fin 4) (q : Tile.Geometry.Position 3) :
    depthOf (Tile.Construction.Model.Repr.halfScale n) s (lanePt n s q) = 114 + q 1 := by
  have hH := (Tile.Construction.Chain.RegionOwned.scale_facts n).1
  rw [hH]
  fin_cases s <;>
    simp [depthOf, lanePt, rotSide, gX, gY] <;> omega

end Tile.Construction.Chain.CrossSelectedDepth



end

-- source: Tile.Construction.Chain.CrossLiteralNoMatch
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossLiteralNoMatch

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Chain.ProbeTailScheduleEntryPieces (chainParts)

open Tile.Construction.Chain.CrossTdnPhysicalShape (TdnPieceAt)

open Tile.Construction.Chain.CrossTdnPairs

/-- No exact source literal, column, phase and legal physical slot satisfy
the normalized shallow final-pass equations at C+2=m+1. -/
theorem literal_no_match
    (C M m k : ℕ) (K : CKind) (col : ℤ)
    (t : ℤ × ℤ × ℤ × ℕ) (c : Cell)
    (hpart : (K, col) ∈ chainParts C M)
    (ht : t ∈ chainTmpl K)
    (hm : (m : ℤ) + 1 = (C : ℤ) + 2)
    (hy : t.2.1 ≤ 8)
    (hyrel : c.2.1 = t.2.1 + 17)
    (hzrel : t.2.2.1 = c.2.2 + 7)
    (hxrel : 32 * col + t.1 = c.1 - 32 * (k : ℤ) + 32 * (m : ℤ))
    (hphase : TdnPieceAt m k c) : False := by
  have hmod : (c.1 - t.1) % 32 = 0 := by omega
  have hgeom : t.2.1 ≤ 8 ∧ t.2.1 = c.2.1 - 17 ∧
      t.2.2.1 = c.2.2 + 7 ∧ (c.1 - t.1) % 32 = 0 := by
    exact ⟨hy, by omega, hzrel, hmod⟩
  rcases hphase with ⟨p, b, hc⟩ | ⟨p, hc, hk0⟩ |
      ⟨p, east, hc, heast⟩ | ⟨p, hc, hkm⟩
  · obtain ⟨hK, htx⟩ := station_match_forces_P K t ht p b c hc hgeom
    have hcol : col = (C : ℤ) + 2 := by
      simpa [hK] using (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainParts C M K
          col).1 hpart
    omega
  · exact prefix_match_impossible K t ht p c hc hgeom
  · obtain ⟨heastFalse, hK, hdelta⟩ :=
      segment_match_forces_P_west K t ht p east c hc hgeom
    have hcol : col = (C : ℤ) + 2 := by
      simpa [hK] using (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainParts C M K
          col).1 hpart
    rcases heast with ⟨htrue, -⟩ | ⟨hfalse, hkpos⟩
    · rw [heastFalse] at htrue
      cases htrue
    · omega
  · obtain ⟨hKM, hdelta⟩ := head_match_forces_F_or_M K t ht p c hc hgeom
    have hcol0 : 0 ≤ col := by
      have hp := (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainParts C M K col).1
          hpart
      rcases hKM with hF | hM
      · simp [hF] at hp
        omega
      · simp [hM] at hp
        omega
    omega

end Tile.Construction.Chain.CrossLiteralNoMatch



end

-- source: Tile.Construction.Chain.CrossFinalNotch
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalNotch

open Tile.Construction.Chain.RetentionHome (Site leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice destination)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Intake.LaneExtra (keyPos)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- An actual shallow chain/crossCells occurrence uses exactly one final TDN
pass, and its source row is seventeen above the chain template row. -/
theorem actual_final_notch
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : Tile.Construction.Model.Scale.Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
      u ∈ (Tile.Construction.Chain.CrossSplit.passTemplates n).cells s i ∧
      laneCell n e (keyPos x.1) =
        place n (slice.embed b) side ((leg n s).place i u) ∧
      Tile.Construction.Chain.RetentionCommit.face side s = e.2 ∧
      ((s = .c0tdn ∧ i = 11) ∨
       (s = .c1tdn ∧ i = 8) ∨
       (s = .c3tdn ∧ i = 2)) ∧
      u.2.1 = (keyPos x.1) 1 + 17 := by
  obtain ⟨side, s, i, u, hlo, hhi, hu, hp, hf⟩ :=
    Tile.Construction.Chain.CrossFaceSource.cross_source_face hx hy e b hc
  have hb : b = e.1 :=
    Tile.Construction.Chain.CrossFaceNormalize.chain_cross_source hx hy e b hc
  have hne := hc.1.2
  have hout : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) := by
    intro hin
    apply hne
    rw [hp, Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
  have hcoord :
      Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) =
      lanePt n e.2 (keyPos x.1) := by
    have h := hp
    unfold Tile.Construction.Intake.Lane.laneCell at h
    rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n (slice.embed b)
        (Tile.Construction.Chain.RetentionCommit.face side s), hf, hb,
      ← Tile.Construction.Model.ServiceInstallLayout.embed_destination e] at h
    have h' := congrArg
      (Tile.Construction.Model.ServiceModel.centred n (slice.embed (destination e))) h
    simpa only [Tile.Construction.Model.ServiceModel.centred_at, hf] using h'.symm
  rw [hf] at hcoord
  have hylo : 2 ≤ (keyPos x.1) 1 :=
    (Tile.Construction.Chain.CrossFaceNormalize.chainIdx_shallow_xy hx hy).2.2.1
  have hd : 113 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Chain.RetentionCommit.face side s)
      (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side)) := by
    rw [hf, hcoord, Tile.Construction.Chain.CrossSelectedDepth.selected_depth]
    omega
  obtain ⟨hsite, hdepth, -⟩ :=
    Tile.Construction.Native.RetentionNotch.notch_is_tdn12 n side s i u hlo hhi
      ((Tile.Construction.Chain.CrossSplit.passTemplates n).box s i u hu) hout hd
  rw [hf, hcoord, Tile.Construction.Chain.CrossSelectedDepth.selected_depth] at hdepth
  refine ⟨side, s, i, u, hlo, hhi, hu, hp, hf, hsite, ?_⟩
  omega

end Tile.Construction.Chain.CrossFinalNotch



end

-- source: Tile.Construction.Chain.CrossFinalTdnSource
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalTdnSource

open Tile.Construction.Chain.RetentionHome (Site leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice)

open Tile.Construction.Intake.Lane (laneCell)

open Tile.Construction.Intake.LaneExtra (keyPos)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)

open Tile.Construction.Chain.Templates (tdnCells)

/-- Every actual shallow chain crossing has an original generated TDN cell
at one of the three final passes, with its exact local row relation. -/
theorem actual_final_tdn_source
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : Tile.Construction.Model.Scale.Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
      u ∈ (Tile.Construction.Chain.CrossSplit.passTemplates n).cells s i ∧
      u ∈ tdnCells n ∧
      laneCell n e (keyPos x.1) =
        place n (slice.embed b) side ((leg n s).place i u) ∧
      Tile.Construction.Chain.RetentionCommit.face side s = e.2 ∧
      ((s = .c0tdn ∧ i = 11) ∨
       (s = .c1tdn ∧ i = 8) ∨
       (s = .c3tdn ∧ i = 2)) ∧
      u.2.1 = (keyPos x.1) 1 + 17 := by
  obtain ⟨side, s, i, u, hlo, hhi, hu, hp, hf, hsite, hrow⟩ :=
    Tile.Construction.Chain.CrossFinalNotch.actual_final_notch hx hy e b hc
  have hkind :=
    (Tile.Construction.Chain.CrossSiteExact.passTemplates_cells_exact n s i u).1 hu
  have htdn : u ∈ tdnCells n := by
    rcases hsite with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simpa [Tile.Construction.Chain.CrossSiteKinds.siteTag,
        Tile.Construction.Chain.Templates.kindCells] using hkind
  exact ⟨side, s, i, u, hlo, hhi, hu, htdn, hp, hf, hsite, hrow⟩

end Tile.Construction.Chain.CrossFinalTdnSource



end

-- source: Tile.Construction.Chain.CrossFinalZ
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalZ

open Tile.Construction.Chain.RetentionHome (Site leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice)

open Tile.Construction.Intake.Lane (laneCell)

open Tile.Construction.Intake.LaneExtra (keyPos)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)

open Tile.Construction.Chain.Templates (tdnCells)

/-- The three actual final TDN legs all have local height seven. -/
theorem final_site_z (n : ℕ) (s : Site) (i : ℤ)
    (u : Tile.Construction.Model.Scale.Pt)
    (hs : (s = .c0tdn ∧ i = 11) ∨
      (s = .c1tdn ∧ i = 8) ∨
      (s = .c3tdn ∧ i = 2)) :
    ((leg n s).place i u).2.2 = 7 + u.2.2 := by
  rw [Tile.Construction.Chain.RetentionHome.leg_place_z]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Tile.Construction.Chain.RetentionHome.leg]

end Tile.Construction.Chain.CrossFinalZ



end

-- source: Tile.Construction.Chain.CrossFinalX
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalX

open Tile.Construction.Chain.RetentionHome (Site leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice destination)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Intake.LaneExtra (keyPos)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)

open Tile.Construction.Chain.Templates (tdnCells)

/-- Exact tangential relation for a final TDN leg, in its own receiver face. -/
theorem final_local_x (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ)
    (u : Tile.Construction.Model.Scale.Pt) (q : Tile.Geometry.Position 3)
    (hs : (s = .c0tdn ∧ i = 11) ∨
      (s = .c1tdn ∧ i = 8) ∨
      (s = .c3tdn ∧ i = 2))
    (hcoord : Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) =
      lanePt n (Tile.Construction.Chain.RetentionCommit.face side s) q) :
    q 0 = u.1 := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases side <;>
    simp [Tile.Construction.Chain.RetentionCommit.face,
        Tile.Construction.Chain.RetentionCommit.faceIdx,
      Tile.Construction.Chain.RetentionCommit.recv, Tile.Construction.Chain.RetentionCommit.dirOf,
      Tile.Construction.Chain.RetentionHome.leg, Tile.Construction.Chain.RetentionHome.Leg.place,
      Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
          Tile.Construction.Intake.Lane.lanePt,
      Tile.Construction.Model.ServiceInstallLayout.rotSide,
          Tile.Construction.Model.ServiceInstallLayout.gX,
      Tile.Construction.Model.ServiceInstallLayout.gY, Tile.Construction.Model.Scale.px]
          at hcoord <;>
    omega

end Tile.Construction.Chain.CrossFinalX



end

-- source: Tile.Construction.Chain.CrossFinalXYZ
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalXYZ

open Tile.Construction.Chain.RetentionHome (leg)

open Tile.Construction.Model.ServiceInstallLayout (slice destination)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Intake.LaneExtra (keyPos)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)

open Tile.Construction.Chain.Templates (tdnCells)

/-- The x, y, and z equations refer to the same generated TDN cell. -/
theorem actual_final_xyz
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    ∃ u ∈ tdnCells n,
      u.1 = (keyPos x.1) 0 ∧
      u.2.1 = (keyPos x.1) 1 + 17 ∧
      (keyPos x.1) 2 = 7 + u.2.2 := by
  obtain ⟨side, s, i, u, -, -, -, htdn, hp, hf, hs, hyrow⟩ :=
    Tile.Construction.Chain.CrossFinalTdnSource.actual_final_tdn_source hx hy e b hc
  have hb : b = e.1 :=
    Tile.Construction.Chain.CrossFaceNormalize.chain_cross_source hx hy e b hc
  have hcoord :
      Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) =
      lanePt n (Tile.Construction.Chain.RetentionCommit.face side s) (keyPos x.1) := by
    have h := hp
    unfold Tile.Construction.Intake.Lane.laneCell at h
    rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n (slice.embed b)
        (Tile.Construction.Chain.RetentionCommit.face side s), hf, hb,
      ← Tile.Construction.Model.ServiceInstallLayout.embed_destination e] at h
    have h' := congrArg
      (Tile.Construction.Model.ServiceModel.centred n (slice.embed (destination e))) h
    simpa only [Tile.Construction.Model.ServiceModel.centred_at, hf] using h'.symm
  have hxcoord := Tile.Construction.Chain.CrossFinalX.final_local_x n side s i u (keyPos x.1) hs
      hcoord
  have hz := congrFun hp 2
  have hslic : (slice.embed b) 2 = 0 := rfl
  rw [Tile.Construction.Chain.CrossStageDepth.laneCell_z,
      Tile.Construction.Intake.LaneExtra.keyPos_2,
    Tile.Construction.Chain.RetentionHome.place_z, hslic, mul_zero, zero_add,
    Tile.Construction.Chain.CrossFinalZ.final_site_z n s i u hs] at hz
  have hz' : (keyPos x.1) 2 = 7 + u.2.2 := by
    rw [Tile.Construction.Intake.LaneExtra.keyPos_2]
    omega
  exact ⟨u, htdn, hxcoord.symm, hyrow, hz'⟩

end Tile.Construction.Chain.CrossFinalXYZ



end

-- source: Tile.Construction.Chain.CrossShallowDisjoint
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossShallowDisjoint

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx)

open Tile.Construction.Intake.Lane (laneCell)

open Tile.Construction.Intake.LaneExtra (keyPos)

open Tile.Construction.Chain.ProbeTailScheduleEntryPieces (chainParts)

/-- Exact shallow disjointness for the original chain and crossing generators.
The sender macroblock and M remain arbitrary. -/
theorem shallow_not_cross
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro) :
    laneCell n e (keyPos x.1) ∉
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b := by
  intro hc
  obtain ⟨u, hu, hux, huy, hqz⟩ :=
    Tile.Construction.Chain.CrossFinalXYZ.actual_final_xyz hx hy e b hc
  obtain ⟨m, k, c, hm, -, hphase, hU⟩ :=
    Tile.Construction.Chain.CrossTdnPhysicalShape.tdnCells_physical_shape n hu
  have hxroute : x ∈ chainRouteIdx (chainParts (Tile.Construction.Model.PayloadScale.r5C n) M) := by
    simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
        Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
  obtain ⟨part, hpart, t, ht, hcoord⟩ :=
    Tile.Construction.Intake.LaneExtra.mem_chainRouteIdx
        (chainParts (Tile.Construction.Model.PayloadScale.r5C n) M) x hxroute
  rcases part with ⟨K, col⟩
  have hCL : (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 =
      Tile.Construction.Chain.RetentionHome.Lz n := by
    have h := congrArg (fun z : ℕ => (z : ℤ)) (Tile.Construction.Model.PayloadScale.r5C_add_two n)
    simpa [Tile.Construction.Chain.RetentionHome.Lz] using h
  have hm' : (m : ℤ) + 1 = (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 := by omega
  have hty : t.2.1 ≤ 8 := by
    rw [hcoord] at hy
    simpa using hy
  have hyrel : c.2.1 = t.2.1 + 17 := by
    have hcy := congrArg (fun p : Tile.Construction.Model.Scale.Pt => p.2.1) hU
    change u.2.1 = c.2.1 at hcy
    have hqy : (keyPos x.1) 1 = t.2.1 := by rw [hcoord]; rfl
    omega
  have hzrel : t.2.2.1 = c.2.2 + 7 := by
    have hcz := congrArg (fun p : Tile.Construction.Model.Scale.Pt => p.2.2) hU
    change u.2.2 = c.2.2 at hcz
    have hqz' : (keyPos x.1) 2 = t.2.2.1 := by rw [hcoord]; rfl
    omega
  have hxrel : 32 * col + t.1 = c.1 - 32 * (k : ℤ) + 32 * (m : ℤ) := by
    have hcx := congrArg (fun p : Tile.Construction.Model.Scale.Pt => p.1) hU
    have hqx : (keyPos x.1) 0 = 32 * col + t.1 := by rw [hcoord]; rfl
    omega
  exact Tile.Construction.Chain.CrossLiteralNoMatch.literal_no_match
    (Tile.Construction.Model.PayloadScale.r5C n) M m k K col t c hpart ht hm' hty hyrel hzrel hxrel
        hphase

end Tile.Construction.Chain.CrossShallowDisjoint



end

-- source: Tile.Construction.Chain.CrossDisjoint
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossDisjoint

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx)

open Tile.Construction.Intake.Lane (laneCell)

open Tile.Construction.Intake.LaneExtra (keyPos)

open Tile.Construction.Chain.ProbeTailScheduleEntryPieces (chainParts)

/-- The original chain generator cannot produce a crossing cell at any sender
macroblock, for any intake orientation. -/
theorem chain_not_cross
    {n : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n))
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro) :
    laneCell n e (keyPos x.1) ∉
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b := by
  by_cases hy : x.1.2.1 ≤ 8
  · exact Tile.Construction.Chain.CrossShallowDisjoint.shallow_not_cross hx hy e b
  · have hM := Tile.Construction.Model.PayloadScale.r5M_le_r5C n
    have hbound := Tile.Construction.Probe.ScheduleIdx.chainIdx_bound
      (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n) hM x
          hx
    have hxroute : x ∈ chainRouteIdx
        (chainParts (Tile.Construction.Model.PayloadScale.r5C n)
            (Tile.Construction.Model.PayloadScale.r5M n)) := by
      simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
          Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
    have hyz := Tile.Construction.Intake.LaneExtra.chainRouteIdx_box _ x hxroute
    have hscale := Tile.Construction.Chain.RegionOwned.scale_facts n
    have hb : Tile.Construction.Chain.RegionOwned.InLaneBox n
        (Tile.Construction.Model.PayloadScale.r5C n) 0 (keyPos x.1) := by
      refine ⟨Tile.Construction.Model.PayloadScale.r5C_le_Lz n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      all_goals simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
          Tile.Construction.Intake.LaneExtra.keyPos_1,
        Tile.Construction.Intake.LaneExtra.keyPos_2] <;> omega
    have hydeep : 9 ≤ (keyPos x.1) 1 := by
      simp only [Tile.Construction.Intake.LaneExtra.keyPos_1]
      omega
    exact Tile.Construction.Chain.RegionOwned.deep_not_cross hb hydeep e
      (Tile.Construction.Chain.CrossSplit.passTemplates n) b

end Tile.Construction.Chain.CrossDisjoint



end

-- source: Tile.Construction.Native.Writers
section

set_option autoImplicit false

namespace Tile.Construction.Native.Writers

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Intake.LaneExtra (keyPos)

/-- **The seam field, unconditionally**: no crossing cell of any sender is a
receiver-family cell (so `cross_recv_hand` holds vacuously). -/
theorem cross_not_recv_proof (n : ℕ) (b c : Macro) (p : Cell)
    (hp : p ∈ crossCells n (Tile.Construction.Chain.CrossSplit.passTemplates n) b)
        (hr : p ∈ recvOwn n c) :
    False := by
  rcases hr with ⟨e, -, q, hb, hy, rfl⟩ | ⟨e, -, x, hx, rfl⟩
  · exact Tile.Construction.Chain.RegionOwned.deep_not_cross hb hy e _ b hp
  · exact Tile.Construction.Chain.CrossDisjoint.chain_not_cross hx e b hp

end Tile.Construction.Native.Writers



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Native in
open Tile.Construction.Native.Writers in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3) in
open Tile.Construction.Probe.CrossBlock in
open Tile.Construction.Model.ServiceInstallLayout in
open Tile.Construction.Model.ServiceModel in
open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_) in
open Tile.Construction.Model.Scale (Pt) in
open Tile.Construction.Chain.RetentionHome (Lz hz) in
open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx) in
open Tile.Construction.Intake.Lane (laneCell lanePt) in
open Tile.Construction.Intake.LaneExtra (keyPos) in
theorem solution :
    ∀ (n : ℕ) (b c : Macro) (p : Cell)
    (hp : p ∈ crossCells n (Tile.Construction.Chain.CrossSplit.passTemplates n) b)
        (hr : p ∈ recvOwn n c),
    False :=
  @Tile.Construction.Native.Writers.cross_not_recv_proof
end
