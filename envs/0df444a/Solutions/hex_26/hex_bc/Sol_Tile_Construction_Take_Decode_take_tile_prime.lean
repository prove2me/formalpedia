-- Prove2me | solution 1 for Tile.Construction.Take.Decode.take_tile_prime
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:51:39.443076+00:00
-- url     : https://prove2.me/submissions/909a2f54-2891-4ffa-882d-ac48fb623ee1

import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Definitions.hex_df.hex_56.Def_Tile_Construction_Select_SkipRows
import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Definitions.hex_93.hex_77.Def_Tile_Construction_Select_Station
import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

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

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint ab cd hab)⟩

theorem notMem_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs) {e : Pt}
    (h : PointOff e bs) : e ∉ L := by
  intro he
  obtain ⟨bx, hbx, hin⟩ := hc e he
  exact h bx hbx hin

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

/-- **A polyline has no repeated cell** if its segment boxes are pairwise apart and its first
corner lies in none of them. -/
theorem nodup_polyline {a : Pt} {rest : List Pt} (h : (segPairs a rest).Pairwise SegmentApart)
    (ha : PointOff a ((segPairs a rest).map (fun ab => (firstStep ab.1 ab.2, ab.2)))) :
    (polyline (a :: rest)).Nodup := by
  simp only [polyline]
  refine List.nodup_cons.mpr ⟨notMem_of_covers (covers_polyFrom a rest) ha, ?_⟩
  rw [polyFrom_eq_flatMap]
  exact pairSegments_nodup _ h

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

/-- The bounded substring check excludes every valid UTF-8 match position. -/
theorem noMatchRange_sound (s pattern : String) (hp : pattern ≠ "") (lo hi : Nat)
    (check : NoMatchRange s pattern lo hi) (p : s.toSlice.Pos)
    (hlo : lo ≤ p.offset.byteIdx) (hhi : p.offset.byteIdx < hi) :
    ¬ MatchesAt pattern p := by
  intro hm
  obtain ⟨q, hq⟩ := matchesAt_iff_exists_isLongestMatchAt.mp hm
  have hoff := ForwardStringSearcher.offset_of_isLongestMatchAt hp hq
  have heq := (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mp hq
  have hbound : p.offset.byteIdx < s.utf8ByteSize + 1 := by
    have h := p.le_endPos
    simp only [Slice.Pos.le_iff, Pos.Raw.le_iff, Slice.offset_endPos,
      Slice.byteIdx_rawEndPos, String.utf8ByteSize_toSlice] at h
    omega
  apply check ⟨p.offset.byteIdx, hbound⟩ hlo hhi
  simpa [hoff] using heq

theorem replace_of_oneMatch_raw (s pattern replacement beforeText afterText : String)
    (hp : pattern ≠ "") (cert : OneMatchCert s pattern beforeText afterText) :
    s.replace pattern replacement = beforeText ++ replacement ++ afterText := by
  obtain ⟨p, q, hpre, hpost, before, after, matchBytes, prefix_eq, suffix_eq⟩ := cert
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos p, .matched p q, .rejected q s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · intro x _ hhi
      apply noMatchRange_sound s pattern hp 0 p.offset.byteIdx before x (Nat.zero_le _)
      exact hhi
    · apply IsValidSearchFrom.matched
      · apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mpr
        simpa using matchBytes
      · apply IsValidSearchFrom.mismatched hpost
        · intro x hlo hhi
          apply noMatchRange_sound s pattern hp q.offset.byteIdx s.utf8ByteSize after x hlo
          simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
        · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [prefix_eq, suffix_eq, String.append_assoc]

/-- One source substitution, stated only through its semantic certificate. -/
theorem replace_of_oneMatch (s pattern replacement beforeText afterText : String)
    (hp : pattern ≠ "") (cert : OneMatchCert s pattern beforeText afterText) :
    s.replace pattern replacement = beforeText ++ replacement ++ afterText :=
  replace_of_oneMatch_raw s pattern replacement beforeText afterText hp cert

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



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

-- source: Tile.Construction.Select.Station
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFStation

open Tile.Geometry

open Tile.Geometry.Segments (Pt polyline polyFrom segPairs pieceBoxes InBox Covers covers_polyline nodup_polyline)

open Tile.Checker.TreeStock (tripleKey)

/-- **The installed shapes are the rule**: the cells are the corner polyline, the modes are
`modeRule`. The one comparison with the installed literal shapes. -/
theorem station_rule (odd b bp : Bool) :
    (((stock odd).slots b bp).map Prod.fst).map tripleKey = polyline (stationCorners odd b bp) ∧
      ((stock odd).slots b bp).map (fun s => s.2.2) = modeRule odd b bp := by
  cases odd <;> cases b <;> cases bp <;> exact ⟨rfl, by decide +kernel⟩

/-- **No shape repeats a cell**: the half-open segment boxes are pairwise apart and the first
corner lies in none of them. -/
theorem station_nodup (odd b bp : Bool) : (polyline (stationCorners odd b bp)).Nodup := by
  cases odd <;> cases b <;> cases bp <;>
    exact nodup_polyline (by decide +kernel) (by decide +kernel)

theorem geomBox_sound {bx : Pt × Pt} {q : Pt} (hq : InBox bx.1 bx.2 q)
    (h : geomBox bx = true) : geomPt q = true := by
  obtain ⟨⟨ax, ay, az⟩, ⟨bvx, bvy, bvz⟩⟩ := bx
  obtain ⟨qx, qy, qz⟩ := q
  simp only [InBox] at hq
  simp only [geomBox, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  simp only [geomPt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Prod.mk.injEq]
  omega

/-- **Every cell of a shape passes the extent test**: so does every segment box. -/
theorem station_geom (odd b bp : Bool) :
    ∀ q ∈ polyline (stationCorners odd b bp), geomPt q = true := by
  have hb : ∀ bx ∈ pieceBoxes (stationCorners odd b bp), geomBox bx = true := by
    apply List.all_eq_true.mp
    cases odd <;> cases b <;> cases bp <;> decide +kernel
  intro q hq
  obtain ⟨bx, hbx, hin⟩ := covers_polyline _ q hq
  exact geomBox_sound hin (hb bx hbx)

/-- Neither exit cell lies on a shape (it fails the extent test). -/
theorem exit_not_mem (odd b bp final : Bool) :
    tripleKey (Data.exitPos final) ∉ polyline (stationCorners odd b bp) := by
  intro h
  have hg := station_geom odd b bp _ h
  cases final <;> revert hg <;> decide

/-- No shape repeats a cell, and the exit cell is not on it (`Data.WF.nodup`). -/
theorem data_nodup (odd : Bool) : ∀ b bp final : Bool,
    ((((stock odd).slots b bp).map Prod.fst) ++ [Data.exitPos final]).Nodup := by
  intro b bp final
  apply List.Nodup.of_map tripleKey
  rw [List.map_append, List.map_cons, List.map_nil, (station_rule odd b bp).1]
  exact Tile.Geometry.Segments.nodup_append_single (station_nodup odd b bp)
    (exit_not_mem odd b bp final)

end Tile.Construction.Select.Select.BFStation



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- No shape repeats a cell and no exit cell lies on a shape: the shapes are corner polylines
(`BFStation.station_rule`, `BFStation.data_nodup`). -/
theorem data_nodup : ∀ b bp final : Bool,
    (((data.slots b bp).map Prod.fst) ++ [exitPos final]).Nodup :=
  BFStation.data_nodup false

end Tile.Construction.Select.Select.BF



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

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem stock_cbpFamily (De Do : Data) :
    (cbpFamily De Do).stock =
      De.stock.image (GlueLift.liftTile fun l => (false, l)) ∪
        Do.elbow.stock.image (GlueLift.liftTile fun l => (true, l)) := by
  simp only [cbpFamily, Tile.Construction.Family.Family.stock_union,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_ofFinset]

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Family.Select
section

set_option autoImplicit false

namespace Tile.Construction.Family.Select

open Tile.ATAM Tile.Construction.Select.Select

theorem cbp_data (d : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbp d = Tile.Construction.Passes.Cbp.Elbow.cbpFamily
        (evenData d) (oddData d) := by
  fin_cases d <;> rfl

end Tile.Construction.Family.Select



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

-- source: Tile.Construction.Select.Decoder
section

set_option autoImplicit false

namespace Tile.Construction.Select.Decoder

open Tile.ATAM Tile.Construction.Select.Select

/-- Skipping a nonmatching prefix commutes with dropping that prefix.
This is an induction on the recursive elbow rewrite, independent of any
particular SELECT family or list length. -/
theorem elbowSlots_drop_of_skips {n : Nat} {slots : List Slot}
    (h : SkipsStore n slots) :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots slots).drop n =
      Tile.Construction.Passes.Cbp.Elbow.elbowSlots (slots.drop n) := by
  induction h with
  | zero slots => rfl
  | step a b c rest n noMatch tail ih =>
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, noMatch]
      simpa only [Bool.false_eq_true, if_false, List.drop_succ_cons] using ih

/-- After the eight unchanged source slots, the head is the commit cell at
`(0,-1,0)`, with the store bond moved by `saKind` and choice mode retained. -/
theorem odd_elbow_commit_head (d : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.oddData d).elbow.slots false bp).drop 8).head? =
      some (pos 0 (-1) 0,
        Tile.Construction.Passes.Cbp.Elbow.saKind ((Tile.Construction.Family.Select.oddData
            d).choiceKind false bp),
        Mode.choice) := by
  change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots
    ((Tile.Construction.Family.Select.oddData d).slots false bp)).drop 8).head? = _
  rw [elbowSlots_drop_of_skips (odd_source_skips_commit_prefix d bp)]
  fin_cases d <;> cases bp <;> rfl

/-- The transformed choice slot belongs to the source elbow shape, without
stock lookup, well-formedness assumptions, or a carried decoder premise. -/
theorem odd_elbow_commit_mem (d : Fin 4) (bp : Bool) :
    ((pos 0 (-1) 0,
      Tile.Construction.Passes.Cbp.Elbow.saKind ((Tile.Construction.Family.Select.oddData
          d).choiceKind false bp),
      Mode.choice) : Slot) ∈
        (Tile.Construction.Family.Select.oddData d).elbow.slots false bp := by
  exact List.mem_of_mem_drop
    (List.mem_of_mem_head? (odd_elbow_commit_head d bp))

end Tile.Construction.Select.Decoder



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- Constructor reduction exposes only the commit face; neither rows nor
stock nor source labels are evaluated. -/
theorem commitTile_up (d : Fin 4) (odd bp : Bool) (r : Row) :
    commitTile d odd bp r zp = some (storeClass odd bp, [r.s, r.t]) := by
  fin_cases d <;> cases odd <;> cases bp <;> rfl

/-- The read-zero odd constructor really occurs in the elbowed source shape. -/
theorem odd_commit_mem (d : Fin 4) (bp : Bool) :
    ((pos 0 (-1) 0, commitKind d true bp, Mode.choice) : Slot) ∈
      (Tile.Construction.Family.Select.oddData d).elbow.slots false bp :=
  Tile.Construction.Select.Decoder.odd_elbow_commit_mem d bp

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

/-- The recipe rotates only horizontally, so the actual upward commit
face retains its source store spelling with the fixed frame suffix. -/
theorem renderedCommit_up (d : Fin 4) (odd bp : Bool) (r : Row) :
    renderedCommit d odd bp r zp =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          d)
        (Tile.Construction.Family.SelectSpelling.spell d (odd,
            (storeClass odd bp, [r.s,r.t])))) := by
  have hz : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      d).val)).symm zp = zp := by
    fin_cases d <;> rfl
  unfold renderedCommit renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, hz, GlueLift.liftTile_apply, commitTile_up]
  rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Native.SelectClassifierSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

/-- Move a bounded source lookup to the list representation without unfolding
an array literal or evaluating its size in the certificate term. -/
theorem template_lookup_of_list (templates : Array (Nat × Bool × String))
    (i : Nat) (value : Nat × Bool × String)
    (h : templates.toList[i]? = some value) : templates[i]? = some value :=
  (Array.getElem?_toList (xs := templates) (i := i)).symm.trans h

theorem even_template_112 :
    Tile.Construction.Family.SelectSpelling.evenTemplates[112]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,0,e:k{1},sa-sb]]]") := by
  apply template_lookup_of_list
  rfl

theorem even_template_184 :
    Tile.Construction.Family.SelectSpelling.evenTemplates[184]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,1,e:k{1},sa-sb]]]") := by
  apply template_lookup_of_list
  rfl

theorem odd_template_116 :
    Tile.Construction.Family.SelectSpelling.oddTemplates[116]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,0,o:k{1},sa-sa2]]]") := by
  apply template_lookup_of_list
  rfl

theorem odd_template_194 :
    Tile.Construction.Family.SelectSpelling.oddTemplates[194]? =
      some (2, false, "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,1,o:k{1},sa-sa2]]]") := by
  apply template_lookup_of_list
  rfl

/-- A store template selects the station array and performs two substitutions.
All arrays remain variables while this control-flow equation is checked. -/
theorem sourceRenderer_store (templates : Array (Nat × Bool × String))
    (privateLabels keyNames stationNames : Array String) (c s t : Nat) (text : String)
    (h : templates[c]? = some (2, false, text)) :
    sourceRenderer templates privateLabels keyNames stationNames (c, [s,t]) =
      (do
        let a ← stationNames[s]?
        let b ← stationNames[t]?
        pure ((text.replace "{0}" a).replace "{1}" b)) := by
  unfold sourceRenderer
  dsimp only
  rw [h]
  rfl

/-- Reduction of the source renderer at the actual four store classes;
state-name lookup stays symbolic and can fail for arbitrary numeric rows. -/
theorem nativeSpell_store_eq (odd bp : Bool) (s t : Nat) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (storeClass odd bp, [s,t]) =
      (do
        let a ← Tile.Construction.Family.SelectSpelling.stationNames[s]?
        let b ← Tile.Construction.Family.SelectSpelling.stationNames[t]?
        pure (((storeTemplate odd bp).replace "{0}" a).replace "{1}" b)) := by
  have ht : (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[storeClass odd bp]? =
      some (2, false, storeTemplate odd bp) := by
    cases odd <;> cases bp
    · change Tile.Construction.Family.SelectSpelling.evenTemplates[112]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,0,e:k{1},sa-sb]]]")
      exact even_template_112
    · change Tile.Construction.Family.SelectSpelling.evenTemplates[184]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[e,e:k{0},0,1,e:k{1},sa-sb]]]")
      exact even_template_184
    · change Tile.Construction.Family.SelectSpelling.oddTemplates[116]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,0,o:k{1},sa-sa2]]]")
      exact odd_template_116
    · change Tile.Construction.Family.SelectSpelling.oddTemplates[194]? =
        some (2, false,
          "c43-r1-BF0:north[north17[base,store[o,o:k{0},0,1,o:k{1},sa-sa2]]]")
      exact odd_template_194
  exact sourceRenderer_store
    (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates else
                    Tile.Construction.Family.SelectSpelling.evenTemplates)
    (if odd then Tile.Construction.Family.SelectSpelling.oddPrivate else
                    Tile.Construction.Family.SelectSpelling.evenPrivate)
    Tile.Construction.Family.SelectSpelling.keyNames
        Tile.Construction.Family.SelectSpelling.stationNames
    (storeClass odd bp) s t (storeTemplate odd bp) ht

/-- Structural successful store spelling: two source-name witnesses and
exact substitution. The statement keeps the large source array opaque. -/
theorem nativeSpell_store (odd bp : Bool) (s t : Nat) (v : String) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (storeClass odd bp, [s,t]) = some v ↔
      ∃ a, Tile.Construction.Family.SelectSpelling.stationNames[s]? = some a ∧
        ∃ b, Tile.Construction.Family.SelectSpelling.stationNames[t]? = some b ∧
          ((storeTemplate odd bp).replace "{0}" a).replace "{1}" b = v := by
  rw [nativeSpell_store_eq]
  change (Tile.Construction.Family.SelectSpelling.stationNames[s]?.bind fun a =>
    Tile.Construction.Family.SelectSpelling.stationNames[t]?.bind fun b =>
      some (((storeTemplate odd bp).replace "{0}" a).replace "{1}" b)) = some v ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq]

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Native.SelectClassifierCoverage
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

/-- Every valid read-zero row contributes its actual commit tile to the
corresponding source leaf, including the odd elbow transformation. -/
theorem commitTile_mem_source (d : Fin 4) (odd bp : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) (hread : r.b = false) (hwrite : r.bp = bp) :
    commitTile d odd bp r ∈
      (if odd then (Tile.Construction.Family.Select.oddData d).elbow else
                      Tile.Construction.Family.Select.evenData d).stock := by
  cases odd with
  | false =>
    apply (Tile.Construction.Family.Select.evenData d).tile_mem_stock r hr
      (pos 0 (-1) 0, commitKind d false bp, Mode.choice)
    rw [hread,hwrite]
    exact List.mem_iff_getElem?.mpr ⟨8, even_commit_getElem d bp⟩
  | true =>
    apply (Tile.Construction.Family.Select.oddData d).elbow.tile_mem_stock r hr
      (pos 0 (-1) 0, commitKind d true bp, Mode.choice)
    rw [hread,hwrite]
    exact odd_commit_mem d bp

/-- The tagged actual commit lies in the CBP side family for every source row. -/
theorem commitTile_tagged_mem (d : Fin 4) (odd bp : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) (hread : r.b = false) (hwrite : r.bp = bp) :
    GlueLift.liftTile (fun l => (odd,l)) (commitTile d odd bp r) ∈
        (Tile.Construction.Passes.Cbp.Elbow.cbp d).stock := by
  rw [Tile.Construction.Family.Select.cbp_data, Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
  have hm := commitTile_mem_source d odd bp r hr hread hwrite
  cases odd with
  | false => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hm,rfl⟩)
  | true => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hm,rfl⟩)

/-- Every valid source row renders into the exact installed physical SELECT
family. This proves family coverage before any write-bit decoding claim. -/
theorem renderedCommit_mem_physical (d : Fin 4) (odd bp : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) (hread : r.b = false) (hwrite : r.bp = bp) :
    renderedCommit d odd bp r ∈ (Tile.Construction.Family.Select.physicalFamily d).stock := by
  rw [Tile.Construction.Family.Select.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
  change _ ∈ ((Tile.Construction.Family.Select.stationStringFamily d).union
    (Tile.Construction.Family.SelectKeyedRoute.stringFamily d)).stock
  rw [Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_left
  rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift]
  refine Finset.mem_image.mpr ⟨_, commitTile_tagged_mem d odd bp r hr hread hwrite, ?_⟩
  funext q
  simp only [GlueLift.liftTile_apply, Option.map_map]
  rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Select.SkipRows
section

set_option autoImplicit false

namespace Tile.Construction.Select.SkipRows

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.SiteIndex

section Strings

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  unfold NoByte
  rw [String.toByteArray_append]
  exact NoByteBA.append hx hy

/-- A byte absent from the ten decimal digits is absent from every decimal numeral.
Induction on the digit list `Nat.toDigits_eq_if`; no bound on the number. -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  unfold NoByte
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by norm_num)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by norm_num)))

theorem getElem_of_eq {A B : ByteArray} (h : A = B) (i : ℕ) (hi : i < A.size) :
    A[i] = B[i]'(h ▸ hi) := by
  subst h
  rfl

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Replacing a pattern one of whose bytes is absent from `x` leaves `x` unchanged. -/
theorem replace_of_noByte (x pat r : String) (hpat : pat ≠ "") (hx0 : 0 < x.utf8ByteSize)
    (k : ℕ) (hk : k < pat.toByteArray.size) (b : UInt8) (hb : pat.toByteArray[k] = b)
    (hx : NoByte b x) : x.replace pat r = x := by
  have hlt : x.toSlice.startPos < x.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hx0
  have valid : IsValidSearchFrom pat x.toSlice.startPos
      [.rejected x.toSlice.startPos x.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ _ hmatch
      obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
      have hz := hbytes k hk
      have key : x.toSlice.copy.toByteArray = x.toByteArray := by rw [String.copy_toSlice]
      have hq : q.offset.byteIdx + k < x.toSlice.copy.toByteArray.size := by omega
      exact hx _ _ ((getElem_of_eq key _ hq).symm.trans (hz.symm.trans hb))
    · exact .endPos
  rw [replace_of_certificate x pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- One literal substitution between symbolic pieces: if the first pattern byte is
absent from the nonempty prefix `p` and the nonempty suffix `tail`, the only match is
the displayed one. -/
theorem replace_one_of_noByte (p pat tail r : String) (hpat : pat ≠ "")
    (hp0 : 0 < p.utf8ByteSize) (ht0 : 0 < tail.utf8ByteSize)
    (h0 : 0 < pat.toByteArray.size) (b : UInt8) (hb : pat.toByteArray[0] = b)
    (hp : NoByte b p) (ht : NoByte b tail) :
    (p ++ (pat ++ tail)).replace pat r = p ++ r ++ tail := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change p.utf8ByteSize ≤ (p ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < p.utf8ByteSize
    exact hp0
  have hpost : finish < s.endPos := by
    change (p ++ pat).utf8ByteSize < (p ++ (pat ++ tail)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (p ++ pat).toByteArray ++ tail.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmatch
    have hqi : q.offset.byteIdx < p.toByteArray.size := hq
    obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
    have hz := hbytes 0 h0
    have hq' : q.offset.byteIdx + 0 < s.copy.toByteArray.size := by omega
    have hz' := hz.trans (getElem_of_eq key0 _ hq')
    rw [ByteArray.getElem_append_left (by simpa using hqi)] at hz'
    exact hp _ _ (hz'.symm.trans hb)
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq _ hmatch
    have hqi : (p ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    obtain ⟨hlen, hbytes⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmatch
    have hz := hbytes 0 h0
    have hq' : q.offset.byteIdx + 0 < s.copy.toByteArray.size := by omega
    have hz' := hz.trans (getElem_of_eq key1 _ hq')
    rw [ByteArray.getElem_append_right (by simpa using hqi)] at hz'
    exact ht _ _ (hz'.symm.trans hb)
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (p ++ (pat ++ tail)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq, String.append_assoc]

end Strings

section Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Native.CommonSelectSourceDecoder

/-- Every source state name avoids the bytes of `{`, `B` and `U` (the initial bytes of
the placeholders and of the side token `BF0`, and the second byte of `FUP0`). -/
theorem stateName_noByte (s : StateName) (b : UInt8) (hb : b = 123 ∨ b = 66 ∨ b = 85) :
    NoByte b s.text := by
  rcases hb with rfl | rfl | rfl <;> cases s <;>
    first
    | decide
    | exact NoByte.append (by decide)
        (noByte_toString _ (by intro k hk; interval_cases k <;> decide) _)

/-- The first placeholder occurs once in each fixed store template; the replacement
string is arbitrary.  The certificate checks only the four fixed templates. -/
theorem store_first (odd bp : Bool) (a : String) :
    (storeTemplate odd bp).replace "{0}" a =
      "c43-r1-BF0" ++ storeHead odd ++ a ++ (storeMid odd bp ++ ("{1}" ++ storeEnd odd)) := by
  let s := storeTemplate odd bp
  let p : s.toSlice.Pos := s.toSlice.pos ⟨41⟩ (by cases odd <;> cases bp <;> decide)
  let q : s.toSlice.Pos := s.toSlice.pos ⟨44⟩ (by cases odd <;> cases bp <;> decide)
  have cert : OneMatchCert s "{0}" (firstBefore odd) (firstAfter odd bp) :=
    ⟨p, q, by cases odd <;> cases bp <;> decide,
      by cases odd <;> cases bp <;> decide,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel,
      by cases odd <;> cases bp <;> decide +kernel⟩
  rw [replace_of_oneMatch s "{0}" a (firstBefore odd) (firstAfter odd bp) (by decide) cert]
  have hA : firstAfter odd bp = storeMid odd bp ++ ("{1}" ++ storeEnd odd) := by
    cases odd <;> cases bp <;> decide +kernel
  rw [hA, firstBefore]

/-- The second placeholder, after a state name has been substituted for the first. -/
theorem store_second (odd bp : Bool) (s t : StateName) :
    ("c43-r1-BF0" ++ storeHead odd ++ s.text ++ (storeMid odd bp ++
        ("{1}" ++ storeEnd odd))).replace
        "{1}" t.text =
      "c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd := by
  have h0 : 0 < ("c43-r1-BF0" : String).utf8ByteSize := by decide
  have h := replace_one_of_noByte ("c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp)
    "{1}" (storeEnd odd) t.text (by decide)
    (by simp only [String.utf8ByteSize_append]; omega)
    (by cases odd <;> decide) (by decide) 123 (by decide)
    (NoByte.append (NoByte.append (NoByte.append (by decide) (by cases odd <;> decide +kernel))
      (stateName_noByte s 123 (Or.inl rfl))) (by cases odd <;> cases bp <;> decide +kernel))
    (by cases odd <;> decide +kernel)
  simp only [String.append_assoc] at h ⊢
  exact h

/-- The two side substitutions of `Tile.Construction.Family.SelectSpelling.sideSpell` on a filled
store label: one `BF0` occurrence, no `FUP0` occurrence (no `U` byte). -/
theorem store_side (d : Fin 4) (odd bp : Bool) (s t : StateName) :
    Tile.Construction.Family.SelectSpelling.sideSpell d
        ("c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) =
      "c43-r1-" ++ ("BF" ++ toString d.val) ++
        (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) := by
  unfold Tile.Construction.Family.SelectSpelling.sideSpell
  have hsplit : "c43-r1-BF0" ++ storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++
      storeEnd odd = "c43-r1-" ++ ("BF0" ++
        (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd)) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" from by decide]
    simp only [String.append_assoc]
  have hB (x : String) (hx : x = storeHead odd ∨ x = storeMid odd bp ∨ x = storeEnd odd)
      (b : UInt8) (hb : b = 66 ∨ b = 85) : NoByte b x := by
    rcases hx with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;>
      cases odd <;> cases bp <;> decide +kernel
  have hrest (b : UInt8) (hb : b = 66 ∨ b = 85) :
      NoByte b (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) := by
    have hs := stateName_noByte s b (by rcases hb with h | h <;> simp [h])
    have ht := stateName_noByte t b (by rcases hb with h | h <;> simp [h])
    exact NoByte.append (NoByte.append (NoByte.append (NoByte.append
      (hB _ (Or.inl rfl) b hb) hs) (hB _ (Or.inr (Or.inl rfl)) b hb)) ht)
      (hB _ (Or.inr (Or.inr rfl)) b hb)
  have hne : 0 < (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++
      storeEnd odd).utf8ByteSize := by
    have : 0 < (storeEnd odd).utf8ByteSize := by cases odd <;> decide
    simp only [String.utf8ByteSize_append]
    omega
  rw [hsplit, replace_one_of_noByte "c43-r1-" "BF0" _ _ (by decide) (by decide) hne
    (by decide) 66 (by decide) (by decide) (hrest 66 (Or.inl rfl))]
  have hc0 : 0 < ("c43-r1-" : String).utf8ByteSize := by decide
  apply replace_of_noByte _ "FUP0" _ (by decide)
    (by simp only [String.utf8ByteSize_append]; omega) 1 (by decide) 85 (by decide)
  refine NoByte.append (NoByte.append (by decide) (NoByte.append (by decide) ?_))
    (hrest 85 (Or.inr rfl))
  exact noByte_toString _ (by intro k hk; interval_cases k <;> decide) _

/-- The side-substituted filled template is the grammar store label. -/
theorem store_final (d : Fin 4) (odd bp : Bool) (s t : StateName) :
    "c43-r1-" ++ ("BF" ++ toString d.val) ++
        (storeHead odd ++ s.text ++ storeMid odd bp ++ t.text ++ storeEnd odd) =
      storeLabel d (if odd then .o else .e) bp s t := by
  unfold storeLabel
  rw [wrap_eq]
  apply String.toList_injective
  cases odd <;> cases bp <;>
    simp [storeHead, storeMid, storeEnd, Tile.Construction.Labels.SourceSpell.lab, stateSpell,
        bitText,
      Tile.Construction.Labels.SourceSpell.Parity.text, String.intercalate_cons_cons,
          String.intercalate_singleton,
      String.toList_append, List.append_assoc]

/-- **Step 3 (the source analysis §3.2).**  If both state indices of a row look up to source
state names, the source spelling of its commit store label (any side, parity and
written bit) is the grammar label `storeLabel`.  The two lookups are the only facts
used about the generated station-name array. -/
theorem renderedCommit_store_spelling_of_rowNames (d : Fin 4) (odd bp : Bool)
    (r : Tile.Construction.Select.Select.Row) {s t : StateName}
    (hs : Tile.Construction.Family.SelectSpelling.stationNames[r.s]? = some s.text)
    (ht : Tile.Construction.Family.SelectSpelling.stationNames[r.t]? = some t.text) :
    Tile.Construction.Family.SelectSpelling.spell d (odd, (storeClass odd bp, [r.s, r.t])) =
      storeLabel d (if odd then .o else .e) bp s t := by
  have hn : Tile.Construction.Family.SelectSpelling.nativeSpell? odd
      (storeClass odd bp, [r.s, r.t]) =
      some (((storeTemplate odd bp).replace "{0}" s.text).replace "{1}" t.text) :=
    (nativeSpell_store odd bp r.s r.t _).mpr ⟨_, hs, _, ht, rfl⟩
  unfold Tile.Construction.Family.SelectSpelling.spell
  rw [hn, Option.getD_some, store_first, store_second, store_side, store_final]

end Spelling

end Tile.Construction.Select.SkipRows



end

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

theorem semTakeB_spec (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ Tile.Construction.Take.Prime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,Tile.Construction.Take.Prime.SemTake]

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : Tile.Construction.Native.CommonSelectSourceDecoder.StateName)
    (hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧
        Tile.Construction.Take.Prime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Keys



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

open Tile.Geometry.Segments (axisSegment axisSegment_nodup polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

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

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

theorem toPt_pos (x y z : ℤ) : toPt (pos x y z) = (x, y, z) := by
  simp [toPt, pos]

theorem toPt_inj {p q : Position 3} (h : toPt p = toPt q) : p = q := by
  simp only [toPt, Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

/-- The station polyline begins with the reader points (a computation on the corners only). -/
theorem reader_take (b bp : Bool) :
    (Tile.Geometry.Segments.polyline (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners false
        b bp)).take 10 =
      readerPts b := by
  cases b <;> cases bp <;> decide

/-- Slot `j < 10` of an even shape sits at reader point `j`
(`Tile.Construction.Select.SlotGeometry.even_points`). -/
theorem slot_pt (i : Fin 4) (b bp : Bool) (j : ℕ) (hj : j < 10) :
    (((Tile.Construction.Family.Select.evenData i).slots b bp)[j]?).map
        (fun z => Tile.Construction.Passes.Cbp.Level.toPt z.1) =
      (readerPts b)[j]? := by
  rw [Tile.Construction.Family.Select.evenData_slots i, ← List.getElem?_map,
      Tile.Construction.Select.SlotGeometry.even_points,
    ← reader_take b bp, List.getElem?_take_of_lt hj]

/-- A slot position below index `10`, from the reader points. -/
theorem slot_any (i : Fin 4) (b bp : Bool) (j : ℕ) (hj : j < 10) (x y w : ℤ)
    (h : (readerPts b)[j]? = some (x, y, w)) :
    (((Tile.Construction.Family.Select.evenData i).slots b bp)[j]?).any
        (fun z => decide (z.1 = pos x y w)) =
      true := by
  have h1 := slot_pt i b bp j hj
  rw [h] at h1
  cases hz : ((Tile.Construction.Family.Select.evenData i).slots b bp)[j]? with
  | none => rw [hz] at h1; simp at h1
  | some z =>
      rw [hz] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      have hz1 : z.1 = pos x y w :=
        Tile.Construction.Select.SlotGeometry.toPt_inj (h1.trans
            (Tile.Construction.Select.SlotGeometry.toPt_pos x y w).symm)
      simp [hz1]

/-- The commit slot `8` of a read-zero shape: the installed choice slot
(`Tile.Construction.Native.SelectClassifier.even_commit_getElem`). -/
theorem commit_slot (i : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).any (fun z =>
      decide (z.1 = pos 0 (-1) 0) &&
        decide (z.2.1 = Tile.Construction.Native.SelectClassifier.commitKind i false bp)) =
            true := by
  rw [Tile.Construction.Native.SelectClassifier.even_commit_getElem i bp]
  simp

/-- The commit, its parents, the fork and the read-one choice: the commit slot is the installed
choice slot `8` (`Tile.Construction.Native.SelectClassifier.even_commit_getElem`), the other cells
are reader points of the station corners. -/
theorem commitAll_eq (i : Fin 4) : commitAll i (Tile.Construction.Family.Select.evenData i) =
    true := by
  have h8 := commit_slot i
  unfold commitAll
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_assoc]
  refine ⟨h8 false, slot_any i false false 7 (by omega) 1 (-1) 0 rfl,
    slot_any i false false 9 (by omega) 0 (-1) 1 rfl,
    h8 true, slot_any i false true 7 (by omega) 1 (-1) 0 rfl,
    slot_any i false true 9 (by omega) 0 (-1) 1 rfl, ?_,
    slot_any i true false 5 (by omega) 2 2 0 rfl, slot_any i true true 5 (by omega) 2 2 0 rfl⟩
  intro bb _
  cases hb : bb.1
  · exact slot_any i false bb.2 4 (by omega) 2 1 0 rfl
  · exact slot_any i true bb.2 4 (by omega) 2 1 0 rfl

end Tile.Construction.Select.ShapeFacts



end

-- source: Tile.Construction.Select.ShapeIdx
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

open Tile.Construction.Select.ShapeFacts (shapes boundary after cls recvOK recvAll launchAll commitAll)

/-- The commit layout of the read-zero shapes, the fork and the read-one choice. -/
theorem commit_pos (i : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).map Prod.fst =
        some (pos 0 (-1) 0) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).map (fun z => z.2.1) =
      some (Tile.Construction.Native.SelectClassifier.commitKind i false bp) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[7]?).map Prod.fst =
        some (pos 1 (-1) 0) ∧
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[9]?).map Prod.fst =
        some (pos 0 (-1) 1) := by
  have h := Tile.Construction.Select.ShapeFacts.commitAll_eq i
  unfold commitAll at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1 bp (by cases bp <;> simp)
  obtain ⟨⟨a, b⟩, c⟩ := h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · cases hz8 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[8]? <;>
    cases hz7 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[7]? <;>
    cases hz9 : ((Tile.Construction.Family.Select.evenData i).slots false bp)[9]? <;>
    simp_all

end Tile.Construction.Select.ShapeIdx



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.PrefixEffect

/-- A true edge annotation exposes the actual two entries of the shared
source-name array together with both bit fields. -/
theorem namedTake_names (s t : Nat) (b bp : Bool) (h : namedTakeB s b bp t = true) :
    ∃ a z : StateName, Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a ∧
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z ∧
      b = false ∧ bp = true ∧ Tile.Construction.Take.Prime.SemTake a z := by
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? with
  | none => simp [namedTakeB,hs] at h
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | none => simp [namedTakeB,hs,ht] at h
    | some z => exact ⟨a,z,rfl,rfl,(namedTakeB_spec s t b bp a z hs ht).mp h⟩

/-- The existing String ABI is the pointwise text image of the semantic map. -/
theorem stationNames_of_semantic {n : Nat} {s : StateName}
    (h : Tile.Construction.Family.SelectSpelling.stationStateNames[n]? = some s) :
    Tile.Construction.Family.SelectSpelling.stationNames[n]? = some s.text := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames,Array.getElem?_map,h,
      Option.map_some]

/-- The exact named annotation gives a prime TAKE on the actual installed
upward even store face, with the same two names and cbpFrameIndex. -/
theorem takePrime_of_named_row (i : Fin 4) (k : Nat) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.evenData i).rows)
    (hn : namedTakeB r.s r.b r.bp r.t = true) :
    renderedCommit i false true r ∈ (Tile.Construction.Family.Select.physicalFamily i).stock ∧
      Tile.Construction.Take.Prime.TakePrime i k (renderedCommit i false true r) := by
  obtain ⟨a,z,hs,ht,hb,hbp,hsem⟩ := namedTake_names r.s r.t r.b r.bp hn
  refine ⟨renderedCommit_mem_physical i false true r hr hb hbp,a,z,hsem,?_⟩
  rw [renderedCommit_up,
    Tile.Construction.Select.SkipRows.renderedCommit_store_spelling_of_rowNames i false true r
      (stationNames_of_semantic hs) (stationNames_of_semantic ht)]
  simp only [Bool.false_eq_true,if_false]

end Tile.Construction.Take.PrimeRecognition



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- Every choice slot of an even read-zero CBP row is the cell `(0, -1, 0)`. -/
theorem choice_slot_pos (side : Fin 4) (odd b bp : Bool) (hodd : odd = false) (hb : b = false)
    (x : Tile.Construction.Select.Select.Slot) (hx : x ∈
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)
    (hc : x.2.2 = Tile.Construction.Select.Select.Mode.choice) : x.1 =
        Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  subst hodd hb
  have hall : ∀ (side : Fin 4) (bp : Bool),
      ((Tile.Construction.Family.Select.evenData side).slots false bp).all (fun x =>
        !(decide (x.2.2 = Tile.Construction.Select.Select.Mode.choice)) ||
          decide (x.1 = Tile.Construction.Select.Select.pos 0 (-1) 0)) = true := by
    intro side bp
    rw [Tile.Construction.Family.Select.evenData_slots side]
    cases bp <;> decide +kernel
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false =
      Tile.Construction.Family.Select.evenData side := rfl
  rw [hD] at hx
  have := List.all_eq_true.mp (hall side bp) x hx
  simpa [hc] using this

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Take.Decode
section

set_option autoImplicit false

namespace Tile.Construction.Take.Decode

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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

/-- The only choice slot of an even read-zero row is slot 8. -/
theorem choice_index_eight (side : Fin 4) (bp : Bool) (i : Nat)
    (hi : i < ((Tile.Construction.Family.Select.evenData side).slots false bp).length)
    (hc : (((Tile.Construction.Family.Select.evenData side).slots false bp)[i]'hi).2.2 =
        Tile.Construction.Select.Select.Mode.choice) :
    i = 8 := by
  -- A choice slot sits on the commit cell `(0,-1,0)` (`choice_slot_pos`), slot `8` sits there
  -- (`commit_pos`), and the cells of a shape are distinct (`BF.data_nodup`).
  have hx := Tile.Construction.Take.Address.choice_slot_pos side false false bp rfl rfl _
    (List.getElem_mem hi) hc
  have h8 := (Tile.Construction.Select.ShapeIdx.commit_pos side bp).1
  have hnd : (((Tile.Construction.Family.Select.evenData side).slots false bp).map
      Prod.fst).Nodup := by
    rw [Tile.Construction.Family.Select.evenData_slots side]
    exact (List.nodup_append.mp (Tile.Construction.Select.Select.BF.data_nodup false bp false)).1
  have hi' : i < (((Tile.Construction.Family.Select.evenData side).slots false bp).map
      Prod.fst).length := by
    rw [List.length_map]
    exact hi
  apply (List.getElem?_inj hi' hnd).mp
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, h8]
  exact congrArg some hx

/-- A semantic TAKE station sits at slot 8. -/
theorem take_slot (role : SelectStationRole) (hodd : role.odd = false) (htake : role.IsTake) :
    role.slot.val = 8 := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  have key : ∀ (o b : Bool) (i : Nat)
      (hi : i < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).slots b
          role.trace.row.bp).length),
      o = false → b = false →
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).slots b
          role.trace.row.bp)[i]'hi).2.2 =
        Tile.Construction.Select.Select.Mode.choice → i = 8 := by
    intro o b i hi ho hb' hc
    subst ho; subst hb'
    exact choice_index_eight role.side role.trace.row.bp i hi hc
  exact key role.odd role.trace.row.b role.slot.val role.slot.isLt hodd hb htake.1

/-- The slot-8 tile of an even read-zero SELECT station is its row's rendered
commit tile. -/
theorem choice_tile (role : SelectStationRole) (hodd : role.odd = false)
    (hb : role.trace.row.b = false) (hslot : role.slot.val = 8) :
    role.tile = Tile.Construction.Native.SelectClassifier.renderedCommit role.side false
        role.trace.row.bp
      role.trace.row := by
  have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem role.side
      role.trace.row.bp
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd =
      Tile.Construction.Family.Select.evenData role.side := by
    rw [hodd]; rfl
  have h8 : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b
      role.trace.row.bp)[role.slot.val]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind role.side false role.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    rw [hslot, hD, hb]; exact hget
  have hsrc : role.station.sourceSlot =
      ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind role.side false role.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
    simp only [SelectStationRole.station]
    exact (List.getElem_eq_iff role.slot.isLt).mpr h8
  unfold SelectStationRole.tile Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile
    Tile.Construction.Native.SelectClassifier.renderedCommit
        Tile.Construction.Native.SelectClassifier.renderSelect
    Tile.Construction.Native.SelectClassifier.commitTile
  rw [hsrc]
  simp only [SelectStationRole.station]
  have key : ∀ o : Bool, o = false →
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          role.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell role.side
              (o, l))
            ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).tile
              (Tile.Construction.Native.SelectClassifier.commitKind role.side false
                  role.trace.row.bp)
              role.trace.row)) =
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            role.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell role.side
              (false, l))
            ((Tile.Construction.Native.SelectClassifier.selectData role.side false).tile
              (Tile.Construction.Native.SelectClassifier.commitKind role.side false
                  role.trace.row.bp)
              role.trace.row)) := by
    intro o ho
    subst ho
    rfl
  exact key role.odd hodd

theorem row_mem_select (role : SelectStationRole) (hodd : role.odd = false) :
    role.trace.row ∈ (Tile.Construction.Native.SelectClassifier.selectData role.side
        false).rows := by
  have key : ∀ o : Bool, o = false →
      role.trace.row ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side o).rows →
      role.trace.row ∈ (Tile.Construction.Native.SelectClassifier.selectData role.side
          false).rows := by
    intro o ho h
    subst ho
    exact h
  exact key role.odd hodd role.trace.row_mem

/-- A semantic TAKE station carries a prime TAKE of its side, at every index. -/
theorem take_tile_prime_proof (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (k : Nat) :
    Tile.Construction.Take.Prime.TakePrime role.side k role.tile := by
  obtain ⟨-, -, -, -, hb, hbp, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  rw [choice_tile role hodd hb (take_slot role hodd htake), hbp]
  exact (Tile.Construction.Take.PrimeRecognition.takePrime_of_named_row role.side k role.trace.row
    (row_mem_select role hodd) htake.2).2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Take.Decode



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Take in
open Tile.Construction.Take.Decode in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
theorem solution :
    ∀ (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (k : Nat),
    Tile.Construction.Take.Prime.TakePrime role.side k role.tile :=
  @Tile.Construction.Take.Decode.take_tile_prime_proof
end
