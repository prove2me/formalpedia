-- Prove2me | solution 1 for Tile.Construction.Intake.PreEntryScript.ret_moves_stock
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:24:54.889417+00:00
-- url     : https://prove2.me/submissions/e0055fc2-439d-4abf-99fb-8859b033eefe

import Definitions.hex_80.hex_a8.Def_Tile_Construction_Return_RetRows
import Theorems.hex_ad.hex_20.Thm_Tile_Construction_Intake_PreEntryScript_ret_reference_mem
import Theorems.hex_5c.hex_43.Thm_Tile_Construction_Intake_PreEntryScript_ret_reference_chain
import Theorems.hex_0a.hex_73.Thm_Tile_Construction_Passes_Delay_DepositProbeTailBoundary_oldFork_faces
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Construction.Return.SourceLabel
section

set_option autoImplicit false

namespace Tile.Construction.Return.Source

namespace SourceLabel

end SourceLabel

namespace NonCentreLabel

theorem toSource_ne_centre (a : NonCentreLabel) :
    toSource a ≠ SourceLabel.centre := by
  cases a <;> intro h <;> cases h

end NonCentreLabel

theorem decodeWith_eq_centre_iff {n : Nat} (ci : Fin n)
    (other : Fin n → NonCentreLabel) (i : Fin n) :
    decodeWith ci other i = SourceLabel.centre ↔ i = ci := by
  by_cases h : i = ci
  · simp [decodeWith, h]
  · simp only [decodeWith, if_neg h]
    constructor
    · intro he
      exact False.elim ((NonCentreLabel.toSource_ne_centre (other i)) he)
    · intro he
      exact False.elim (h he)

end Tile.Construction.Return.Source



end

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

theorem side_unframed (a : String) (s : Fin 4) : Unframed (side a s) := by
  apply unframed_of_penult
  change penult (a ++ ("#side" ++ toString s.val)) ≠ some 'F'
  rw [penult_append a (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)]
  ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide

/-- The terminal-specific F suffix argument, valid although terminal queries are non-Closed. -/
theorem framed_mode_ne_side (a b : String) (travel : Bool) (j k s : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame (side b s) k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed (mode_nonclosed_unframed a travel).2
    (side_unframed b s) h
  change a ++ (if travel then "~T" else "~D") =
    b ++ ("#side" ++ toString s.val) at hab
  have hd := congrArg lastChar hab
  rw [lastChar_append a (by cases travel <;> decide),
    lastChar_append b (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)] at hd
  cases travel <;> ((rcases fin_four_cases s with h | h | h | h <;> subst s))
  all_goals exact absurd hd (by decide)

end Tile.Construction.Labels.SourceLabelGrammar



end

-- source: Tile.Construction.Return.RoleData
section

set_option autoImplicit false

namespace Tile.Construction.Return.RoleData

open Tile.Construction.Return.Source

theorem decode_eq_centre_iff (i : Fin 290) :
    decode i = SourceLabel.centre ↔ i = centreIndex := by
  exact Tile.Construction.Return.Source.decodeWith_eq_centre_iff centreIndex decodeNonCentre i

end Tile.Construction.Return.RoleData



end

-- source: Tile.ATAM.GlueLift
section

set_option autoImplicit false

namespace Tile

namespace ATAM

namespace GlueLift

open Tile.Geometry

variable {d : ℕ} {SourceLabel TargetLabel : Type*}

theorem liftTile_injective (iota : SourceLabel → TargetLabel)
    (hiota : Function.Injective iota) :
    Function.Injective (liftTile (d := d) iota) := by
  intro a b h
  funext e
  exact Option.map_injective hiota (congrFun h e)

variable [DecidableEq SourceLabel] [DecidableEq TargetLabel]

end GlueLift

end ATAM

end Tile



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem tileSet_inventory_iff (tile : PhysicalTile) :
    tile ∈ tileSet ↔ ∃ i, i < stockCount ∧ inventoryTileAt i = tile := by
  constructor
  · intro h
    have h' : tile ∈ (tileRows.map TileRow.toPhysical).toFinset := h
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hrow
    refine ⟨i, by rwa [tileRows_length] at hi, ?_⟩
    rw [inventoryTileAt_eq_get i hi, hieq]
  · rintro ⟨i, hi, rfl⟩
    exact inventoryTileAt_mem i hi

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem startT_cons : startT = startHead :: startT.tail := (rfl)

theorem walk_cons' (n m : ℕ) :
    walk n m = atE (aAnchor m n) startHead :: (atL (aAnchor m n) (startT.tail ++ ainFork) ++
      aTail m n ++ atL (bAnchor m) (astopT ++ binFork) ++ bTail m ++ bstopT) := by
  conv_lhs => rw [walk, startT_cons]
  rfl

open Tile.Geometry.Segments (polyline)

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- The stock rows of the installed RET_START are `startRows`. -/
theorem startT_rows : startT.map Entry.row = startRows := templates_rule.2.1

/-- The RET_START rows are distinct. -/
theorem startRows_nodup : startRows.Nodup := by
  decide +kernel

/-- RET_START has 92 cells. -/
theorem length_startT : startT.length = 92 := by
  have h : startRows.length = 92 := by decide +kernel
  rw [← h, ← startT_rows, List.length_map]

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Return.SourceDecomposition
section

set_option autoImplicit false

namespace Tile.Construction.Return.SourceDecomposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem walk_no_ain_mem_iff (t : PhysicalTile 3 String) :
    t ∈ walk11ContinuationNoAin0.stock ↔
      t ∈ walk11Continuation.stock ∧ some t ≠ retAin0? := by
  rw [walk11ContinuationNoAin0, Tile.Construction.Family.Family.mem_stock_restrict]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock _ i, hi⟩
  · rintro ⟨ht, hne⟩
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact ⟨i, hne, rfl⟩

theorem repair_stock :
    repair194.stock =
      (walk11ContinuationNoAin0.stock ∪ realC.stock) ∪ realD.stock := by
  simp only [repair194, Tile.Construction.Family.Family.stock_union]

theorem base_stock : base.stock = native255.stock ∪ repair194.stock := by
  exact Tile.Construction.Family.Family.stock_union native255 repair194

theorem repair_mem_iff (t : PhysicalTile 3 String) :
    t ∈ repair194.stock ↔
      (t ∈ walk11Continuation.stock ∧ some t ≠ retAin0?) ∨
      t ∈ realC.stock ∨ t ∈ realD.stock := by
  rw [repair_stock, Finset.mem_union, Finset.mem_union,
    walk_no_ain_mem_iff]
  simp only [or_assoc]

end Tile.Construction.Return.SourceDecomposition



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_stock_image {j : Fin 4} {F : Tile.Construction.Family.Family String}
    {s : PhysicalTile 3 String} (hs : s ∈ F.stock) :
    tile j s ∈ (family j F).stock := by
  rw [stock_family]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Race.Race55SourcePorts
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem a_distinct (k : Fin 55) : aIn k ≠ aOut k := by
  unfold aIn aOut
  split <;> split <;> simp_all [xm, xp, ym, yp]
  all_goals split <;> simp_all [xm, xp, ym, yp]

theorem s_distinct (k : Fin 92) : sIn k ≠ sOut k := by
  unfold sIn sOut
  split <;> split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]
  all_goals split <;> simp_all [xm, xp, ym, yp, zm, zp]

theorem a_distinct_rev (k : Fin 55) : aOut k ≠ aIn k := Ne.symm (a_distinct k)

theorem s_distinct_rev (k : Fin 92) : sOut k ≠ sIn k := Ne.symm (s_distinct k)

theorem serial_some (di do_ : Direction 3) (li lo g : BaseLabel)
    (d : Direction 3) (h : di ≠ do_) :
    serial di do_ li lo d = some g ↔ (d = di ∧ g = li) ∨ (d = do_ ∧ g = lo) := by
  by_cases hi : d = di
  · subst d; simp [serial, h, eq_comm]
  · simp [serial, hi, eq_comm]

/-- Exact equivalence, including absence of invented exposed ports. The proof
splits geometric bends rather than enumerating route positions. -/
theorem nativeTile_some_iff (r : Role) (d : Direction 3) (g : BaseLabel) :
    nativeTile r d = some g ↔ Port r d g := by
  constructor
  · intro h
    cases r with
    | fork p =>
      simp only [nativeTile] at h
      split at h
      · obtain rfl := Option.some.inj h; subst d; exact .forkGuide p
      · split at h
        · obtain rfl := Option.some.inj h; subst d; exact .forkReset p
        · split at h
          · obtain rfl := Option.some.inj h; subst d; exact .forkLaunch p
          · contradiction
    | apex p k =>
      rcases (serial_some _ _ _ _ _ _ (a_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .apexIn p k
      · exact .apexOut p k
    | start k =>
      rcases (serial_some _ _ _ _ _ _ (s_distinct k)).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .startIn k
      · exact .startOut k
    | claim =>
      rcases (serial_some _ _ _ _ _ _ (by simp [ym,zp])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .claimIn
      · exact .claimOut
    | ain0 =>
      rcases (serial_some _ _ _ _ _ _ (by simp [xp,xm])).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .ainIn
      · exact .ainOut
  · intro h
    cases h <;> simp [nativeTile, serial, a_distinct_rev, s_distinct_rev, xm, xp, ym, yp, zp]

end Tile.Construction.Race.Race55Source



end

-- source: Tile.Construction.Return.Side
section

set_option autoImplicit false

namespace Tile.Construction.Return.Side

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem sideBase_stock (s : Fin 4) :
    (sideBase s).stock = Tile.Construction.Return.SourceDecomposition.repair194.stock.image
        (sideTile s) := by
  exact Tile.Construction.Family.Family.stock_map _ _

theorem retFamily_stock (j : Fin 4) :
    (retFamily j).stock = Tile.Construction.Return.SourceDecomposition.base.stock.image
        (Tile.Construction.Frames.Frozen.tile j) := by
  exact Tile.Construction.Frames.Frozen.stock_family j
      Tile.Construction.Return.SourceDecomposition.base

theorem sideFamily_stock (s j : Fin 4) :
    (sideFamily s j).stock =
      (Tile.Construction.Return.SourceDecomposition.repair194.stock.image (sideTile s)).image
        (Tile.Construction.Frames.Frozen.tile j) := by
  rw [sideFamily, Tile.Construction.Frames.Frozen.stock_family, sideBase_stock]

theorem sideFamily_mem_iff (s j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (sideFamily s j).stock ↔
      ∃ u ∈ Tile.Construction.Return.SourceDecomposition.repair194.stock,
        Tile.Construction.Frames.Frozen.tile j (sideTile s u) = t := by
  rw [sideFamily_stock]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨sideTile s u, ⟨u, hu, rfl⟩, rfl⟩

theorem frameStockCert : FrameStockCert :=
  ⟨sideBase_stock, retFamily_stock, sideFamily_stock⟩

end Tile.Construction.Return.Side



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Labels.ReplaceChunks
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ReplaceChunks

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Select.StoreSpelling (NoStartIn)

theorem concat_cons (c : String) (cs : List String) : concat (c :: cs) = c ++ concat cs := rfl

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- The bytes between two adjacent split points are the middle chunk. -/
theorem middle_copy (s : Slice) {A c T : String} (h : s.copy = A ++ (c ++ T))
    (h' : s.copy = (A ++ c) ++ T) (hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h') :
    (s.slice (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') hle).copy = c := by
  have hh := slice_concat s s.startPos (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')
    (Slice.Pos.startPos_le _) hle
  rw [Slice.slice_startPos, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend h').copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend h).copy_sliceTo_eq] at hh
  exact (String.append_right_inj A).mp hh

/-- The search certificate from the split point after `A`. -/
theorem steps_exist (pat r : String) (hpat : pat ≠ "") (s : Slice) :
    ∀ (cs : List String) (A : String) (h : s.copy = A ++ concat cs), (∀ c ∈ cs, Chunk pat c) →
      ∃ steps, IsValidSearchFrom pat (Slice.Pos.ofEqAppend h) steps ∧
        output r steps = render pat r cs
  | [], A, h, _ => by
      have he : Slice.Pos.ofEqAppend h = s.endPos :=
        (Slice.Pos.splits_ofEqAppend h).eq_endPos_iff.mpr rfl
      refine ⟨[], ?_, rfl⟩
      rw [he]
      exact .endPos
  | c :: cs, A, h, hc => by
      have h' : s.copy = (A ++ c) ++ concat cs := by
        rw [h, concat_cons, String.append_assoc]
      obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs (A ++ c) h'
        (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      have hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h' := by
        change A.utf8ByteSize ≤ (A ++ c).utf8ByteSize
        simp
      have hmid := middle_copy s h h' hle
      by_cases hcp : c = pat
      · refine ⟨.matched (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .matched ?_ hv, ?_⟩
        · apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
          refine ⟨A, concat cs, ?_, ?_⟩
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h'
        · simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho]
          simp only [render, List.map_cons, concat_cons, if_pos hcp]
      · have hc' : 0 < c.utf8ByteSize ∧ NoStartIn c pat :=
          (hc c (List.mem_cons_self ..)).resolve_left hcp
        have hlt : Slice.Pos.ofEqAppend h < Slice.Pos.ofEqAppend h' := by
          change A.utf8ByteSize < (A ++ c).utf8ByteSize
          simp only [String.utf8ByteSize_append]
          omega
        have key : s.copy.toByteArray = A.toByteArray ++ (c.toByteArray ++
            (concat cs).toByteArray) := by
          rw [h, concat_cons, String.toByteArray_append, String.toByteArray_append]
        refine ⟨.rejected (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .mismatched hlt ?_ hv, ?_⟩
        · intro q hq hq'
          have hq1 : A.toByteArray.size ≤ q.offset.byteIdx := hq
          have hq2 : q.offset.byteIdx < A.toByteArray.size + c.toByteArray.size := by
            have : q.offset.byteIdx < (A ++ c).utf8ByteSize := hq'
            simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
            omega
          apply noMatch_of_noStartIn pat hpat s c _ hc'.2 _ q hq1 hq2
          intro i hi
          rw [key, getElem?_pos (A.toByteArray ++ (c.toByteArray ++ (concat cs).toByteArray)) _
              (by simp only [ByteArray.size_append]; omega),
            getElem?_pos c.toByteArray i hi,
            ByteArray.getElem_append_right (by omega),
            ByteArray.getElem_append_left (by omega)]
          congr 2
          omega
        · have hs : (s.slice! (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')).copy = c := by
            rw [← Slice.slice_eq_slice! (h := hle)]
            exact hmid
          simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho, hs]
          simp only [render, List.map_cons, concat_cons, if_neg hcp]

/-- **Chunkwise replacement.** -/
theorem replace_chunks (pat r : String) (hpat : pat ≠ "") (cs : List String)
    (hcs : ∀ c ∈ cs, Chunk pat c) :
    (concat cs).replace pat r = render pat r cs := by
  let s := (concat cs).toSlice
  have h0 : s.copy = "" ++ concat cs := by
    rw [String.empty_append]
    exact String.copy_toSlice
  obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs "" h0 hcs
  have hst : Slice.Pos.ofEqAppend h0 = s.startPos :=
    (Slice.Pos.splits_ofEqAppend h0).eq_startPos_iff.mpr rfl
  rw [hst] at hv
  rw [replace_of_certificate (concat cs) pat r hpat steps hv, ho]

/-- A pattern chunk. -/
theorem chunk_pat (pat : String) : Chunk pat pat := Or.inl rfl

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Return.LabelShape
section

set_option autoImplicit false

namespace Tile.Construction.Return.LabelShape

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

/-- `NoStartIn` is closed under concatenation: each mismatch witness stays inside its part. -/
theorem noStart_append {p q pat : String} (hp : NoStartIn p pat)
    (hq : NoStartIn q pat) : NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simpa only [he] using hne

theorem RetPiece.append {p q : String} (hp : RetPiece p) (hq : RetPiece q) :
    RetPiece (p ++ q) := by
  refine ⟨noStart_append hp.1 hq.1, NoByte.append hp.2.1 hq.2.1, ?_⟩
  rw [String.toList_append, List.mem_append, not_or]
  exact ⟨hp.2.2, hq.2.2⟩

theorem retPiece_empty : RetPiece "" := by
  refine ⟨fun q hq => ?_, fun i hi => ?_, by simp⟩
  · simp at hq
  · simp at hi

theorem retPiece_digits : ∀ ds : List Digit, RetPiece (digitsText ds)
  | [] => retPiece_empty
  | d :: ds => by
    refine RetPiece.append ?_ (retPiece_digits ds)
    unfold RetPiece
    cases d <;> decide +kernel

theorem retPiece_body (b : Body) : RetPiece b.spell := by
  cases b with
  | chain family digits =>
    refine RetPiece.append ?_ (RetPiece.append ?_ (retPiece_digits digits))
    · unfold RetPiece
      cases family <;> decide +kernel
    · unfold RetPiece; decide +kernel
  | port name =>
    unfold RetPiece
    cases name <;> decide +kernel

theorem retStem_size {p : String} (hp : RetStem p) : 0 < p.utf8ByteSize := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem retStem_piece {p : String} (hp : RetStem p) : RetPiece p := by
  unfold RetPiece
  rcases hp with rfl | rfl | rfl <;> decide +kernel

/-- **The shape of every return label**, from `Tile.Construction.Return.RoleData.decode`'s
grammar. -/
theorem labelName_shape (k : Fin 290) :
    (k.val = 0 ∧ Tile.Construction.Return.RoleData.labelName k = "c43-r1-PRB:win-climb[in]") ∨
      (k.val ≠ 0 ∧ ∃ p rest, Tile.Construction.Return.RoleData.labelName k = "c43-r1-RET:" ++
          (p ++ rest) ∧
        RetStem p ∧ RetPiece rest) := by
  have hclose : RetPiece "]" := by unfold RetPiece; decide +kernel
  unfold Tile.Construction.Return.RoleData.labelName Tile.Construction.Return.RoleData.decode
      Tile.Construction.Return.Source.decodeWith
  by_cases hc : k = Tile.Construction.Return.RoleData.centreIndex
  · rw [if_pos hc]
    have hk1 : k.val = 1 := by rw [hc]; rfl
    exact Or.inr ⟨by omega, "R5-centre-port[", "]", by decide +kernel,
      Or.inr (Or.inr rfl), hclose⟩
  · rw [if_neg hc]
    have hk1 : k.val ≠ 1 := fun h => hc (Fin.ext (by rw [h]; rfl))
    unfold Tile.Construction.Return.RoleData.decodeNonCentre
    by_cases h2 : k.val < 2
    · rw [if_pos h2]
      exact Or.inl ⟨by omega, rfl⟩
    · rw [if_neg h2]
      by_cases h289 : k.val < 289
      · rw [if_pos h289]
        exact Or.inr ⟨by omega, "ret[", (Tile.Construction.Return.BodyGrammar.bodyAt k.val).spell ++
            "]", rfl,
          Or.inl rfl, RetPiece.append (retPiece_body _) hclose⟩
      · rw [if_neg h289]
        exact Or.inr ⟨by omega, "seed-link", "", by decide +kernel, Or.inr (Or.inl rfl),
          retPiece_empty⟩

theorem ret_take8 (tail : String) :
    ("c43-r1-RET:" ++ tail).toList.take 8 = ("c43-r1-RET:" : String).toList.take 8 := by
  rw [String.toList_append, List.take_append,
    show 8 - ("c43-r1-RET:" : String).toList.length = 0 by decide +kernel,
    List.take_zero, List.append_nil]

theorem ret_ne_prb (tail : String) : "c43-r1-RET:" ++ tail ≠ "c43-r1-PRB:win-climb[in]" := by
  intro he
  have hh := congrArg (fun s : String => s.toList.take 8) he
  simp only [ret_take8] at hh
  exact (by decide +kernel : ("c43-r1-RET:" : String).toList.take 8 ≠
    ("c43-r1-PRB:win-climb[in]" : String).toList.take 8) hh

/-- `stripDriver` on a tagged label: the one leading tag becomes `c43-r1-`, and the text after
it is kept, since no further tag can start in it
(`Tile.Construction.Labels.ReplaceChunks.replace_chunks`). -/
theorem stripDriver_ret (t : String) (ht : NoStartIn t "c43-r1-RET:") (ht0 : 0 < t.utf8ByteSize) :
    Tile.Construction.Return.SourceDecomposition.stripDriver ("c43-r1-RET:" ++ t) = "c43-r1-" ++
        t := by
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg (ret_ne_prb t)]
  have hpat : ("c43-r1-RET:" : String) ≠ "" := by decide +kernel
  have htne : t ≠ "c43-r1-RET:" := by
    rintro rfl
    obtain ⟨k, hk, -, hne⟩ := ht 0 (by decide +kernel)
    exact hne (by rw [Nat.zero_add])
  have hcat : "c43-r1-RET:" ++ t =
      Tile.Construction.Labels.ReplaceChunks.concat ["c43-r1-RET:", t] := by
    simp [Tile.Construction.Labels.ReplaceChunks.concat]
  rw [hcat, Tile.Construction.Labels.ReplaceChunks.replace_chunks _ _ hpat]
  · simp [Tile.Construction.Labels.ReplaceChunks.render,
      Tile.Construction.Labels.ReplaceChunks.concat, htne]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Tile.Construction.Labels.ReplaceChunks.chunk_pat _
    · exact Or.inr ⟨ht0, ht⟩

/-- The stripped spelling: the PRB substitute, or `c43-r1-`, a stem and a remainder. -/
theorem stripDriver_shape (k : Fin 290) :
    (k.val = 0 ∧ Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
        "c43-r1-win-climb[in]") ∨
      (k.val ≠ 0 ∧ ∃ p rest, Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) =
        ("c43-r1-" ++ p) ++ rest ∧ RetStem p ∧ RetPiece rest) := by
  rcases labelName_shape k with ⟨h0, hl⟩ | ⟨h0, p, rest, hl, hs, hr⟩
  · left
    refine ⟨h0, ?_⟩
    rw [hl]
    simp [Tile.Construction.Return.SourceDecomposition.stripDriver]
  · right
    refine ⟨h0, p, rest, ?_, hs, hr⟩
    rw [hl, stripDriver_ret _ (noStart_append (retStem_piece hs).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hs; omega),
      String.append_assoc]

/-- `stripDriver (labelName k)` in closed, `.replace`-free form: the PRB literal, or `"c43-r1-"`
followed by the text after the 11-character tag. -/
theorem stripDriver_eq (k : Fin 290) :
    Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
      if k.val = 0 then "c43-r1-win-climb[in]"
      else "c43-r1-" ++ String.ofList ((Tile.Construction.Return.RoleData.labelName k).toList.drop
              11) := by
  rcases labelName_shape k with ⟨h0, hl⟩ | ⟨h0, p, rest, hl, hs, hr⟩
  · rw [if_pos h0, hl]
    simp [Tile.Construction.Return.SourceDecomposition.stripDriver]
  · rw [if_neg h0, hl, stripDriver_ret _ (noStart_append (retStem_piece hs).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hs; omega),
      String.toList_append,
      List.drop_left' (by decide +kernel : ("c43-r1-RET:" : String).toList.length = 11),
      String.ofList_toList]

/-- No `'#'` character in a stripped label. -/
theorem stripDriver_noHashChar (k : Fin 290) :
    '#' ∉ (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toList := by
  rcases stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, hr⟩ <;> rw [he]
  · decide +kernel
  · rw [String.toList_append, List.mem_append, not_or]
    exact ⟨by rcases hs with rfl | rfl | rfl <;> decide +kernel, hr.2.2⟩

theorem stripDriver_prb :
    Tile.Construction.Return.SourceDecomposition.stripDriver "c43-r1-PRB:win-climb[in]" =
        "c43-r1-win-climb[in]" := by
  simp [Tile.Construction.Return.SourceDecomposition.stripDriver]

section Injective

open Tile.Construction.Return.BodyGrammar

open Tile.Construction.Labels.SourceSpell (ChainFamily)

/-- Two strings that begin with literals neither of which is a prefix of the other differ. -/
theorem append_ne_of_heads {p q x y : String}
    (h : ¬ p.toList <+: q.toList ∧ ¬ q.toList <+: p.toList) : p ++ x ≠ q ++ y := by
  intro he
  have hl := congrArg String.toList he
  rw [String.toList_append, String.toList_append] at hl
  have h2 : q.toList <+: p.toList ++ x.toList := by
    rw [hl]
    exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append p.toList x.toList) h2 with h1 | h1
  exacts [h.1 h1, h.2 h1]

theorem digit_text_length (d : Digit) : d.text.toList.length = 1 := by
  cases d <;> decide +kernel

theorem digit_text_inj (d e : Digit) (h : d.text.toList = e.text.toList) : d = e := by
  revert h
  cases d <;> cases e <;> decide +kernel

theorem digitsText_inj : ∀ {ds es : List Digit}, digitsText ds = digitsText es → ds = es
  | [], [], _ => rfl
  | [], e :: es, h => by
    have hl := congrArg (fun s : String => s.toList.length) h
    simp [digitsText, String.toList_append, digit_text_length] at hl
    omega
  | d :: ds, [], h => by
    have hl := congrArg (fun s : String => s.toList.length) h
    simp [digitsText, String.toList_append, digit_text_length] at hl
  | d :: ds, e :: es, h => by
    have hl := congrArg String.toList h
    simp only [digitsText, String.toList_append] at hl
    obtain ⟨h1, h2⟩ := List.append_inj hl (by rw [digit_text_length, digit_text_length])
    rw [digit_text_inj d e h1, digitsText_inj (String.toList_injective h2)]

theorem tupleText_heads (f g : ChainFamily) (hfg : f ≠ g) :
    ¬ f.tupleText.toList <+: g.tupleText.toList ∧
      ¬ g.tupleText.toList <+: f.tupleText.toList := by
  revert hfg
  cases f <;> cases g <;> decide +kernel

theorem port_text_inj (p q : Port) (h : p.text = q.text) : p = q := by
  revert h
  cases p <;> cases q <;> decide +kernel

theorem port_tuple_heads (p : Port) (f : ChainFamily) :
    ¬ p.text.toList <+: f.tupleText.toList ∧ ¬ f.tupleText.toList <+: p.text.toList := by
  cases p <;> cases f <;> decide +kernel

theorem port_ne_chain (p : Port) (f : ChainFamily) (ds : List Digit) :
    p.text ≠ f.tupleText ++ ("," ++ digitsText ds) := by
  intro he
  refine append_ne_of_heads (x := "") (y := "," ++ digitsText ds) (port_tuple_heads p f) ?_
  rw [String.append_empty]
  exact he

/-- A body is determined by its spelling. -/
theorem Body.spell_inj : ∀ {a b : Body}, a.spell = b.spell → a = b
  | .chain f ds, .chain g es, h => by
    simp only [Body.spell] at h
    by_cases hfg : f = g
    · subst hfg
      have hl := congrArg String.toList h
      simp only [String.toList_append] at hl
      have h2 := List.append_cancel_left (List.append_cancel_left hl)
      rw [digitsText_inj (String.toList_injective h2)]
    · exact absurd h (append_ne_of_heads (tupleText_heads f g hfg))
  | .port p, .port q, h => by
    simp only [Body.spell] at h
    rw [port_text_inj p q h]
  | .chain f ds, .port q, h => by
    simp only [Body.spell] at h
    exact absurd h.symm (port_ne_chain q f ds)
  | .port p, .chain g es, h => by
    simp only [Body.spell] at h
    exact absurd h (port_ne_chain p g es)

theorem wire_ne (x lit : String)
    (hh : ¬ ("c43-r1-RET:ret[" : String).toList <+: lit.toList ∧
      ¬ lit.toList <+: ("c43-r1-RET:ret[" : String).toList) :
    (Tile.Construction.Return.Source.SourceLabel.retWire x).spell ≠ lit := by
  intro he
  refine append_ne_of_heads (x := x ++ "]") (y := "") hh ?_
  rw [String.append_empty, ← he]
  show "c43-r1-RET:ret[" ++ (x ++ "]") = "c43-r1-RET:" ++ ("ret[" ++ (x ++ "]"))
  rw [show ("c43-r1-RET:ret[" : String) = "c43-r1-RET:" ++ "ret[" by decide +kernel,
    String.append_assoc]

/-- A source label is determined by its spelling. -/
theorem spell_injective : Function.Injective Tile.Construction.Return.Source.SourceLabel.spell := by
  intro a b h
  cases a <;> cases b
  all_goals first
    | rfl
    | exact absurd h (by decide +kernel)
    | exact absurd h (wire_ne _ _ (by decide +kernel))
    | exact absurd h.symm (wire_ne _ _ (by decide +kernel))
    | skip
  rename_i x y
  have hl := congrArg String.toList h
  simp only [Tile.Construction.Return.Source.SourceLabel.spell, String.toList_append] at hl
  rw [String.toList_injective
    (List.append_cancel_right (List.append_cancel_left (List.append_cancel_left hl)))]

theorem toSource_injective :
    Function.Injective Tile.Construction.Return.Source.NonCentreLabel.toSource := by
  intro a b h
  cases a <;> cases b <;> simp_all [Tile.Construction.Return.Source.NonCentreLabel.toSource]

theorem decodeNonCentre_cases (i : Fin 290) :
    (i.val < 2 ∧ Tile.Construction.Return.RoleData.decodeNonCentre i = .prbClimb) ∨
    (2 ≤ i.val ∧ i.val < 289 ∧
      Tile.Construction.Return.RoleData.decodeNonCentre i = .retWire (bodyAt i.val).spell) ∨
    (i.val = 289 ∧ Tile.Construction.Return.RoleData.decodeNonCentre i = .seedLink) := by
  have hi := i.isLt
  unfold Tile.Construction.Return.RoleData.decodeNonCentre
  by_cases h2 : i.val < 2
  · exact Or.inl ⟨h2, if_pos h2⟩
  · by_cases h289 : i.val < 289
    · exact Or.inr (Or.inl ⟨by omega, h289, by rw [if_neg h2, if_pos h289]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by rw [if_neg h2, if_neg h289]⟩)

/-- The nine numeral lists used by `bodyAt` have no repeat and the stated length
(lists of at most 91 digit lists; no strings). -/
theorem numerals_nodup : ∀ L ∈ [39, 8, 12, 32, 18, 28, 34, 91],
    (numeralsBelow L).Nodup ∧ (numeralsBelow L).length = L := by
  decide +kernel

theorem idx_numeralAt {L r : Nat}
    (hL : (numeralsBelow L).Nodup ∧ (numeralsBelow L).length = L) (hr : r < L) :
    List.idxOf (numeralAt L r) (numeralsBelow L) = r := by
  have h2 := hL.2
  unfold numeralAt
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact hL.1.idxOf_getElem r (by omega)

theorem port_index_at : ∀ r : Fin 13, portIndex (portAt r.val) = r.val := by
  decide +kernel

theorem bodyIndex_bodyAt {i : Nat} (h2 : 2 ≤ i) (h289 : i < 289) :
    bodyIndex (bodyAt i) = i := by
  have hN := numerals_nodup
  unfold bodyAt
  split_ifs
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 39 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 8 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 12 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 32 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 18 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 28 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 12 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 34 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 91 (by decide)) (by omega)]; omega
  · simp only [bodyIndex]
    have h := port_index_at ⟨i - 276, by omega⟩
    dsimp only at h
    omega

/-- **The 290 return labels are pairwise distinct**, by the grammar. -/
theorem labelName_injective : Function.Injective Tile.Construction.Return.RoleData.labelName := by
  intro a b h
  have hd : Tile.Construction.Return.RoleData.decode a =
      Tile.Construction.Return.RoleData.decode b := spell_injective h
  by_cases ha : a = Tile.Construction.Return.RoleData.centreIndex
  · have hb := (Tile.Construction.Return.RoleData.decode_eq_centre_iff b).mp
      (hd ▸ (Tile.Construction.Return.RoleData.decode_eq_centre_iff a).mpr ha)
    rw [ha, hb]
  have hb : b ≠ Tile.Construction.Return.RoleData.centreIndex := fun hb =>
    ha ((Tile.Construction.Return.RoleData.decode_eq_centre_iff a).mp
      (hd.trans ((Tile.Construction.Return.RoleData.decode_eq_centre_iff b).mpr hb)))
  have ha1 : a.val ≠ 1 := fun h1 => ha (Fin.ext (by rw [h1]; rfl))
  have hb1 : b.val ≠ 1 := fun h1 => hb (Fin.ext (by rw [h1]; rfl))
  have hdn : Tile.Construction.Return.RoleData.decodeNonCentre a =
      Tile.Construction.Return.RoleData.decodeNonCentre b := by
    have h' := hd
    unfold Tile.Construction.Return.RoleData.decode Tile.Construction.Return.Source.decodeWith at h'
    rw [if_neg ha, if_neg hb] at h'
    exact toSource_injective h'
  apply Fin.ext
  rcases decodeNonCentre_cases a with ⟨a2, ea⟩ | ⟨a2, a289, ea⟩ | ⟨a289, ea⟩ <;>
    rcases decodeNonCentre_cases b with ⟨b2, eb⟩ | ⟨b2, b289, eb⟩ | ⟨b289, eb⟩ <;>
    rw [ea, eb] at hdn
  · omega
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · have hbody := congrArg bodyIndex (Body.spell_inj
      (Tile.Construction.Return.Source.NonCentreLabel.retWire.inj hdn))
    rw [bodyIndex_bodyAt a2 a289, bodyIndex_bodyAt b2 b289] at hbody
    exact hbody
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · omega

end Injective

/-- **`stripDriver ∘ labelName` is injective**: stripping the tag loses no information. -/
theorem stripDriver_labelName_injective {a b : Fin 290}
    (h : Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName a) =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName b)) : a = b := by
  have key : ∀ {k : Fin 290} {p rest : String}, RetStem p → RetPiece rest →
      Tile.Construction.Return.RoleData.labelName k = "c43-r1-RET:" ++ (p ++ rest) →
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) = "c43-r1-" ++ (p ++ rest) := by
    intro k p rest hp hr hl
    rw [hl, stripDriver_ret _ (noStart_append (retStem_piece hp).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hp; omega)]
  have prb : ∀ {p rest : String}, RetStem p →
      ("c43-r1-win-climb[in]" : String) ≠ "c43-r1-" ++ (p ++ rest) := by
    intro p rest hp he
    rw [← String.append_assoc] at he
    have he' : ("c43-r1-win-climb[in]" : String) ++ "" = _ := String.append_empty.trans he
    rcases hp with rfl | rfl | rfl <;>
      exact append_ne_of_heads (by decide +kernel) he'
  rcases labelName_shape a with ⟨a0, ha⟩ | ⟨a0, p, r, ha, hp, hr⟩ <;>
    rcases labelName_shape b with ⟨b0, hb⟩ | ⟨b0, q, s, hb, hq, hs⟩
  · exact Fin.ext (by omega)
  · rw [key hq hs hb, ha, stripDriver_prb] at h
    exact absurd h (prb hq)
  · rw [key hp hr ha, hb, stripDriver_prb] at h
    exact absurd h.symm (prb hp)
  · rw [key hp hr ha, key hq hs hb] at h
    have h' := congrArg String.toList h
    simp only [String.toList_append] at h'
    have h'' : p ++ r = q ++ s := String.toList_injective (by
      simp only [String.toList_append]
      exact List.append_cancel_left h')
    exact labelName_injective (by rw [ha, hb, h''])

end Tile.Construction.Return.LabelShape



end

-- source: Tile.Construction.Probe.SeamRepairTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

end Tile.Construction.Probe.SeamRepairTransport



end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

theorem not_cover_of_three {α : Type} (t : PhysicalTile 3 α)
    (h3 : ThreePorts t) : ¬ PortCover t := by
  rintro ⟨u,v,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h3
  rcases h a ha with hau | hav <;>
    rcases h b hb with hbu | hbv <;>
    rcases h c hc with hcu | hcv <;> simp_all

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

theorem three_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : ThreePorts t) : ThreePorts (GlueLift.liftTile f t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,(map_ne_none f _).mpr ha,
    (map_ne_none f _).mpr hb,(map_ne_none f _).mpr hc⟩

theorem three_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : ThreePorts t) :
    ThreePorts (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  refine ⟨π a,π b,π c,fun h => hab (π.injective h),
    fun h => hac (π.injective h),fun h => hbc (π.injective h),?_,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using ha
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hb
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hc

/-- The three source fork ports are distinct for every symbolic parity. -/
theorem nativeFork_three (p : Bool) : ThreePorts (Tile.Construction.Race.Race55Source.nativeTile
    (.fork p)) := by
  refine ⟨Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Tile.Construction.Race.Race55Source.nativeTile,
      Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp]

theorem sideZeroFork_three (t : PhysicalTile 3 String) (h : ThreePorts t) :
    ThreePorts (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have hs (d : Direction 3) : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d ≠ none ↔
      t d ≠ none := by
    by_cases hd : d = yp <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,hd,
        map_ne_none]
  exact ⟨a,b,c,hab,hac,hbc,(hs a).mpr ha,(hs b).mpr hb,(hs c).mpr hc⟩

/-- All actual P5-deleted fork functions retain three ports after framing. -/
theorem oldFork_three (j : Fin 4) (p : Bool) :
    ThreePorts (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  apply three_image
  apply sideZeroFork_three
  apply three_lift
  exact nativeFork_three p

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem query_mode (q : Query) : ∃ stem μ,
    querySpell q = stem ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
  cases q with
  | reset μ p t =>
    refine ⟨"c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]",μ,?_⟩
    unfold querySpell Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [show "]~" = "]" ++ "~" from by decide]
    simp only [String.append_assoc]
  | tail μ p k => exact ⟨_,μ,rfl⟩
  | excursion μ p ph b f z n => exact ⟨_,μ,rfl⟩

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem mode_ne_side (stem : String) (μ : Mode) (s : String) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side s side)
          k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s false j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s true j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

theorem rlab_closed (name : String) (args : List String) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Labels.SourceSpell.rlab name args) := by
  unfold Tile.Construction.Labels.SourceSpell.rlab Tile.Construction.Labels.SourceSpell.lab
  exact append_closed _

theorem guide_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.guideFork p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem launch_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem query_ne_oldFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p e ≠
        some (framedQuery q j) := by
  intro h
  obtain ⟨stem,μ,hm⟩ := query_mode q
  rcases oldFork_faces k p e _ h with hg | hr | hn
  · exact mode_ne_closed stem μ _ (guide_closed p) j k
      (by simpa only [framedQuery,hm] using hg)
  · exact mode_ne_side stem μ _ j k 0 (by simpa only [framedQuery,hm] using hr)
  · exact mode_ne_closed stem μ _ (launch_closed p) j k
      (by simpa only [framedQuery,hm] using hn)

theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) s) 2 := rfl

theorem query_ne_seamFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork k p e ≠ some (framedQuery q j) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
  split_ifs with he
  · intro h
    obtain ⟨stem,μ,hm⟩ := query_mode q
    exact mode_ne_side stem μ _ j 2 (k+2)
      (by simpa only [framedQuery,hm,seamLabel_eq] using (Option.some.inj h).symm)
  · exact query_ne_oldFork q j k p e

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

/-- `stripDriver (labelName k)` in closed, `.replace`-free form: the one PRB literal, or
`"c43-r1-"` followed by the text after the 11-character tag. -/
theorem stripDriver_structural (k : Fin 290) :
    Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
      if k.val = 0 then "c43-r1-win-climb[in]"
      else "c43-r1-" ++ String.ofList ((Tile.Construction.Return.RoleData.labelName k).toList.drop
              11) :=
  Tile.Construction.Return.LabelShape.stripDriver_eq k

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Family.FamNativeCentre
section

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.CommonRaceSourceDecoder (framedClaim)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

noncomputable section

/-- Faces of a source-family generator (the general form of `Race55Source.claim_face`). -/
theorem stringFamily_face (i : Tile.Construction.Race.Race55Source.Index) (d : Direction 3) :
    Tile.Construction.Race.Race55Source.stringFamily.gen i d =
      (Tile.Construction.Race.Race55Source.nativeTile i.2
          ((Tile.Construction.Race.Race55Source.rot i.1).symm d)).map
        (fun g => Tile.Construction.Race.Race55Source.spell (i.1, g)) := by
  simp [Tile.Construction.Race.Race55Source.stringFamily, Tile.Construction.Family.Family.lift,
      Tile.Construction.Family.Family.map, GlueLift.liftTile_apply,
    Tile.Construction.Race.Race55Source.typedFamily, Tile.Construction.Race.Race55Source.typedTile,
        Option.map_map, Function.comp_def]

section Native

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

variable (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode) (frame : Fin 4)

end Native

end

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Return.RetNativeJ
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetNativeJ

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

section Source

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

theorem row_atL {v : Cell} {L : List Entry} {en : Entry} (h : en ∈ atL v L) :
    ∃ e0 ∈ L, en.row = e0.row := by
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp h
  exact ⟨e0, he0, rfl⟩

theorem row_aTail (m : ℕ) : ∀ k, ∀ en ∈ aTail m k, ∃ e0 ∈ aPeriod, en.row = e0.row
  | 0, en, h => by simp [aTail] at h
  | k + 1, en, h => by
      rw [aTail, List.mem_append] at h
      rcases h with h | h
      · exact row_atL h
      · exact row_aTail m k en h

theorem row_bTail : ∀ k, ∀ en ∈ bTail k, ∃ e0 ∈ bPeriod, en.row = e0.row
  | 0, en, h => by simp [bTail] at h
  | k + 1, en, h => by
      rw [bTail, List.mem_append] at h
      rcases h with h | h
      · exact row_atL h
      · exact row_bTail k en h

/-- **Every walk entry's stock row is a template row.** -/
theorem walk_row (n m : ℕ) (en : Entry) (h : en ∈ walk n m) : en.row ∈ retRows := by
  have key : ∃ e0, (e0 ∈ startT ∨ e0 ∈ ainFork ∨ e0 ∈ aPeriod ∨ e0 ∈ astopT ∨ e0 ∈ binFork ∨
      e0 ∈ bPeriod ∨ e0 ∈ bstopT) ∧ en.row = e0.row := by
    simp only [walk, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h
    · obtain ⟨e0, he0, hr⟩ := row_atL h
      rcases List.mem_append.mp he0 with h0 | h0
      · exact ⟨e0, Or.inl h0, hr⟩
      · exact ⟨e0, Or.inr (Or.inl h0), hr⟩
    · obtain ⟨e0, he0, hr⟩ := row_aTail m n en h
      exact ⟨e0, Or.inr (Or.inr (Or.inl he0)), hr⟩
    · obtain ⟨e0, he0, hr⟩ := row_atL h
      rcases List.mem_append.mp he0 with h0 | h0
      · exact ⟨e0, Or.inr (Or.inr (Or.inr (Or.inl h0))), hr⟩
      · exact ⟨e0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0)))), hr⟩
    · obtain ⟨e0, he0, hr⟩ := row_bTail m en h
      exact ⟨e0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he0))))), hr⟩
    · exact ⟨en, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))), rfl⟩
  obtain ⟨e0, h0, hr⟩ := key
  rw [hr, retRows, List.mem_map]
  refine ⟨e0, ?_, rfl⟩
  simp only [List.mem_append]
  tauto

end Source

section JForm

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L']

end JForm

section Frame

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Race (Race55Source.zp)

theorem rotateDirection_rhoPow_zero (e : Direction 3) : (rhoPow 0).rotateDirection e = e := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- **`rotD` is the direction map of the native spelling**: the face `rotD frame s e` of
`fN frame s t` is the face `e` of `t`, renamed. -/
theorem fN_face (frame s : Fin 4) (t : PhysicalTile) (e : Direction 3) :
    fN frame s t (rotD frame s e) =
      (t e).map (fun g => Tile.Construction.Frames.Frozen.label frame
        (sideName s (Tile.Construction.Return.SourceDecomposition.repairName g))) := by
  by_cases hs : s = 0
  · subst hs
    simp only [fN, sideImg, sideName, if_true, Tile.Construction.Frames.Frozen.tile,
      GlueLift.liftTile, rotD]
    change Option.map _ (Option.map _ (t ((rhoPow frame.val).inverse.rotateDirection
      ((rhoPow frame.val).rotateDirection ((rhoPow 0).rotateDirection e))))) = _
    rw [QuarterTurn.rotateDirection_inverse, rotateDirection_rhoPow_zero]
    cases t e <;> rfl
  · simp only [fN, sideImg, sideName, hs, if_false, Tile.Construction.Frames.Frozen.tile,
      Tile.Construction.Return.Side.sideTile, GlueLift.liftTile, rotD]
    change (((t ((rhoPow s.val).inverse.rotateDirection ((rhoPow frame.val).inverse.rotateDirection
        ((rhoPow frame.val).rotateDirection ((rhoPow s.val).rotateDirection e))))).map _).map _).map
            _ = _
    rw [QuarterTurn.rotateDirection_inverse, QuarterTurn.rotateDirection_inverse]
    cases t e <;> rfl

end Frame

end Tile.Construction.Return.RetNativeJ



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

open Classical in
theorem findIdx_startHead :
    startT.findIdx? (fun e => decide (inventoryTileAt e.row = inventoryTileAt startHead.row)) =
      some 0 := by
  rw [startT_cons, List.findIdx?_cons]
  simp

/-- **The start seam holds by construction.** -/
theorem startSeamS (frame s : Fin 4) :
    fS frame s (inventoryTileAt startHead.row) = Tile.Construction.Native.RetLaunch.startTile frame
        s := by
  unfold fS
  rw [findIdx_startHead]
  rfl

end Spelling

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Lane

section Readers

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Readers

end Tile.Construction.Return.RetResidue



end

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



end

-- source: Tile.Construction.Seed.Seed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Seed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] E N starInventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Whole physical deletion is impossible for any family whose actual
face classifier excludes every framed excursion signature. -/
theorem foreign_not_E (F : Tile.Construction.Family.Family String) (hF : Foreign F)
    (t : PhysicalTile 3 String) (ht : t ∈ F.stock) : t ∉ E := by
  intro hE
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      hE
  have hm : t ∈ F.fibre e (some (framedQuery (.excursion μ p ph b f z n) j)) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hF.1 (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

end Tile.Construction.Seed.Seed



end

-- source: Tile.Construction.Family.GateFibre2
section

set_option autoImplicit false

namespace Tile.Construction.Family.GateFibre2

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Family.GateFibre (G)

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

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

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end FLCZ10B

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced Pre)

end CBP

section Q6E

end Q6E

section Ret

open Tile.Construction.Return.SourceDecomposition

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Return.Generated (Label)

theorem perm_symm_rot (j : Fin 4) (x : Direction 3) :
    (Tile.Construction.Family.FrameAction.dirPerm (rhoPow j.val)).symm
      ((rhoPow j.val).rotateDirection x) = x := by
  change (rhoPow j.val).inverse.rotateDirection _ = _
  rw [QuarterTurn.rotateDirection_inverse]

end Ret

section Assembly

open Tile.Construction.Return.Generated (Label)

end Assembly

end Tile.Construction.Family.GateFibre2



end

-- source: Tile.Construction.Return.CdInstalledRepair
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdInstalledRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (Port Role sourceFaces xp xm yp ym zp zm)

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn startT)

open Tile.Construction.Return.RetNativeJ (fN sideImg sideName rotD fN_face)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.CdNativeJ (RT tileOf konnTile gateTile refSys refStock)

open Tile.Construction.Return.CdCoherence (portName spellCD)

open Tile.Construction.Family.AlphabetPresenter (ZStem)

noncomputable section

section StartSearch

attribute [local irreducible] Tile.Construction.Return.Generated.startT

end StartSearch

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end TextCertificates

theorem rotD_surjective (frame s : Fin 4) :
    Function.Surjective (rotD frame s) := by
  intro d
  refine ⟨(Tile.Construction.Native.QT.rhoPow s.val).inverse.rotateDirection
    ((Tile.Construction.Native.QT.rhoPow frame.val).inverse.rotateDirection d), ?_⟩
  simp only [rotD, QuarterTurn.rotateDirection_inverse_right]

theorem sourceTile?_some (i : Fin 305) :
    Tile.Construction.Return.SourceDecomposition.sourceTile? i = some (inventoryTileAt i.val) := by
  have hi : i.val < Tile.Construction.Return.Generated.tileRows.length := by
    rw [Tile.Construction.Return.Generated.tileRows_length]
    exact i.isLt
  unfold Tile.Construction.Return.SourceDecomposition.sourceTile?
  rw [List.getElem?_eq_getElem hi, Option.map_some,
    Tile.Construction.Return.Generated.inventoryTileAt_eq_get i.val hi]

theorem repairTile?_some (i : Fin 305) :
    Tile.Construction.Return.SourceDecomposition.repairTile? i =
      some (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
          (inventoryTileAt i.val)) := by
  rw [Tile.Construction.Return.SourceDecomposition.repairTile?, sourceTile?_some, Option.map_some]

end

end Tile.Construction.Return.CdInstalledRepair



end

-- source: Tile.Construction.Return.RetLabels
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetLabels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label)

open Tile.Construction.Return.RoleData (labelName)

open Tile.Construction.Return.SourceDecomposition (stripDriver sourceName repairName)

open Tile.Construction.Return.RetNativeJ (sideName)

/-- A map on `Fin n` whose image list has no repeat is injective. -/
theorem injective_of_nodup_map {n : ℕ} {α : Type} (f : Fin n → α)
    (h : ((List.finRange n).map f).Nodup) : Function.Injective f := by
  intro i j hij
  have hlen : ((List.finRange n).map f).length = n := by simp
  have hi : i.val < ((List.finRange n).map f).length := by rw [hlen]; exact i.isLt
  have hj : j.val < ((List.finRange n).map f).length := by rw [hlen]; exact j.isLt
  have hfi : ((List.finRange n).map f)[i.val]'hi = f i := by simp
  have hfj : ((List.finRange n).map f)[j.val]'hj = f j := by simp
  have key : ((List.finRange n).map f)[i.val]'hi = ((List.finRange n).map f)[j.val]'hj := by
    rw [hfi, hfj, hij]
  exact Fin.ext ((List.getElem_inj h).mp key)

theorem stripDriver_eq_stripped (k : Label) : stripDriver (sourceName k) = stripped k :=
  Tile.Construction.Seed.RootedNative.stripDriver_structural k

theorem stripped_injective : Function.Injective stripped := by
  intro a b hab
  rw [← stripDriver_eq_stripped, ← stripDriver_eq_stripped] at hab
  exact Tile.Construction.Return.LabelShape.stripDriver_labelName_injective hab

/-- No stripped label contains `'#'`. -/
theorem stripped_no_hash : ∀ k : Label, '#' ∉ (stripped k).toList := by
  intro k
  rw [← stripDriver_eq_stripped]
  exact Tile.Construction.Return.LabelShape.stripDriver_noHashChar k

theorem repairName_eq (k : Label) : repairName k = stripped k ++ "#side0" := by
  show stripDriver (sourceName k) ++ "#side0" = _
  rw [stripDriver_eq_stripped]

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem replace_exact (pat replacement : String) (hp : pat ≠ "") :
    pat.replace pat replacement = replacement := by
  have hv : IsValidSearchFrom pat pat.toSlice.startPos
      [.matched pat.toSlice.startPos pat.toSlice.endPos] := by
    apply IsValidSearchFrom.matched
    · apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨"", "",
        by simpa using pat.toSlice.splits_startPos,
        by simpa using pat.toSlice.splits_endPos⟩
    · exact .endPos
  rw [replace_of_certificate pat pat replacement hp _ hv]
  simp [output, chunk]

/-- The exact terminal replacement needed by zeroName.
No byte-side condition is used: hx is the small syntactic condition
that the prefix contains no '#'. -/
theorem replace_side0 (x replacement : String)
    (hx : '#' ∉ x.toList) :
    (x ++ "#side0").replace "#side0" replacement =
      x ++ replacement := by
  by_cases hx0 : x = ""
  · subst x
    simpa using replace_exact "#side0" replacement (by decide)
  · have heq : (x ++ "#side0").toSlice.copy =
        x ++ "#side0" := by
      simp
    let p : (x ++ "#side0").toSlice.Pos :=
      Slice.Pos.ofEqAppend heq
    have hpsplit : p.Splits x "#side0" := by
      dsimp [p]
      exact Slice.Pos.splits_ofEqAppend heq
    have hpre : (x ++ "#side0").toSlice.startPos < p := by
      have hstart := (x ++ "#side0").toSlice.splits_startPos
      apply (hstart.lt_iff_exists_eq_append hpsplit).2
      exact ⟨x, hx0, by simp, heq⟩
    have hmatch :
        IsLongestMatchAt "#side0" p
          (x ++ "#side0").toSlice.endPos := by
      apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨x, "",
        by simpa using hpsplit,
        by simpa [heq] using (x ++ "#side0").toSlice.splits_endPos⟩
    have hno :
        ∀ q : (x ++ "#side0").toSlice.Pos,
          (x ++ "#side0").toSlice.startPos ≤ q → q < p →
          ¬ MatchesAt "#side0" q := by
      intro q _ hqp hm
      obtain ⟨pre, post, hqsplit⟩ :=
        ForwardStringSearcher.matchesAt_iff_splits.mp hm
      obtain ⟨middle, hmiddle, hxpre, hsuf⟩ :=
        (hqsplit.lt_iff_exists_eq_append hpsplit).mp hqp
      have hmiddleList : middle.toList ≠ [] := by
        intro hnil
        apply hmiddle
        apply String.toList_injective
        simpa using hnil
      cases hml : middle.toList with
      | nil =>
          exact (hmiddleList hml).elim
      | cons d ds =>
          have hh :=
            congrArg List.head? (congrArg String.toList hsuf)
          have hhead : ('#' : Char) = d := by
            simpa [String.toList_append, hml] using hh
          apply hx
          rw [hxpre, String.toList_append, List.mem_append]
          right
          rw [hml, ← hhead]
          simp
    have hv : IsValidSearchFrom "#side0"
        (x ++ "#side0").toSlice.startPos
        [.rejected (x ++ "#side0").toSlice.startPos p,
          .matched p (x ++ "#side0").toSlice.endPos] := by
      apply IsValidSearchFrom.mismatched hpre
      · intro q hlo hhi
        exact hno q hlo hhi
      · apply IsValidSearchFrom.matched
        · exact hmatch
        · exact .endPos
    have hprefix :
        ((x ++ "#side0").toSlice.slice!
          (x ++ "#side0").toSlice.startPos p).copy = x := by
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
        String.Slice.slice_startPos]
      exact hpsplit.copy_sliceTo_eq
    rw [replace_of_certificate
      (x ++ "#side0") "#side0" replacement (by decide) _ hv]
    simp only [output, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, chunk,
      String.append_empty, hprefix]

end TextCertificates

/-- **The side rename rewrites exactly the trailing `#side0`.** -/
theorem sideName_repairName (s : Fin 4) (k : Label) :
    sideName s (repairName k) = stripped k ++ tag s := by
  by_cases hs : s = 0
  · subst hs
    have ht : tag 0 = "#side0" := by decide
    rw [ht]
    simp only [sideName, if_true, repairName_eq]
  · simp only [sideName, if_neg hs, Tile.Construction.Return.Side.sideLabel, repairName_eq]
    exact replace_side0 (stripped k) _ (stripped_no_hash k)

theorem suffix_two : Tile.Construction.Frames.Frozen.suffix 2 = "@F2" := by decide

theorem spellL_eq (s : Fin 4) (k : Label) :
    spellL s k = (stripped k ++ tag s) ++ "@F2" := by
  unfold spellL Tile.Construction.Frames.Frozen.label
  rw [sideName_repairName, suffix_two]

/-- `fN 2 s` renames faces by `spellL s` (restatement of
`Tile.Construction.Return.RetNativeJ.fN_face`). -/
theorem fN_face (s : Fin 4) (t : Tile.Construction.Return.Generated.PhysicalTile)
    (e : Direction 3) :
    Tile.Construction.Return.RetNativeJ.fN 2 s t (Tile.Construction.Return.RetNativeJ.rotD 2 s e) =
        (t e).map (spellL s) :=
  Tile.Construction.Return.RetNativeJ.fN_face 2 s t e

end Tile.Construction.Return.RetLabels



end

-- source: Tile.Construction.Return.RetRows
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label inventoryTileAt tileRows startT faceCode xm xp ym yp zm zp Entry)

open Tile.Construction.Return.WinnerReturnForced (startHead)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- **The 305 rows are pairwise distinct six-face keys** (one kernel evaluation). -/
theorem rowKeys_nodup :
    ((List.finRange 305).map (fun i : Fin 305 => rowKey (inventoryTileAt i.val))).Nodup := by
  decide +kernel

theorem inventoryTileAt_inj {i j : ℕ} (hi : i < 305) (hj : j < 305)
    (h : inventoryTileAt i = inventoryTileAt j) : i = j := by
  have key : (⟨i, hi⟩ : Fin 305) = ⟨j, hj⟩ :=
    injective_of_nodup_map (fun i : Fin 305 => rowKey (inventoryTileAt i.val)) rowKeys_nodup
      (show rowKey (inventoryTileAt i) = rowKey (inventoryTileAt j) by rw [h])
  exact congrArg Fin.val key

theorem repairName_injective :
    Function.Injective Tile.Construction.Return.SourceDecomposition.repairName := by
  intro a b h
  rw [repairName_eq, repairName_eq] at h
  exact stripped_injective ((String.append_left_inj _).mp h)

theorem startT_length : startT.length = 92 :=
    Tile.Construction.Return.WinnerReturnForced.length_startT

theorem startRow_eq (k : Fin 92) :
    startRow k = (startT[k.val]'(by rw [startT_length]; exact k.isLt)).row := by
  unfold startRow
  rw [List.getD_eq_getElem]

/-- **Every RET_START row is the coded typed RACE55 `start k` tile.** -/
theorem start_faces : ∀ (k : Fin 92) (e : Direction 3),
    inventoryTileAt (startRow k) e = (nativeTile (.start k) e).map code := by
  decide +kernel

/-- **The AIN row `199` is the coded typed RACE55 `ain0` tile.** -/
theorem ain0_faces : ∀ e : Direction 3,
    inventoryTileAt 199 e = (nativeTile .ain0 e).map code := by
  decide +kernel

/-- **The claim row `72` is the coded typed RACE55 `claim` tile.** -/
theorem claim_faces : ∀ e : Direction 3,
    inventoryTileAt 72 e = (nativeTile .claim e).map code := by
  decide +kernel

theorem stripped_code_startEdge : ∀ k : Fin 91,
    stripped (code (.startEdge k)) = Tile.Construction.Race.Race55Source.baseSpell
        (.startEdge k) := by
  decide +kernel

theorem stripped_code_climb : stripped (code .climb) =
    Tile.Construction.Race.Race55Source.baseSpell .climb := by
  decide +kernel

theorem stripped_code_aEntry : stripped (code .aEntry) =
    Tile.Construction.Race.Race55Source.baseSpell .aEntry := by
  decide +kernel

theorem stripped_code_ainEdge0 :
    stripped (code .ainEdge0) = Tile.Construction.Race.Race55Source.baseSpell .ainEdge0 := by
  decide +kernel

theorem stripped_code_centre : stripped (code .centre) =
    Tile.Construction.Race.Race55Source.baseSpell .centre := by
  decide +kernel

theorem stripped_code {b : BaseLabel} (hb : RetKind b) :
    stripped (code b) = Tile.Construction.Race.Race55Source.baseSpell b := by
  rcases hb with rfl | ⟨k, rfl⟩ | rfl | rfl | rfl
  · exact stripped_code_climb
  · exact stripped_code_startEdge k
  · exact stripped_code_aEntry
  · exact stripped_code_ainEdge0
  · exact stripped_code_centre

/-- **The native spelling of a coded RET-side label is the framed RACE55 spelling.** -/
theorem spellL_code (s : Fin 4) {b : BaseLabel} (hb : RetKind b) :
    spellL s (code b) = Tile.Construction.Frames.Frozen.label 2
        (Tile.Construction.Race.Race55Source.spell (s, b)) := by
  rw [spellL_eq, stripped_code hb]
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix tag
  rw [suffix_two]

theorem retKind_start (k : Fin 92) (e : Direction 3) (b : BaseLabel)
    (h : nativeTile (.start k) e = some b) : RetKind b := by
  have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | startIn k =>
    unfold Tile.Construction.Race.Race55Source.sInLabel
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  | startOut k =>
    unfold Tile.Construction.Race.Race55Source.sOutLabel
    split_ifs
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl ⟨_, rfl⟩)

theorem retKind_ain0 (e : Direction 3) (b : BaseLabel)
    (h : nativeTile .ain0 e = some b) : RetKind b := by
  have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | ainIn => exact Or.inr (Or.inr (Or.inl rfl))
  | ainOut => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem retKind_claim (e : Direction 3) (b : BaseLabel)
    (h : nativeTile .claim e = some b) : RetKind b := by
  have hp := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp h
  cases hp with
  | claimIn => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | claimOut => exact Or.inl rfl

/-- The face `rotD 2 s e` of the framed RACE55 tile of role `r` on side `s`. -/
theorem framed_face (s : Fin 4) (r : Role) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile 2 (stringFamily.gen (s, r)) (rotD 2 s e) =
      (nativeTile r e).map (fun b => Tile.Construction.Frames.Frozen.label 2
          (Tile.Construction.Race.Race55Source.spell (s, b))) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  unfold Tile.Construction.Return.RetNativeJ.rotD
  rw [Tile.Construction.Family.GateFibre2.perm_symm_rot,
      Tile.Construction.Family.FamNativeCentre.stringFamily_face]
  dsimp only
  rw [Tile.Construction.Family.GateFibre2.perm_symm_rot, Option.map_map]
  rfl

theorem findIdx_eq_of {α : Type} (l : List α) (p : α → Bool) (k : ℕ) (hk : k < l.length)
    (hpk : p (l[k]'hk) = true)
    (hbefore : ∀ j (hj : j < k), p (l[j]'(Nat.lt_trans hj hk)) = false) :
    l.findIdx? p = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  exact ⟨hk, hpk, fun j hj => by simp [hbefore j hj]⟩

theorem startRows_nodup : (startT.map Entry.row).Nodup := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  exact Tile.Construction.Return.WinnerReturnForced.startRows_nodup

theorem start_row_lt : ∀ e ∈ startT, e.row < 305 := by
  intro e he
  have hr : e.row ∈ Tile.Construction.Return.WinnerReturnForced.startRows := by
    rw [← Tile.Construction.Return.WinnerReturnForced.startT_rows]
    exact List.mem_map_of_mem he
  have h : ∀ r ∈ Tile.Construction.Return.WinnerReturnForced.startRows, r < 305 := by decide +kernel
  exact h _ hr

theorem startRow_lt (k : Fin 92) : startRow k < 305 := by
  rw [startRow_eq]
  exact start_row_lt _ (List.getElem_mem _)

theorem ain0_not_start : (199 : ℕ) ∉ startT.map Entry.row := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : (199 : ℕ) ∉ Tile.Construction.Return.WinnerReturnForced.startRows := by decide +kernel
  exact h

theorem claim_not_start : (72 : ℕ) ∉ startT.map Entry.row := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : (72 : ℕ) ∉ Tile.Construction.Return.WinnerReturnForced.startRows := by decide +kernel
  exact h

/-- **`fS 2 s` on the `k`-th RET_START row is the framed RACE55 `start k` tile.** -/
theorem fS_start (s : Fin 4) (k : Fin 92) :
    fS 2 s (inventoryTileAt (startRow k)) =
      Tile.Construction.Frames.Frozen.tile 2 (stringFamily.gen (s, .start k)) := by
  have hk : k.val < startT.length := by rw [startT_length]; exact k.isLt
  unfold fS
  rw [findIdx_eq_of startT _ k.val hk (by apply decide_eq_true; rw [startRow_eq]) ?before]
  · dsimp only
    rw [dif_pos k.isLt]
  case before =>
    intro j hj
    apply decide_eq_false
    intro heq
    have hrow := inventoryTileAt_inj (start_row_lt _ (List.getElem_mem _)) (startRow_lt k) heq
    rw [startRow_eq] at hrow
    have hj' : j < (startT.map Entry.row).length := by simp; omega
    have hk' : k.val < (startT.map Entry.row).length := by simp; exact hk
    have hnd := (List.getElem_inj (xs := startT.map Entry.row) (h₀ := hj') (h₁ := hk')
      startRows_nodup).mp (by simp only [List.getElem_map]; exact hrow)
    omega

/-- **`fS 2 s` on a row that is neither a RET_START row nor the AIN row is `fN 2 s`.** -/
theorem fS_nonstart (s : Fin 4) {i : ℕ} (hi : i < 305) (hns : i ∉ startT.map Entry.row)
    (h199 : i ≠ 199) :
    fS 2 s (inventoryTileAt i) = fN 2 s (inventoryTileAt i) := by
  unfold fS
  rw [List.findIdx?_eq_none_iff.mpr ?none]
  · dsimp only
    rw [if_neg]
    intro heq
    exact h199 (inventoryTileAt_inj hi (by decide) heq)
  case none =>
    intro e he
    apply decide_eq_false
    intro heq
    have hrow := inventoryTileAt_inj (start_row_lt e he) hi heq
    exact hns (hrow ▸ List.mem_map_of_mem he)

/-- **`fS 2 s` on the AIN row is the framed RACE55 `ain0` tile.** -/
theorem fS_ain0 (s : Fin 4) :
    fS 2 s (inventoryTileAt 199) = Tile.Construction.Frames.Frozen.tile 2
        (stringFamily.gen (s, .ain0)) := by
  unfold fS
  rw [List.findIdx?_eq_none_iff.mpr ?none]
  · dsimp only
    rw [if_pos (show inventoryTileAt 199 = inventoryTileAt
        Tile.Construction.Return.RoleData.ain0.val from rfl)]
  case none =>
    intro e he
    apply decide_eq_false
    intro heq
    have hrow := inventoryTileAt_inj (start_row_lt e he) (by decide) heq
    exact ain0_not_start (hrow ▸ List.mem_map_of_mem he)

/-- **The face law of the native spelling**, on every stock row. -/
theorem fS_face (s : Fin 4) {i : ℕ} (hi : i < 305) (e : Direction 3) :
    fS 2 s (inventoryTileAt i) (rotD 2 s e) = (inventoryTileAt i e).map (spellL s) := by
  by_cases hst : i ∈ startT.map Entry.row
  · obtain ⟨en, hen, hrow⟩ := List.mem_map.mp hst
    obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp hen
    have hk' : k < 92 := by rw [startT_length] at hk; exact hk
    have hsr : startRow ⟨k, hk'⟩ = i := by
      rw [startRow_eq]
      simp only [hek]
      exact hrow
    rw [← hsr, fS_start, framed_face, start_faces, Option.map_map]
    cases h : nativeTile (.start ⟨k, hk'⟩) e with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Function.comp_apply]
      rw [spellL_code s (retKind_start _ e b h)]
  · by_cases h199 : i = 199
    · subst h199
      rw [fS_ain0, framed_face, ain0_faces, Option.map_map]
      cases h : nativeTile .ain0 e with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Function.comp_apply]
        rw [spellL_code s (retKind_ain0 e b h)]
    · rw [fS_nonstart s hi hst h199]
      exact Tile.Construction.Return.RetLabels.fN_face s _ e

/-- **`fS 2 s` on the claim row `72` is the framed RACE55 claim tile.** -/
theorem fS_claim (s : Fin 4) :
    fS 2 s (inventoryTileAt 72) = Tile.Construction.Frames.Frozen.tile 2
        (stringFamily.gen (s, .claim)) := by
  rw [fS_nonstart s (by decide) claim_not_start (by decide)]
  funext d
  obtain ⟨e, rfl⟩ := Tile.Construction.Return.CdInstalledRepair.rotD_surjective 2 s d
  rw [Tile.Construction.Return.RetLabels.fN_face, framed_face, claim_faces, Option.map_map]
  cases h : nativeTile .claim e with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Function.comp_apply]
    rw [spellL_code s (retKind_claim e b h)]

/-- **Every row is a RET_START row, the AIN row, a repaired walk/C/D row, the claim row or a
seed-link row.** -/
theorem row_class : ∀ i : Fin 305,
    i.val ∈ startT.map Entry.row ∨ i.val = 199 ∨ i ∈ w11 ∨ i ∈ realC ∨ i ∈ realD ∨
      i.val = 72 ∨ i ∈ others := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : ∀ i : Fin 305,
      i.val ∈ Tile.Construction.Return.WinnerReturnForced.startRows ∨ i.val = 199 ∨ i ∈ w11 ∨ i ∈
          realC ∨ i ∈ realD ∨
        i.val = 72 ∨ i ∈ others := by
    decide +kernel
  exact h

/-- The seed-link rows carry only the centre and seed-link labels. -/
theorem others_faces : ∀ i ∈ others, ∀ e : Direction 3,
    inventoryTileAt i.val e = none ∨ inventoryTileAt i.val e = some 1 ∨
      inventoryTileAt i.val e = some 289 := by
  decide +kernel

/-- **No RET template row carries the centre, the gate or the seed link.** -/
theorem ret_faces : ∀ r ∈ retRows, ∀ e : Direction 3,
    inventoryTileAt r e ≠ some 1 ∧ inventoryTileAt r e ≠ some 286 ∧
      inventoryTileAt r e ≠ some 289 := by
  decide +kernel

theorem repair_not_start : ∀ i ∈ w11 ++ realC ++ realD, i.val ∉ startT.map Entry.row := by
  rw [Tile.Construction.Return.WinnerReturnForced.startT_rows]
  have h : ∀ i ∈ w11 ++ realC ++ realD, i.val ∉
      Tile.Construction.Return.WinnerReturnForced.startRows := by
    decide +kernel
  exact h

theorem repair_mem (i : Fin 305) (hi : i ∈ w11 ++ realC ++ realD) (h199 : i.val ≠ 199) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt i.val) ∈
      Tile.Construction.Return.SourceDecomposition.repair194.stock := by
  rw [Tile.Construction.Return.SourceDecomposition.repair_mem_iff]
  have hmem : ∀ L : List (Fin 305), i ∈ L →
      GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
          (inventoryTileAt i.val) ∈
        (Tile.Construction.Family.Family.ofList (L.filterMap
            Tile.Construction.Return.SourceDecomposition.repairTile?)).stock := by
    intro L hL
    rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset, List.mem_filterMap]
    exact ⟨i, hL, Tile.Construction.Return.CdInstalledRepair.repairTile?_some i⟩
  simp only [List.mem_append] at hi
  rcases hi with (hw | hc) | hd
  · refine Or.inl ⟨hmem _ hw, ?_⟩
    unfold Tile.Construction.Return.SourceDecomposition.retAin0?
    rw [Tile.Construction.Return.CdInstalledRepair.repairTile?_some]
    intro h
    have hr := GlueLift.liftTile_injective _ repairName_injective (Option.some.inj h)
    exact h199 (inventoryTileAt_inj i.isLt (by decide) hr)
  · exact Or.inr (Or.inl (hmem _ hc))
  · exact Or.inr (Or.inr (hmem _ hd))

/-- The six source fork faces carry no `'@'`. -/
theorem fork_no_at (p : Bool) (d : Direction 3) (y : String)
    (h : Tile.Construction.Prefix.InventoryRepair.sideZeroFork
        (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork p) d = some y) :
    '@' ∉ y.toList := by
  have key : ∀ (p : Bool) (d : Direction 3),
      ∀ z ∈ (Tile.Construction.Prefix.InventoryRepair.sideZeroFork
          (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork p) d).toList,
        '@' ∉ z.toList := by
    decide +kernel
  exact key p d y (by rw [h]; simp)

/-- **A tile with a frame-2 label (`… ++ "@F2"`) on some face is not a removed fork key.** -/
theorem not_delete6_of_frame2 (t : PhysicalTile 3 String) (d : Direction 3) (x : String)
    (h : t d =
        some (x ++ "@F2")) : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        t := by
  rw [Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff]
  rintro ⟨j, p, hj, rfl⟩
  rw [Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork,
      Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.mp h
  have hy' : '@' ∉ y.toList := fork_no_at p _ y hy
  unfold Tile.Construction.Frames.Frozen.label at hxy
  have hl := congrArg String.toList hxy
  rw [String.toList_append, String.toList_append] at hl
  have hsuf : Tile.Construction.Frames.Frozen.suffix j = "" ∨
      Tile.Construction.Frames.Frozen.suffix j = "@F1" ∨
      Tile.Construction.Frames.Frozen.suffix j = "@F3" := by
    fin_cases j
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact absurd rfl hj
    · exact Or.inr (Or.inr (by decide))
  rcases hsuf with h0 | h1 | h3
  · rw [h0] at hl
    apply hy'
    rw [show y.toList = y.toList ++ ("" : String).toList from by simp, hl]
    simp
  · rw [h1] at hl
    have := List.append_inj_right' hl (by decide)
    exact absurd this (by decide)
  · rw [h3] at hl
    have := List.append_inj_right' hl (by decide)
    exact absurd this (by decide)

end Tile.Construction.Return.RetRows



end

-- source: Tile.Construction.Return.RetInstalled
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetInstalled

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN refRet)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem realCD_ne_ain0 : ∀ i ∈ realC ++ realD, i.val ≠ 199 := by decide +kernel

end Tile.Construction.Return.RetInstalled



end

-- source: Tile.Construction.Intake.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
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

theorem seam_eq : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam =
    Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        Tile.Construction.Labels.Inventory.r5Inventory := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The seam repair of a pre-repair tile lies in the seam inventory. -/
theorem seam_mem_U5 {f : Tile.Construction.Labels.Inventory.Fam} {T : PhysicalTile 3 String}
    (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  rw [seam_eq,Tile.Construction.FrameZero.ApexSeamRepair.stock_mapInventory]
  exact Finset.mem_image_of_mem _ (Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f,hT⟩)

/-- The seam repair of a tile of a non-F family is not a deleted DELAY tile. -/
theorem seam_not_E {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  by_cases h : ∃ (k : Fin 4) (p : Bool), T =
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p
  · obtain ⟨k,p,rfl⟩ := h
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    intro hE
    obtain ⟨e,μ,q,ph,b,f',z,n,j,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _
        hE
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.query_ne_seamFork _ j k p e he
  · push Not at h
    rw [Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne T h]
    exact Tile.Construction.Seed.Seed.foreign_not_E _
        (Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign f hf) T hT

/-- **The seam step**: the seam repair of a tile of a non-F family is a U* tile. -/
theorem seam_mem_star {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (seam_mem_U5 hT)
      (seam_not_E hf hT)

theorem serial_cover (di do_ : Direction 3) (li lo :
    Tile.Construction.Race.Race55Source.BaseLabel) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Race.Race55Source.serial di do_ li lo) := by
  refine ⟨di,do_,fun e he => ?_⟩
  unfold Tile.Construction.Race.Race55Source.serial at he
  by_cases h1 : e = di
  · exact Or.inl h1
  · by_cases h2 : e = do_
    · exact Or.inr h2
    · simp [h1,h2] at he

theorem native_cover (r : Tile.Construction.Race.Race55Source.Role) (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Race.Race55Source.nativeTile r) := by
  cases r with
  | fork p => exact absurd rfl (hr p)
  | apex p k => exact serial_cover _ _ _ _
  | claim => exact serial_cover _ _ _ _
  | start k => exact serial_cover _ _ _ _
  | ain0 => exact serial_cover _ _ _ _

theorem race_face (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role) (d : Direction 3) :
    Tile.Construction.Race.Race55Source.stringFamily.gen (s,r) d =
      (Tile.Construction.Race.Race55Source.nativeTile r ((Tile.Construction.Race.Race55Source.rot
          s).symm d)).map
        (fun g => Tile.Construction.Race.Race55Source.spell (s,g)) := by
  simp [Tile.Construction.Race.Race55Source.stringFamily, Tile.Construction.Family.Family.lift,
      Tile.Construction.Family.Family.map, GlueLift.liftTile_apply,
    Tile.Construction.Race.Race55Source.typedFamily, Tile.Construction.Race.Race55Source.typedTile,
        Option.map_map, Function.comp_def]

theorem race_cover (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role)
    (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
          (s,r))) := by
  obtain ⟨a,b,h⟩ := native_cover r hr
  refine ⟨Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (2 : Fin 4).val)
      (Tile.Construction.Race.Race55Source.rot s a),
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (2 : Fin 4).val) (Tile.Construction.Race.Race55Source.rot s b),fun e he => ?_⟩
  rw [Tile.Construction.Frames.Frozen.tile_apply,race_face] at he
  have he' : Tile.Construction.Race.Race55Source.nativeTile r
      ((Tile.Construction.Race.Race55Source.rot s).symm
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          (2 : Fin 4).val)).symm e)) ≠ none := by
    intro hn
    rw [hn] at he
    exact he rfl
  rcases h _ he' with h' | h'
  · left
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq] at h'
    exact h'
  · right
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq] at h'
    exact h'

theorem race_mem (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
        (s,r)) ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.race55 2)).stock := by
  have hs := Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Race.Race55Source.stringFamily (s,r)
  have hf := Tile.Construction.Frames.Frozen.mem_stock_image (j := (2 : Fin 4)) hs
  change _ ∈ (if (2 : Fin 4).val = 0 then Tile.Construction.Race.Race55Source.stringFamily
    else Tile.Construction.Frames.Frozen.family 2
            Tile.Construction.Race.Race55Source.stringFamily).stock
  simpa using hf

/-- **A serial RACE55 role of frame 2 is a U* tile.** -/
theorem race_mem_star (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role)
    (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
        (s,r)) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfix : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
      (s,r))) =
      Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
          (s,r)) :=
    Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _ fun k p he =>
      Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three k p)
        (he ▸ race_cover s r hr)
  rw [← hfix]
  exact seam_mem_star (f := .race55 2) trivial (race_mem s r)

end

end Tile.Construction.Intake.Stock



end

-- source: Tile.Construction.Intake.PreEntryScript
section

set_option autoImplicit false

namespace Tile.Construction.Intake.PreEntryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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

/-- The aggregate seam map changes only the six deleted keys. -/
theorem seam_fixed_of_keep (t : PhysicalTile 3 String)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t) :
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll t = t := by
  have hn : ∀ (j : Fin 4), j ≠ 2 → ∀ p, t ≠
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p := by
    intro j hj p ht
    exact hkeep ((Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff t).mpr ⟨j, p, hj, ht⟩)
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
  rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepair_of_ne 3 t (hn 3 (by decide) true)
      (hn 3 (by decide) false),
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepair_of_ne 1 t (hn 1 (by decide) true)
        (hn 1 (by decide) false),
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepair_of_ne 0 t (hn 0 (by decide) true)
        (hn 0 (by decide) false)]

/-- A retained non-F source-family tile survives both installed repairs. -/
theorem family_mem_star {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {t : PhysicalTile 3 String} (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 t) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have h := Tile.Construction.Intake.Stock.seam_mem_star hf ht
  rw [seam_fixed_of_keep t hkeep] at h
  exact h

/-- Repaired RET source tiles remain in their non-F RET or RET_SIDE family. -/
theorem repaired_mem_star (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Return.SourceDecomposition.repair194.stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Return.RetNativeJ.sideImg s t))) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Return.RetNativeJ.sideImg s t) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  classical
  by_cases hs : s = 0
  · subst s
    apply family_mem_star (f := .ret 2) trivial _ hkeep
    change Tile.Construction.Frames.Frozen.tile 2 t ∈ (Tile.Construction.Return.Side.retFamily
        2).stock
    rw [Tile.Construction.Return.Side.frameStockCert.ret]
    apply Finset.mem_image_of_mem
    rw [Tile.Construction.Return.SourceDecomposition.base_stock]
    exact Finset.mem_union_right _ ht
  · have hs0 : s.val ≠ 0 := fun h => hs (Fin.ext h)
    let k : Fin 3 := ⟨s.val - 1, by omega⟩
    have hk : Tile.Construction.Return.Side.sideOfId k = s := by
      apply Fin.ext
      change (s.val - 1) + 1 = s.val
      omega
    apply family_mem_star (f := .retSide k 2) trivial _ hkeep
    change Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Return.RetNativeJ.sideImg s
        t) ∈
      (Tile.Construction.Return.Side.sideFamily (Tile.Construction.Return.Side.sideOfId k) 2).stock
    rw [hk]
    apply (Tile.Construction.Return.Side.sideFamily_mem_iff s 2 _).mpr
    exact ⟨t, ht, by simp only [Tile.Construction.Return.RetNativeJ.sideImg, if_neg hs]⟩

/-- A source receiver of a RET template face survives in the fixed S* stock. -/
theorem ret_receiver_mem_star (s : Fin 4) (i : Fin 305) {r : Nat}
    (hr : r ∈ Tile.Construction.Return.RetNativeJ.retRows) {e : Direction 3}
    {g : Tile.Construction.Return.Generated.Label}
    (hu : Tile.Construction.Return.Generated.inventoryTileAt r e = some g)
    (ht : Tile.Construction.Return.Generated.inventoryTileAt i.val e.opposite = some g) :
    Tile.Construction.Return.RetResidue.fS 2 s (Tile.Construction.Return.Generated.inventoryTileAt
        i.val) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hface : Tile.Construction.Return.RetResidue.fS 2 s
      (Tile.Construction.Return.Generated.inventoryTileAt i.val)
      (Tile.Construction.Return.RetNativeJ.rotD 2 s e.opposite) =
          some (Tile.Construction.Return.RetLabels.spellL s g) := by
    rw [Tile.Construction.Return.RetRows.fS_face s i.isLt, ht]
    rfl
  rw [Tile.Construction.Return.RetLabels.spellL_eq] at hface
  have hkeep := Tile.Construction.Return.RetRows.not_delete6_of_frame2 _ _ _ hface
  rcases Tile.Construction.Return.RetRows.row_class i with hst | h199 | hw | hc | hd | h72 | ho
  · obtain ⟨en, hen, hrow⟩ := List.mem_map.mp hst
    obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp hen
    have hk' : k < 92 := by rw [Tile.Construction.Return.RetRows.startT_length] at hk; exact hk
    have hsr : Tile.Construction.Return.RetRows.startRow ⟨k, hk'⟩ = i.val := by
      rw [Tile.Construction.Return.RetRows.startRow_eq]
      simp only [hek]
      exact hrow
    rw [← hsr, Tile.Construction.Return.RetRows.fS_start]
    exact Tile.Construction.Intake.Stock.race_mem_star s _ (fun _ h => by cases h)
  · rw [h199, Tile.Construction.Return.RetRows.fS_ain0]
    exact Tile.Construction.Intake.Stock.race_mem_star s _ (fun _ h => by cases h)
  · by_cases h199 : i.val = 199
    · rw [h199, Tile.Construction.Return.RetRows.fS_ain0]
      exact Tile.Construction.Intake.Stock.race_mem_star s _ (fun _ h => by cases h)
    · have hrep : i ∈ Tile.Construction.Return.RetRows.w11 ++
        Tile.Construction.Return.RetRows.realC ++ Tile.Construction.Return.RetRows.realD :=
        by simp [hw]
      rw [Tile.Construction.Return.RetRows.fS_nonstart s i.isLt
          (Tile.Construction.Return.RetRows.repair_not_start i hrep) h199]
        at hkeep ⊢
      exact repaired_mem_star s _ (Tile.Construction.Return.RetRows.repair_mem i hrep h199) hkeep
  · have hrep : i ∈ Tile.Construction.Return.RetRows.w11 ++
      Tile.Construction.Return.RetRows.realC ++ Tile.Construction.Return.RetRows.realD :=
      by simp [hc]
    have h199 : i.val ≠ 199 := Tile.Construction.Return.RetInstalled.realCD_ne_ain0 i (by simp [hc])
    rw [Tile.Construction.Return.RetRows.fS_nonstart s i.isLt
        (Tile.Construction.Return.RetRows.repair_not_start i hrep) h199]
      at hkeep ⊢
    exact repaired_mem_star s _ (Tile.Construction.Return.RetRows.repair_mem i hrep h199) hkeep
  · have hrep : i ∈ Tile.Construction.Return.RetRows.w11 ++
      Tile.Construction.Return.RetRows.realC ++ Tile.Construction.Return.RetRows.realD :=
      by simp [hd]
    have h199 : i.val ≠ 199 := Tile.Construction.Return.RetInstalled.realCD_ne_ain0 i (by simp [hd])
    rw [Tile.Construction.Return.RetRows.fS_nonstart s i.isLt
        (Tile.Construction.Return.RetRows.repair_not_start i hrep) h199]
      at hkeep ⊢
    exact repaired_mem_star s _ (Tile.Construction.Return.RetRows.repair_mem i hrep h199) hkeep
  · rw [h72, Tile.Construction.Return.RetRows.fS_claim]
    exact Tile.Construction.Intake.Stock.race_mem_star s _ (fun _ h => by cases h)
  · exfalso
    obtain ⟨h1, -, h289⟩ := Tile.Construction.Return.RetRows.ret_faces r hr e
    rcases Tile.Construction.Return.RetRows.others_faces i ho e.opposite with h0 | h0 | h0
    · rw [h0] at ht; cases ht
    · rw [h0] at ht
      exact h1 (hu.trans ht.symm)
    · rw [h0] at ht
      exact h289 (hu.trans ht.symm)

/-- Every nonfirst RET reference entry is an installed receiver of the preceding template. -/
theorem ret_successor_mem_star (s : Fin 4) (n m k : Nat)
    (hk : k + 1 < (Tile.Construction.Return.RetNativeJ.retRoute n m).length) :
    Tile.Construction.Return.RetResidue.fS 2 s ((Tile.Construction.Return.RetNativeJ.retRoute n
        m)[k + 1]'hk).2 ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  obtain ⟨e, -, g, hchild, hparent⟩ :=
    List.isChain_iff_getElem.mp (ret_reference_chain n m) k hk
  have hkp : k < (Tile.Construction.Return.WinnerReturnForced.mv
      (Tile.Construction.Return.WinnerReturnForced.walk n m)).length := by
    simp only [Tile.Construction.Return.RetNativeJ.retRoute, List.length_append,
        List.length_singleton] at hk
    omega
  have hparent_mem : (Tile.Construction.Return.RetNativeJ.retRoute n m)[k]'(by omega) ∈
      Tile.Construction.Return.WinnerReturnForced.mv
          (Tile.Construction.Return.WinnerReturnForced.walk n m) := by
    have he : (Tile.Construction.Return.RetNativeJ.retRoute n m)[k]'(by omega) =
        (Tile.Construction.Return.WinnerReturnForced.mv
            (Tile.Construction.Return.WinnerReturnForced.walk n m))[k]'hkp :=
      List.getElem_append_left hkp
    rw [he]
    exact List.getElem_mem hkp
  obtain ⟨en, hen, he⟩ := List.mem_map.mp hparent_mem
  rw [← he] at hparent
  obtain ⟨i, hi, ht⟩ :=
    (Tile.Construction.Return.Generated.tileSet_inventory_iff
      ((Tile.Construction.Return.RetNativeJ.retRoute n m)[k + 1]'hk).2).mp
        (ret_reference_mem n m _ (List.getElem_mem hk))
  rw [← ht] at hchild ⊢
  exact ret_receiver_mem_star s ⟨i, hi⟩ (Tile.Construction.Return.RetNativeJ.walk_row n m en hen)
    hparent (by simpa only [Direction.opposite_opposite] using hchild)

/-- All RET reference-route tiles, including its unplaced C′ successor, survive in S*. -/
theorem ret_reference_stock (s : Fin 4) (n m : Nat) :
    ∀ a ∈ Tile.Construction.Return.RetNativeJ.retRoute n m,
      Tile.Construction.Return.RetResidue.fS 2 s a.2 ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  cases k with
  | zero =>
    simp only [Tile.Construction.Return.RetNativeJ.retRoute,
        Tile.Construction.Return.WinnerReturnForced.mv,
        Tile.Construction.Return.WinnerReturnForced.walk_cons',
      List.map_cons, List.cons_append, List.getElem_cons_zero]
    change Tile.Construction.Return.RetResidue.fS 2 s
      (Tile.Construction.Return.Generated.inventoryTileAt
          Tile.Construction.Return.WinnerReturnForced.startHead.row) ∈ _
    rw [Tile.Construction.Return.RetResidue.startSeamS]
    exact Tile.Construction.Intake.Stock.race_mem_star s (.start 0) (fun _ h => by cases h)
  | succ k => exact ret_successor_mem_star s n m k hk

theorem ret_moves_stock_proof (c : ReceiverContext code) :
    ∀ a ∈ c.retMoves hcode hseed, a.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro a ha
  rw [ReceiverContext.retMoves, Tile.Construction.Return.RetNativeJ.schedR] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hbr : b ∈ Tile.Construction.Return.RetNativeJ.retRoute c.retWidth c.height :=
    List.mem_append_left _ hb
  dsimp only [Tile.Construction.Passes.Choice.mapMoveR]
  exact ret_reference_stock c.side c.retWidth c.height b hbr

end

end Tile.Construction.Intake.PreEntryScript



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.PreEntryScript in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (c : ReceiverContext code),
    ∀ a ∈ c.retMoves hcode hseed, a.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  @Tile.Construction.Intake.PreEntryScript.ret_moves_stock_proof
end
