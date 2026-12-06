-- Prove2me | solution 1 for Tile.Construction.Family.Owners.cdOwned
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:30:14.635828+00:00
-- url     : https://prove2.me/submissions/22e8b580-db04-444e-a55b-0dc5b7ae4c9a

import Theorems.hex_b5.hex_bb.Thm_Tile_Construction_Native_CD_nativeCd_eq_repaired
import Theorems.hex_fb.hex_9e.Thm_Tile_Construction_Family_Owners_owner_cases
import Definitions.hex_6e.hex_11.Def_Tile_Construction_Native_GateFibre4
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

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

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

/-- RET_START has 92 cells. -/
theorem length_startT : startT.length = 92 := by
  have h : startRows.length = 92 := by decide +kernel
  rw [← h, ← startT_rows, List.length_map]

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

end Tile.Construction.Labels.CDprime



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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

/-- `rotD frame s` is the direction map of `spellCD frame s`. -/
theorem spellCD_face (frame s : Fin 4) (t : PhysicalTile 3 Port) (e : Direction 3) :
    spellCD frame s t (rotD frame s e) =
      (t e).map (fun g => Tile.Construction.Frames.Frozen.label frame (portName s g)) := by
  simp only [spellCD, Tile.Construction.Frames.Frozen.tile, rotD]
  change Option.map _ (Option.map _ (t ((rhoPow s.val).inverse.rotateDirection
    ((rhoPow frame.val).inverse.rotateDirection ((rhoPow frame.val).rotateDirection
      ((rhoPow s.val).rotateDirection e)))))) = _
  rw [QuarterTurn.rotateDirection_inverse, QuarterTurn.rotateDirection_inverse]
  cases t e <;> rfl

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Return.CdInstalledRepair
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdInstalledRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (Port Role sourceFaces sourceFaces_portFace xp xm yp ym zp zm)

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn startT)

open Tile.Construction.Return.RetNativeJ (fN sideImg sideName rotD fN_face)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.CdNativeJ (RT tileOf konnTile gateTile refSys refStock)

open Tile.Construction.Return.CdCoherence (portName spellCD spellCD_face)

open Tile.Construction.Native.GateFibre4 (CdSpellRel)

open Tile.Construction.Family.AlphabetPresenter (ZStem)

noncomputable section

theorem fCS'_off (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String)
    (t : PhysicalTile 3 Port) (h : t ≠ konnTile) :
    fCS' s g t = Tile.Construction.Family.GateFibre3.fCS s g t := by
  classical
  simp only [fCS', if_neg h]

theorem fCS'_konn (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String) :
    fCS' s g konnTile = konnCarrier s := by
  classical
  simp [fCS']

theorem cprime_xp :
    inventoryTileAt cprimeIn.row xp = some (288 : Fin 290) := by decide +kernel

theorem cprime_xm : inventoryTileAt cprimeIn.row xm = none := by decide +kernel

theorem start_ne_cprime (hstart : StartShape)
    (e : Tile.Construction.Return.Generated.Entry) (he : e ∈ startT) :
    inventoryTileAt e.row ≠ inventoryTileAt cprimeIn.row := by
  intro h
  rcases hstart e he with hp | hm
  · rw [h, cprime_xp] at hp
    cases hp
  · rw [h, cprime_xm] at hm
    cases hm

theorem cprime_ne_ain0 :
    inventoryTileAt cprimeIn.row ≠
      inventoryTileAt Tile.Construction.Return.RoleData.ain0.val := by
  intro h
  have hshape := congrArg (fun t : RawTile => (t xm).isSome) h
  have hain : (inventoryTileAt Tile.Construction.Return.RoleData.ain0.val xm).isSome = true := by
      decide +kernel
  simp only [cprime_xm, hain] at hshape
  cases hshape

/-- A list theorem, proved before specialization to any source list. -/
theorem findIdx_none_of_false {α : Type*} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = false) → xs.findIdx? p = none
  | [], _ => rfl
  | x :: xs, h => by
      have hx : p x = false := h x List.mem_cons_self
      have ht : xs.findIdx? p = none :=
        findIdx_none_of_false p xs
          (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.findIdx?_cons, hx, ht, Bool.false_eq_true,
        if_false, Option.map_none]

section StartSearch

attribute [local irreducible] Tile.Construction.Return.Generated.startT

open Classical in
theorem cprime_findIdx_none (hstart : StartShape) :
    startT.findIdx?
      (fun e => decide (inventoryTileAt e.row =
        inventoryTileAt cprimeIn.row)) = none := by
  apply findIdx_none_of_false
  intro e he
  simp only [start_ne_cprime hstart e he, decide_false]

/-- The requested bridge, with no reduction of the concrete findIdx?. -/
theorem fS_cprime_eq_fN (hstart : StartShape) (s : Fin 4) :
    fS 2 s (inventoryTileAt cprimeIn.row) =
      fN 2 s (inventoryTileAt cprimeIn.row) := by
  classical
  unfold fS
  rw [cprime_findIdx_none hstart]
  exact if_neg cprime_ne_ain0

end StartSearch

theorem wireName_cd (s : Fin 4) (p : Port) :
    wireName s (.cd p) = portName s p := by
  cases p <;> dsimp only [wireName, baseName, wireBody, portBody, portName]
  all_goals apply String.toList_injective
  all_goals simp only [String.toList_append, List.append_assoc]
  all_goals rfl

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

/-- Replacing a nonempty string by itself. This is the empty-prefix /
empty-tail endpoint used by replace_side0. -/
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

/-- One initial occurrence, with later occurrences excluded by a
character that the pattern has and the tail does not have. -/
theorem replace_prefix_once
    (pat replacement tail : String) (hp : pat ≠ "")
    (c : Char) (hcpat : c ∈ pat.toList) (hctail : c ∉ tail.toList) :
    (pat ++ tail).replace pat replacement = replacement ++ tail := by
  by_cases ht : tail = ""
  · subst tail
    simpa using replace_exact pat replacement hp
  · have heq : (pat ++ tail).toSlice.copy = pat ++ tail := by
      simp
    let q : (pat ++ tail).toSlice.Pos :=
      Slice.Pos.ofEqAppend heq
    have hqsplit : q.Splits pat tail := by
      dsimp [q]
      exact Slice.Pos.splits_ofEqAppend heq
    have hqend : q < (pat ++ tail).toSlice.endPos := by
      have hend := (pat ++ tail).toSlice.splits_endPos
      apply (hqsplit.lt_iff_exists_eq_append hend).2
      exact ⟨tail, ht, by simpa using heq, by simp⟩
    have hmatch :
        IsLongestMatchAt pat (pat ++ tail).toSlice.startPos q := by
      apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨"", tail,
        by simpa using (pat ++ tail).toSlice.splits_startPos,
        by simpa using hqsplit⟩
    have hno :
        ∀ x : (pat ++ tail).toSlice.Pos,
          q ≤ x → x < (pat ++ tail).toSlice.endPos →
          ¬ MatchesAt pat x := by
      intro x hx _ hm
      obtain ⟨pre, post, hxsplit⟩ :=
        ForwardStringSearcher.matchesAt_iff_splits.mp hm
      obtain ⟨middle, _hpre, htail⟩ :=
        (hqsplit.le_iff_exists_eq_append hxsplit).mp hx
      apply hctail
      rw [htail]
      simp only [String.toList_append, List.mem_append]
      exact Or.inr (Or.inl hcpat)
    have hv : IsValidSearchFrom pat (pat ++ tail).toSlice.startPos
        [.matched (pat ++ tail).toSlice.startPos q,
          .rejected q (pat ++ tail).toSlice.endPos] := by
      apply IsValidSearchFrom.matched
      · exact hmatch
      · apply IsValidSearchFrom.mismatched hqend
        · intro x hlo hhi
          exact hno x hlo hhi
        · exact .endPos
    have hsuffix :
        ((pat ++ tail).toSlice.slice! q
          (pat ++ tail).toSlice.endPos).copy = tail := by
      rw [← String.Slice.slice_eq_slice! (h := q.le_endPos),
        String.Slice.slice_endPos]
      exact hqsplit.copy_sliceFrom_eq
    rw [replace_of_certificate (pat ++ tail) pat replacement hp _ hv]
    simp only [output, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, chunk,
      String.append_empty, hsuffix]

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

theorem nat_no_colon (n : Nat) :
    ':' ∉ (toString n).toList := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  intro h
  simpa using
    (Nat.isDigit_of_mem_toDigits
      (b := 10) (n := n) (c := ':') (by omega) (by omega) h)

theorem nat_no_hash (n : Nat) :
    '#' ∉ (toString n).toList := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  intro h
  simpa using
    (Nat.isDigit_of_mem_toDigits
      (b := 10) (n := n) (c := '#') (by omega) (by omega) h)

theorem noChar_append {c : Char} {a b : String}
    (ha : c ∉ a.toList) (hb : c ∉ b.toList) :
    c ∉ (a ++ b).toList := by
  simp only [String.toList_append, List.mem_append, not_or]
  exact ⟨ha, hb⟩

theorem portBody_no_colon (p : Port) :
    ':' ∉ (portBody p).toList := by
  cases p with
  | konn =>
      decide
  | cEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_colon i.val⟩
  | dEntry =>
      decide
  | dCont =>
      decide
  | dStop =>
      decide
  | contEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_colon i.val⟩
  | dGate =>
      decide

theorem portBody_no_hash (p : Port) :
    '#' ∉ (portBody p).toList := by
  cases p with
  | konn =>
      decide
  | cEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_hash i.val⟩
  | dEntry =>
      decide
  | dCont =>
      decide
  | dStop =>
      decide
  | contEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_hash i.val⟩
  | dGate =>
      decide

theorem wireBody_no_colon (w : Wire) :
    ':' ∉ (wireBody w).toList := by
  cases w with
  | cd p =>
      simpa [wireBody] using portBody_no_colon p
  | bstop =>
      decide

theorem wireBody_no_hash (w : Wire) :
    '#' ∉ (wireBody w).toList := by
  cases w with
  | cd p =>
      simpa [wireBody] using portBody_no_hash p
  | bstop =>
      decide

theorem baseName_no_hash (w : Wire) :
    '#' ∉ (baseName w).toList := by
  unfold baseName
  exact noChar_append
    (noChar_append (by decide) (wireBody_no_hash w))
    (by decide)

/-- The fixed literal concatenation is discharged once, rather than once
per wire. -/
theorem ret_prefix_join :
    ("c43-r1-" : String) ++ "ret[" = "c43-r1-ret[" := by
  decide

/-- Generic RET stripping. The sole body hypothesis is syntactic:
the body contains no colon. In particular it therefore cannot contain a
second occurrence of "c43-r1-RET:". -/
theorem strip_ret (body : String)
    (hb : ':' ∉ body.toList) :
    Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))) =
      "c43-r1-ret[" ++ body ++ "]" := by
  have hprb :
      "c43-r1-RET:" ++ ("ret[" ++ (body ++ "]")) ≠
        "c43-r1-PRB:win-climb[in]" := by
    intro h
    have h' := congrArg String.toList h
    simpa [String.toList_append] using h'
  have htail :
      ':' ∉ ("ret[" ++ (body ++ "]")).toList :=
    noChar_append (by decide)
      (noChar_append hb (by decide))
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg hprb]
  calc
    ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).replace
        "c43-r1-RET:" "c43-r1-" =
      "c43-r1-" ++ ("ret[" ++ (body ++ "]")) :=
        replace_prefix_once
          "c43-r1-RET:" "c43-r1-"
          ("ret[" ++ (body ++ "]"))
          (by decide) ':' (by decide) htail
    _ = ("c43-r1-" ++ "ret[") ++ (body ++ "]") := by
      rw [← String.append_assoc]
    _ = "c43-r1-ret[" ++ (body ++ "]") := by
      rw [ret_prefix_join]
    _ = "c43-r1-ret[" ++ body ++ "]" := by
      rw [← String.append_assoc]

/-- No case split at all: rawName is a RET spelling by construction,
and wireBody_no_colon is structural. -/
theorem strip_rawName (w : Wire) :
    Tile.Construction.Return.SourceDecomposition.stripDriver (rawName w) = baseName w := by
  change Tile.Construction.Return.SourceDecomposition.stripDriver
      ("c43-r1-RET:" ++ ("ret[" ++ (wireBody w ++ "]"))) =
    baseName w
  rw [strip_ret (wireBody w) (wireBody_no_colon w)]
  rfl

/-- Again no wire enumeration. The generic terminal theorem is
instantiated with the structural fact that baseName w contains no '#'. -/
theorem replace_side_wire (w : Wire) (replacement : String) :
    (zeroName w).replace "#side0" replacement =
      baseName w ++ replacement := by
  change (baseName w ++ "#side0").replace "#side0" replacement =
    baseName w ++ replacement
  exact replace_side0 (baseName w) replacement (baseName_no_hash w)

end TextCertificates

theorem sideName_zeroName (s : Fin 4) (w : Wire) :
    sideName s (zeroName w) = wireName s w := by
  by_cases hs : s = 0
  · subst s
    simp only [sideName, zeroName, wireName, String.append_assoc]
    rfl
  · simp only [sideName, if_neg hs, Tile.Construction.Return.Side.sideLabel,
      replace_side_wire, wireName, String.append_assoc]

theorem lift_comp {A B C : Type} (f : A → B) (g : B → C)
    (t : PhysicalTile 3 A) :
    GlueLift.liftTile g (GlueLift.liftTile f t) =
      GlueLift.liftTile (g ∘ f) t := by
  funext d
  simp only [GlueLift.liftTile_apply, Option.map_map]

/-- Transport a source-face identity through the repaired label spelling. -/
theorem repaired_of_source {t : RawTile} {v : PhysicalTile 3 Wire}
    (h : GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName t =
      GlueLift.liftTile rawName v) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName t =
      GlueLift.liftTile zeroName v := by
  have hh := congrArg (GlueLift.liftTile repairText) h
  rw [lift_comp, lift_comp] at hh
  have hp : repairText ∘ rawName = zeroName := by
    funext w
    simp only [Function.comp_apply, repairText, strip_rawName, zeroName]
  change GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName t =
    GlueLift.liftTile (repairText ∘ rawName) v at hh
  rw [hp] at hh
  exact hh

theorem rotD_surjective (frame s : Fin 4) :
    Function.Surjective (rotD frame s) := by
  intro d
  refine ⟨(Tile.Construction.Native.QT.rhoPow s.val).inverse.rotateDirection
    ((Tile.Construction.Native.QT.rhoPow frame.val).inverse.rotateDirection d), ?_⟩
  simp only [rotD, QuarterTurn.rotateDirection_inverse_right]

theorem spellWire_face (frame s : Fin 4) (t : PhysicalTile 3 Wire)
    (e : Direction 3) :
    spellWire frame s t (rotD frame s e) =
      (t e).map (fun w => Tile.Construction.Frames.Frozen.label frame (wireName s w)) := by
  simp only [spellWire, Tile.Construction.Frames.Frozen.tile, rotD]
  change Option.map _ (Option.map _
    (t ((Tile.Construction.Native.QT.rhoPow s.val).inverse.rotateDirection
      ((Tile.Construction.Native.QT.rhoPow frame.val).inverse.rotateDirection
        ((Tile.Construction.Native.QT.rhoPow frame.val).rotateDirection
          ((Tile.Construction.Native.QT.rhoPow s.val).rotateDirection e)))))) = _
  rw [QuarterTurn.rotateDirection_inverse, QuarterTurn.rotateDirection_inverse]
  cases t e <;> rfl

theorem spellWire_cd (frame s : Fin 4) (t : PhysicalTile 3 Port) :
    spellWire frame s (GlueLift.liftTile Wire.cd t) = spellCD frame s t := by
  funext d
  obtain ⟨e, rfl⟩ := rotD_surjective frame s d
  rw [spellWire_face, spellCD_face]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def, wireName_cd]

theorem fN_eq_spellWire_of_source (frame s : Fin 4)
    {t : RawTile} {v : PhysicalTile 3 Wire}
    (h : GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName t =
      GlueLift.liftTile rawName v) :
    fN frame s t = spellWire frame s v := by
  funext d
  obtain ⟨e, rfl⟩ := rotD_surjective frame s d
  rw [fN_face, spellWire_face]
  have hr := congrFun (repaired_of_source h) e
  simp only [GlueLift.liftTile_apply] at hr
  have hh := congrArg
    (Option.map (fun a => Tile.Construction.Frames.Frozen.label frame (sideName s a))) hr
  simpa only [Option.map_map, Function.comp_def, sideName_zeroName] using hh

/-- Each role is registered by six explicit projections of its named row.
    No decision procedure is applied to a table or stock. -/
theorem row_source_role (r : Role) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName
        (inventoryTileAt (roleRow r).val) =
      GlueLift.liftTile rawName (roleWire r) := by
  cases r with
  | c i =>
      fin_cases i <;> funext d <;> rcases d with ⟨a, sign⟩ <;>
        fin_cases a <;> cases sign <;> decide +kernel
  | fork =>
      funext d
      rcases d with ⟨a, sign⟩
      fin_cases a <;> cases sign <;> decide +kernel
  | cont i =>
      fin_cases i <;> funext d <;> rcases d with ⟨a, sign⟩ <;>
        fin_cases a <;> cases sign <;> decide +kernel
  | stop =>
      funext d
      rcases d with ⟨a, sign⟩
      fin_cases a <;> cases sign <;> decide +kernel

theorem fN_role (frame s : Fin 4) (r : Role) :
    fN frame s (inventoryTileAt (roleRow r).val) =
      spellCD frame s (sourceFaces r) := by
  rw [fN_eq_spellWire_of_source frame s (row_source_role r)]
  exact spellWire_cd frame s (sourceFaces r)

theorem fN_cprime (frame s : Fin 4) :
    fN frame s (inventoryTileAt cprimeIn.row) =
      spellCD frame s (sourceFaces (.c 0)) :=
  fN_role frame s (.c 0)

theorem role_ne_konn (r : Role) : sourceFaces r ≠ konnTile := by
  intro h
  have hf : sourceFaces r xm = some .konn := by rw [h]; rfl
  have hd := sourceFaces_portFace r xm .konn hf
  change (xm : Direction 3) = xp at hd
  cases hd

theorem role_ne_gate (r : Role) : sourceFaces r ≠ gateTile := by
  intro h
  have hf : sourceFaces r yp = some .dGate := by rw [h]; rfl
  have hd := sourceFaces_portFace r yp .dGate hf
  change (yp : Direction 3) = ym at hd
  cases hd

theorem gate_ne_konn : gateTile ≠ konnTile := by
  intro h
  have hf := congrFun h xm
  change (none : Option Port) = some .konn at hf
  cases hf

theorem fCS'_role (hstart : StartShape) (s : Fin 4) (r : Role) :
    fCS' s (spellCD 2 s) (sourceFaces r) = spellCD 2 s (sourceFaces r) := by
  classical
  rw [fCS'_off s (spellCD 2 s) _ (role_ne_konn r)]
  unfold Tile.Construction.Family.GateFibre3.fCS
  by_cases h0 : sourceFaces r = sourceFaces (.c 0)
  · rw [if_pos h0, fS_cprime_eq_fN hstart, fN_cprime, ← h0]
  · rw [if_neg h0, if_neg (role_ne_gate r)]

theorem fCS'_gate (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String) :
    fCS' s g gateTile = Tile.Construction.Frames.FrozenBgateSides.key s 2 := by
  classical
  rw [fCS'_off s g _ gate_ne_konn]
  simp only [Tile.Construction.Family.GateFibre3.fCS, if_neg (Ne.symm (role_ne_gate (.c 0))),
      if_true]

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

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end TextCertificates

theorem suffix_two : Tile.Construction.Frames.Frozen.suffix 2 = "@F2" := by decide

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

theorem stripped_cdCode : ∀ p : Tile.Construction.Labels.CDprime.Port,
    stripped (cdCode p) = "c43-r1-ret[" ++ Tile.Construction.Return.CdInstalledRepair.portBody p ++
        "]" := by
  decide +kernel

/-- **The only repaired walk row carrying a C′/D′ port is the KONN row `299`.** -/
theorem w11_no_cd : ∀ i ∈ w11, i.val ≠ 299 →
    ∀ (e : Direction 3) (p : Tile.Construction.Labels.CDprime.Port), inventoryTileAt i.val e ≠
        some (cdCode p) := by
  decide +kernel

/-- Every real C/D row is the row of a C′/D′ role. -/
theorem cd_row_role : ∀ i ∈ realC ++ realD,
    ∃ r : Tile.Construction.Labels.CDprime.Role, Tile.Construction.Return.CdInstalledRepair.roleRow
        r = i := by
  decide +kernel

end Tile.Construction.Return.RetRows



end

-- source: Tile.Construction.Native.CD
section

set_option autoImplicit false

namespace Tile.Construction.Native.CD

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (xm sourceFaces)

open Tile.Construction.Return.Generated (inventoryTileAt startT)

open Tile.Construction.Return.CdNativeJ (konnTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The RACE55 `start k` tile is a serial tile entering at `sIn k` and leaving at `sOut k`: for
`k < 42` neither port is `+x`, and for `k ≥ 42` the exit port is `-x`. -/
theorem start_tile_shape (k : Fin 92) :
    Tile.Construction.Race.Race55Source.nativeTile (.start k)
        Tile.Construction.Race.Race55Source.xp = none ∨
      (Tile.Construction.Race.Race55Source.nativeTile (.start k)
          Tile.Construction.Race.Race55Source.xm).isSome = true := by
  by_cases hk : k.val < 42
  · left
    have hi : Tile.Construction.Race.Race55Source.sIn k ≠
        Tile.Construction.Race.Race55Source.xp := by
      unfold Tile.Construction.Race.Race55Source.sIn
      split_ifs with h1 h2
      · decide
      · decide
      · exfalso
        omega
    have ho : Tile.Construction.Race.Race55Source.sOut k ≠
        Tile.Construction.Race.Race55Source.xp := by
      unfold Tile.Construction.Race.Race55Source.sOut
      rw [if_pos hk]
      split_ifs with h1
      · decide
      · decide
    change Tile.Construction.Race.Race55Source.serial (Tile.Construction.Race.Race55Source.sIn k)
        (Tile.Construction.Race.Race55Source.sOut k)
      (Tile.Construction.Race.Race55Source.sInLabel k)
          (Tile.Construction.Race.Race55Source.sOutLabel k) Tile.Construction.Race.Race55Source.xp =
          none
    simp only [Tile.Construction.Race.Race55Source.serial]
    rw [if_neg (Ne.symm hi), if_neg (Ne.symm ho)]
  · right
    have ho : Tile.Construction.Race.Race55Source.sOut k =
        Tile.Construction.Race.Race55Source.xm := by
      unfold Tile.Construction.Race.Race55Source.sOut
      rw [if_neg (show ¬ k.val < 11 by omega), if_neg hk]
    change (Tile.Construction.Race.Race55Source.serial (Tile.Construction.Race.Race55Source.sIn k)
        (Tile.Construction.Race.Race55Source.sOut k)
      (Tile.Construction.Race.Race55Source.sInLabel k)
          (Tile.Construction.Race.Race55Source.sOutLabel k)
          Tile.Construction.Race.Race55Source.xm).isSome = true
    simp only [Tile.Construction.Race.Race55Source.serial]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact absurd ho.symm h2

/-- Every RET_START row has a blank `+x` face or a nonblank `-x` face: the rows are the coded
RACE55 `start k` tiles (`Tile.Construction.Return.RetRows.start_faces`), whose shape is
`start_tile_shape`. -/
theorem start_shape92 : Tile.Construction.Return.CdInstalledRepair.StartShape := by
  unfold Tile.Construction.Return.CdInstalledRepair.StartShape
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hi' : i < 92 := by
    rw [Tile.Construction.Return.RetRows.startT_length] at hi
    exact hi
  have hrow : (startT[i]'hi).row = Tile.Construction.Return.RetRows.startRow ⟨i, hi'⟩ := by
    rw [Tile.Construction.Return.RetRows.startRow_eq]
  rw [hrow, Tile.Construction.Return.RetRows.start_faces,
      Tile.Construction.Return.RetRows.start_faces, Option.isSome_map]
  rcases start_tile_shape ⟨i, hi'⟩ with h | h
  · exact Or.inl ((congrArg (Option.map Tile.Construction.Return.RetRows.code) h).trans rfl)
  · exact Or.inr h

end

end Tile.Construction.Native.CD



end

-- source: Tile.Construction.Family.Owners
section

set_option autoImplicit false

namespace Tile.Construction.Family.Owners

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN sideName)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- No RACE55 base spelling is a C′/D′ port spelling. -/
theorem race55_no_cd : ∀ (b : BaseLabel) (p : Tile.Construction.Labels.CDprime.Port),
    Tile.Construction.Race.Race55Source.baseSpell b ≠ "c43-r1-ret[" ++
        Tile.Construction.Return.CdInstalledRepair.portBody p ++ "]" := by
  decide +kernel

theorem body_gate : ∀ p : Tile.Construction.Labels.CDprime.Port,
    "c43-r1-ret[" ++ Tile.Construction.Return.CdInstalledRepair.portBody p ++ "]" =
        "c43-r1-ret[D,gate]" → p = .dGate := by
  decide +kernel

theorem nativeCd_role (s : Fin 4) (r : Tile.Construction.Labels.CDprime.Role) :
    Tile.Construction.Native.BoardS.nativeCd s (Tile.Construction.Labels.CDprime.sourceFaces r) =
      Tile.Construction.Return.CdCoherence.spellCD 2 s (Tile.Construction.Labels.CDprime.sourceFaces
          r) := by
  rw [Tile.Construction.Native.CD.nativeCd_eq_repaired s]
  exact Tile.Construction.Return.CdInstalledRepair.fCS'_role
      Tile.Construction.Native.CD.start_shape92 s r

theorem cdLabel_eq (s : Fin 4) (p : Tile.Construction.Labels.CDprime.Port) :
    Tile.Construction.Frames.Frozen.label 2 (Tile.Construction.Return.CdCoherence.portName s p) =
      (("c43-r1-ret[" ++ Tile.Construction.Return.CdInstalledRepair.portBody p ++ "]") ++ tag s) ++
          "@F2" := by
  rw [← Tile.Construction.Return.CdInstalledRepair.wireName_cd]
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Return.CdInstalledRepair.wireName
      Tile.Construction.Return.CdInstalledRepair.baseName
    Tile.Construction.Return.CdInstalledRepair.wireBody tag
  rw [suffix_two]
  simp only [String.append_assoc]

/-- **`CdOwned s` for the KONN-patched native C′/D′ map.** -/
theorem cdOwned_proof (s : Fin 4) : Tile.Construction.Native.GateFibre4.CdOwned s
    (Tile.Construction.Native.BoardS.nativeCd s) := by
  intro r e x hx hface hsome
  rw [nativeCd_role, Tile.Construction.Return.CdCoherence.spellCD_face] at hface hsome
  rw [Option.isSome_map] at hsome
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
  rw [hp, Option.map_some, cdLabel_eq] at hface
  have hy : '#' ∉ ("c43-r1-ret[" ++ Tile.Construction.Return.CdInstalledRepair.portBody p ++
      "]").toList := by
    rw [← stripped_cdCode p]
    exact stripped_no_hash _
  have hR : RetNs ("c43-r1-ret[" ++ Tile.Construction.Return.CdInstalledRepair.portBody p ++ "]") ∨
      ("c43-r1-ret[" ++ Tile.Construction.Return.CdInstalledRepair.portBody p ++ "]") =
          "c43-r1-win-climb[in]" := by
    left
    unfold RetNs
    rw [String.toList_append, String.toList_append, List.append_assoc]
    exact List.prefix_append _ _
  rcases owner_cases x hx _ _ s hy hR hface with
    ⟨i0, hi0, h199, rfl, e', g', hg', hyk⟩ | ⟨rr, d', b, rfl, hport, hb⟩ | ⟨hyg, rfl⟩
  · have hgg : g' = cdCode p := stripped_injective (hyk.trans (stripped_cdCode p).symm)
    subst hgg
    simp only [List.mem_append] at hi0
    rcases hi0 with (hw | hc) | hd
    · by_cases h299 : i0.val = 299
      · refine ⟨Tile.Construction.Return.CdNativeJ.konnTile,
          Tile.Construction.Return.CdNativeJ.tileOf_mem .konn, ?_⟩
        rw [Tile.Construction.Native.CD.nativeCd_eq_repaired,
            Tile.Construction.Return.CdInstalledRepair.fCS'_konn]
        unfold Tile.Construction.Return.CdInstalledRepair.konnCarrier
        rw [show Tile.Construction.Return.CdInstalledRepair.row299.val = i0.val from h299.symm]
      · exact absurd hg' (w11_no_cd i0 hw h299 e' p)
    · obtain ⟨r', hr'⟩ := cd_row_role i0 (by simp [hc])
      refine ⟨Tile.Construction.Labels.CDprime.sourceFaces r',
          Tile.Construction.Return.CdNativeJ.tileOf_mem (.role r'), ?_⟩
      rw [nativeCd_role, ← Tile.Construction.Return.CdInstalledRepair.fN_role, hr']
    · obtain ⟨r', hr'⟩ := cd_row_role i0 (by simp [hd])
      refine ⟨Tile.Construction.Labels.CDprime.sourceFaces r',
          Tile.Construction.Return.CdNativeJ.tileOf_mem (.role r'), ?_⟩
      rw [nativeCd_role, ← Tile.Construction.Return.CdInstalledRepair.fN_role, hr']
  · exact (race55_no_cd b p hb).elim
  · have hp' : p = .dGate := body_gate p hyg
    subst hp'
    refine ⟨Tile.Construction.Return.CdNativeJ.gateTile,
        Tile.Construction.Return.CdNativeJ.tileOf_mem .gate, ?_⟩
    rw [Tile.Construction.Native.CD.nativeCd_eq_repaired,
        Tile.Construction.Return.CdInstalledRepair.fCS'_gate]

end Tile.Construction.Family.Owners



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.Owners in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry) in
open Tile.Construction.Return.RetNativeJ (retRows rotD fN sideName) in
open Tile.Construction.Return.RetResidue (fS) in
open Tile.Construction.Return.RetLabels in
open Tile.Construction.Family.CensusA (RetFree) in
open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily) in
open Tile.Construction.Native.QT (rhoPow) in
theorem solution :
    ∀ (s : Fin 4),
    Tile.Construction.Native.GateFibre4.CdOwned s
    (Tile.Construction.Native.BoardS.nativeCd s) :=
  @Tile.Construction.Family.Owners.cdOwned_proof
end
