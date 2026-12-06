-- Prove2me | solution 1 for Tile.Construction.Passes.Out.BtermLiftContact.copy_station_label_ne_initial
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:38:01.964811+00:00
-- url     : https://prove2.me/submissions/21f9a39f-20de-477d-aa17-b4649febc45e

import Definitions.hex_fa.hex_85.Def_Tile_Construction_Family_FStationCodebook
import Theorems.hex_1b.hex_c6.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_SourceWord_baseWord_good
import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
import Theorems.hex_6e.hex_71.Thm_Tile_Construction_Passes_Delay_SpellFaithful2_spellG_inj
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

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

/-- A prefix admitting no start, followed by a string avoiding the first byte. -/
theorem noStartIn_append {p q pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoStartIn p pat) (hq : NoByte (pat.toByteArray[0]'h0) q) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_right (by omega)]
    intro he
    exact hq _ _ (by simpa using Option.some.inj he)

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

theorem concat_nil : concat [] = "" := rfl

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

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

end Tile.Construction.Passes.Lift.CopyFamily



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellC p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

theorem spellG2_tag (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (p : Parity) (s : State) (b : Bool)
        (l : LL) :
    spellG2 j mu (tag p s b l) =
      spellW (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘ baseL p s b) l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

@[simp] theorem toString_str (s : String) : toString s = s := rfl

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

/-- **Every face label of the fixed local station blocks is in the alphabet** (eight fixed
station shapes, not a stock). -/
theorem ents_okL : ∀ (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (b w : Bool),
    ((ents p b w).all fun en =>
      (Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
        match en.t e with | some l => okL l | none => true)) = true := by
  intro p b w
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem tag_canon (p : Tile.Construction.Passes.Lift.Lift1J.Parity) (s : State) (b : Bool) (l : LL)
    (hl : okL l = true) : CanonB (tag p s b l) = true := by
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    ⟨l, k⟩ | _ <;>
  simp_all [tag, tag', CanonB, okL, isCur, privBase]

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Family.FStationCodebook
section

set_option autoImplicit false

namespace Tile.Construction.Family.FStationCodebook

/-- **Soundness of the mask checker**: a passing list has no repeated code and avoids the
initial mask. -/
theorem maskCheck_sound : ∀ (l : List ℕ) (m : ℕ), maskCheck l m = true →
    l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | c :: cs, m, h => by
    simp only [maskCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hnd, hav⟩ := maskCheck_sound cs _ hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun c' hc' => ?_⟩
    · have := hav c hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
      simp at this
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · have := hav c' hc'
        rw [Nat.testBit_or] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

theorem maskCheck_nodup {l : List ℕ} (h : maskCheck l 0 = true) : l.Nodup :=
  (maskCheck_sound l 0 h).1

/-- A function on a finite range is injective when the list of its codes has no repetition. -/
theorem injective_of_nodup {n : ℕ} {α : Type} (f : Fin n → α) (code : α → ℕ)
    (hcode : Function.Injective code)
    (h : ((List.finRange n).map (fun x => code (f x))).Nodup) : Function.Injective f := by
  intro x y hxy
  exact List.inj_on_of_nodup_map h (List.mem_finRange x) (List.mem_finRange y)
    (by simp only [hxy])

section Trv

open Tile.Construction.Travel.TrvControl (State StateName FinalKey stateName finalKey)

open Tile.Construction.Travel.TrvKey (Key Mode)

end Trv

section Lift

open Tile.Construction.Passes.Lift.Lft1Control (State StateName FinalKey stateName finalKey)

theorem liftCode_injective : Function.Injective liftCode := by
  intro a b h
  rcases a with n | _ | (_ | _ | _) <;> rcases b with n' | _ | (_ | _ | _) <;>
    simp only [liftCode] at h <;>
    first
    | rfl
    | (congr 1; omega)
    | omega

/-- The one kernel run of the LIFT_1 name checker. -/
theorem liftMask_true : liftMask = true := by decide +kernel

/-- **`LiftNameCodebook`**: the 161 LIFT_1 state names are distinct. -/
theorem liftName : Tile.Construction.Passes.Delay.SpellFaithful2.LiftNameCodebook :=
  injective_of_nodup stateName liftCode liftCode_injective (maskCheck_nodup liftMask_true)

/-- The one kernel run of the LIFT_1 final-key checker. -/
theorem liftFinal_true : liftFinalCheck = true := by decide +kernel

theorem lift_final_name (x : State) (k : FinalKey) (h : finalKey x = some k) :
    stateName x = .final k := by
  have := (List.all_eq_true.mp liftFinal_true) x (List.mem_finRange x)
  rw [h] at this
  exact beq_iff_eq.mp this

/-- **`LiftFinalCodebook`**: a LIFT_1 final key is carried by one state only. -/
theorem liftFinal : Tile.Construction.Passes.Delay.SpellFaithful2.LiftFinalCodebook := by
  intro x x' h hs
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  apply liftName
  rw [lift_final_name x k hk, lift_final_name x' k (h ▸ hk)]

end Lift

end Tile.Construction.Family.FStationCodebook



end

-- source: Tile.Construction.Passes.Lift.Lft1StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG Ent LL relabel inLab isPriv dirF FaceF relabelMove)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

theorem face_canon (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b (written s b)) (e : Direction 3) (γ : GLab)
    (h : relabel (tag p s b) en.t e = some γ) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
        γ = true := by
  simp only [relabel] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.ents_okL p b
      (written s b)) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact Tile.Construction.Passes.Delay.SpellFaithful2.tag_canon p s b l h2

end Tile.Construction.Passes.Lift.Lft1StationOrient



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem noHot_nat (n : Nat) : NoHot (toString n) := by
  intro c hc
  have hd : c.isDigit = true :=
    Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hc)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst c
    exact (by decide : ('L' : Char).isDigit ≠ true) hd
  · intro h
    subst c
    exact (by decide : ('T' : Char).isDigit ≠ true) hd
  · intro h
    subst c
    exact (by decide : ('~' : Char).isDigit ≠ true) hd

theorem NoHot.append {a b : String} (ha : NoHot a) (hb : NoHot b) :
    NoHot (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

/-- This append law requires a clean left piece. It is not an arbitrary
append homomorphism: the whole ~D/~T tokens must stay together. -/
theorem unpaintChars_clean_append (xs tail : List Char)
    (hx : ∀ c ∈ xs, c ≠ 'L' ∧ c ≠ 'T' ∧ c ≠ '~') :
    unpaintChars (xs ++ tail) = xs ++ unpaintChars tail := by
  revert hx
  induction xs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro hx
    have hc := hx c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x ≠ 'L' ∧ x ≠ 'T' ∧ x ≠ '~' :=
      fun x h => hx x (List.mem_cons_of_mem _ h)
    simp only [List.cons_append]
    conv_lhs => unfold unpaintChars
    simp only [if_neg hc.1, if_neg hc.2.1, if_neg hc.2.2]
    rw [ih hcs]

/-- Each complete token can be read before an arbitrary tail. -/
theorem unpaint_atom_append (a : Atom) (ha : GoodAtom a) (tail : List Char) :
    unpaintChars ((atomSpell a).toList ++ tail) =
      (oldAtomSpell a).toList ++ unpaintChars tail := by
  cases a with
  | txt s => exact unpaintChars_clean_append s.toList tail ha
  | state j =>
    rcases j with ⟨j, hj⟩
    interval_cases j <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.passName,
        Tile.Construction.Passes.Lift.CopyFamily.passNumber, unpaintChars,
        show Nat.toDigits 10 2 = ['2'] from rfl,
        show Nat.toDigits 10 3 = ['3'] from rfl]
  | key j =>
    rcases j with ⟨j, hj⟩
    interval_cases j <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.passKey,
        Tile.Construction.Passes.Lift.CopyFamily.passNumber, unpaintChars,
        show Nat.toDigits 10 2 = ['2'] from rfl,
        show Nat.toDigits 10 3 = ['3'] from rfl]
  | mode mu =>
    cases mu <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.modeName,
          unpaintChars]
  | trvHeader mu =>
    cases mu <;> simp [atomSpell, oldAtomSpell, unpaintChars]

theorem unpaint_word_append (w : List Atom) (hw : GoodWord w) (tail : List Char) :
    unpaintChars ((paintWord w).toList ++ tail) =
      (oldWord w).toList ++ unpaintChars tail := by
  revert hw
  induction w with
  | nil => intro _; rfl
  | cons a w ih =>
    intro hw
    have ha : GoodAtom a := hw a (List.mem_cons_self ..)
    have ht : GoodWord w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    change unpaintChars (((atomSpell a ++ paintWord w).toList) ++ tail) =
      (oldAtomSpell a ++ oldWord w).toList ++ unpaintChars tail
    simp only [String.toList_append, List.append_assoc]
    rw [unpaint_atom_append a ha, ih ht]

theorem unpaint_word (w : List Atom) (hw : GoodWord w) :
    unpaint (paintWord w) = oldWord w := by
  have h := unpaint_word_append w hw []
  simp only [List.append_nil, unpaintChars] at h
  exact (congrArg String.ofList h).trans String.ofList_toList

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn noStartIn_of_noByte noStartIn_append noByte_toString)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk replace_chunks concat_cons concat_nil)

theorem ne_of_noStartIn {s pat : String} (hp : 0 < pat.toByteArray.size)
    (h : NoStartIn s pat) : s ≠ pat := by
  rintro rfl
  obtain ⟨k, hk, -, hne⟩ := h 0 hp
  exact hne (by simp)

theorem replace_state (S K S' : String) (w : List Piece) (hw : GoodW w)
    (hS0 : 0 < S.toByteArray.size) (hSb : S.toByteArray[0]'hS0 = 76)
    (hK : 0 < K.utf8ByteSize ∧ NoStartIn K S) :
    (renderW S K w).replace S S' = renderW S' K w := by
  have hSne : S ≠ "" := by rintro rfl; simp at hS0
  have hlit : ∀ s, NoByte 76 s → NoStartIn s S := fun s hs =>
    noStartIn_of_noByte hS0 (by simpa only [hSb] using hs)
  rw [renderW, replace_chunks S S' hSne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | state => simp [pieceStr]
    | key => simp [pieceStr, ne_of_noStartIn hS0 hK.2]
    | txt s =>
      have hs := hw _ hx
      simp only [GoodP] at hs
      simp [pieceStr, ne_of_noStartIn hS0 (hlit s hs.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | state => exact Or.inl rfl
    | key => exact Or.inr hK
    | txt s =>
      have hs := hw _ hx
      exact Or.inr ⟨hs.1, hlit s hs.2.1⟩

theorem replace_key (S K K' : String) (w : List Piece) (hw : GoodW w)
    (hK0 : 0 < K.toByteArray.size) (hKb : K.toByteArray[0]'hK0 = 76)
    (hS : 0 < S.utf8ByteSize ∧ NoStartIn S K) :
    (renderW S K w).replace K K' = renderW S K' w := by
  have hKne : K ≠ "" := by rintro rfl; simp at hK0
  have hlit : ∀ s, NoByte 76 s → NoStartIn s K := fun s hs =>
    noStartIn_of_noByte hK0 (by simpa only [hKb] using hs)
  rw [renderW, replace_chunks K K' hKne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | state => simp [pieceStr, ne_of_noStartIn hK0 hS.2]
    | key => simp [pieceStr]
    | txt s =>
      have hs := hw _ hx
      simp only [GoodP] at hs
      simp [pieceStr, ne_of_noStartIn hK0 (hlit s hs.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | state => exact Or.inr hS
    | key => exact Or.inl rfl
    | txt s =>
      have hs := hw _ hx
      exact Or.inr ⟨hs.1, hlit s hs.2.1⟩

theorem passName_noKey (j : Pass) :
    0 < (Tile.Construction.Passes.Lift.CopyFamily.passName j).utf8ByteSize ∧
      NoStartIn (Tile.Construction.Passes.Lift.CopyFamily.passName j) oldKey := by
  constructor
  · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
    have h : 0 < ("LFT." : String).utf8ByteSize := by decide
    simp only [String.utf8ByteSize_append]
    omega
  · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
    apply noStartIn_append (by decide : 0 < oldKey.toByteArray.size) (by decide)
    exact noByte_toString 76 (by decide) _

theorem copySpell_word (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu (renderW oldState oldKey w) =
      renderW (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w ++
        "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell
    Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell
  change ((renderW oldState oldKey w).replace oldState
      (Tile.Construction.Passes.Lift.CopyFamily.passName j)).replace
    oldKey (Tile.Construction.Passes.Lift.CopyFamily.passKey j) ++ "~" ++
        Tile.Construction.Passes.Lift.CopyFamily.modeName mu = _
  rw [replace_state oldState oldKey (Tile.Construction.Passes.Lift.CopyFamily.passName j) w hw
      (by decide) (by decide) ⟨by decide, by decide⟩,
    replace_key (Tile.Construction.Passes.Lift.CopyFamily.passName j) oldKey
        (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w hw
      (by decide) (by decide) (passName_noKey j)]

theorem Cold.app {a b : String} (ha : Cold a) (hb : Cold b) : Cold (a ++ b) :=
  ⟨NoByte.append ha.1 hb.1, NoHot.append ha.2 hb.2⟩

theorem cold_nat (n : Nat) : Cold (toString n) :=
  ⟨noByte_toString 76 (by decide) n, noHot_nat n⟩

theorem identity_source :
    Tile.Construction.Passes.Lift.Lft1Control.sourceStateName identityState = oldState := rfl

theorem identity_reset :
    Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell identityState = oldKey := rfl

theorem baseL_word (p : Parity) (b : Bool) (l : LL) :
    Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b l =
        renderW oldState oldKey (baseWord p b l) := by
  cases l <;> (try cases ‹GuidePort›) <;>
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.baseL, baseWord, stateWord, transitionWord,
      Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
          Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell,
          Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
          Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionOf, renderW, pieceStr, List.map] <;>
    simp only [Tile.Construction.Passes.Lift.CopyFamily.identity_step,
        Tile.Construction.Passes.Lift.CopyFamily.identity_written,
      ite_self, identity_source, identity_reset, concat_cons, concat_nil,
      String.append_empty, String.empty_append, String.append_assoc]

theorem concat_append (u v : List String) : concat (u ++ v) = concat u ++ concat v := by
  induction u with
  | nil => simp only [List.nil_append, concat_nil, String.empty_append]
  | cons s u ih =>
      simp only [List.cons_append, concat_cons, ih, String.append_assoc]

theorem paint_append (u v : List Atom) :
    paintWord (u ++ v) = paintWord u ++ paintWord v := by
  simp only [paintWord, List.map_append, concat_append]

theorem old_append (u v : List Atom) : oldWord (u ++ v) = oldWord u ++ oldWord v := by
  simp only [oldWord, List.map_append, concat_append]

theorem paint_txt (s : String) : paintWord [.txt s] = s := by
  simp only [paintWord, List.map, concat_cons, concat_nil, atomSpell, String.append_empty]

theorem old_txt (s : String) : oldWord [.txt s] = s := by
  simp only [oldWord, List.map, concat_cons, concat_nil, oldAtomSpell, String.append_empty]

theorem paint_atoms (j : Pass) (w : List Piece) :
    paintWord (w.map (toAtom j)) =
      renderW (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w := by
  have h : atomSpell ∘ toAtom j =
      pieceStr (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) := by
    funext a
    cases a <;> rfl
  simp only [paintWord, renderW, List.map_map, h]

theorem old_atoms (j : Pass) (w : List Piece) :
    oldWord (w.map (toAtom j)) = renderW oldState oldKey w := by
  have h : oldAtomSpell ∘ toAtom j = pieceStr oldState oldKey := by
    funext a
    cases a <;> rfl
  simp only [oldWord, renderW, List.map_map, h]

theorem good_append {u v : List Atom} (hu : GoodWord u) (hv : GoodWord v) :
    GoodWord (u ++ v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hu a) (hv a)

theorem good_txt (s : String) (hs : NoHot s) : GoodWord [.txt s] := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact hs

theorem good_mode (mu : Mode) : GoodWord [.mode mu] := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  trivial

theorem good_atoms (j : Pass) (w : List Piece) (hw : GoodW w) :
    GoodWord (w.map (toAtom j)) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  cases x with
  | state => trivial
  | key => trivial
  | txt s => exact (hw _ hx).2.2

theorem paint_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    paintWord (copyAtoms j mu w) = Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (renderW oldState oldKey w) := by
  rw [copySpell_word j mu w hw, copyAtoms, paint_append, paint_atoms]
  simp only [paintWord, List.map, concat_cons, concat_nil, atomSpell,
    String.append_empty, String.append_assoc]

theorem old_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) :
    oldWord (copyAtoms j mu w) = renderW oldState oldKey w := by
  rw [copyAtoms, old_append, old_atoms]
  simp only [oldWord, List.map, concat_cons, concat_nil, oldAtomSpell,
    String.append_empty]

theorem good_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    GoodWord (copyAtoms j mu w) := good_append (good_atoms j w hw) (good_mode mu)

theorem paint_shearWord (w : List Atom) (k : Nat) :
    paintWord (shearWord w k) = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (paintWord w)
        k := by
  rw [shearWord, paint_append, paint_append, paint_txt, paint_txt]
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.append_assoc]

theorem old_shearWord (w : List Atom) (k : Nat) :
    oldWord (shearWord w k) = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (oldWord w) k := by
  rw [shearWord, old_append, old_append, old_txt, old_txt]
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.append_assoc]

theorem good_shearWord (w : List Atom) (k : Nat) (hw : GoodWord w) :
    GoodWord (shearWord w k) := by
  have hp : Cold "c43-r1-shear[lft," := by ((
                                               repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                   first
                                                       | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                       | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                       | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                       | (refine ⟨?_, ?_⟩
                                                          · decide
                                                          · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot])))))
  have ht : Cold ("," ++ toString k ++ "]") := by ((
                                                      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                          first
                                                              | with_reducible apply Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.Cold.app
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_par _
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_bit _
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_nat _
                                                              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_edge _
                                                              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.cold_ite
                                                              | (refine ⟨?_, ?_⟩
                                                                 · decide
                                                                 · simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot])))))
  exact good_append (good_append (good_txt _ hp.2) hw) (good_txt _ ht.2)

theorem paint_baseAtoms (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    paintWord (copyAtoms j mu (baseWord p b l)) =
      Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
          (Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b l) := by
  rw [baseL_word]
  exact paint_copyAtoms j mu _ (baseWord_good p b l)

theorem old_baseAtoms (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    oldWord (copyAtoms j mu (baseWord p b l)) = Tile.Construction.Passes.Lift.Lift1J.baseL p
        identityState b l := by
  rw [old_copyAtoms, baseL_word]

theorem paint_stationWord (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    paintWord (stationWord p j mu b l) =
      Tile.Construction.Passes.Lift.Lift1J.spellW
        (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘
            Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b) l := by
  induction l <;>
    simp only [stationWord, paint_shearWord, paint_txt, paint_baseAtoms,
      Tile.Construction.Passes.Lift.Lift1J.spellW, Function.comp_apply, *]

theorem old_stationWord (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    oldWord (stationWord p j mu b l) = Tile.Construction.Passes.Lift.Lift1J.spellC p identityState b
        l := by
  induction l <;>
    simp only [stationWord, old_shearWord, old_txt, old_baseAtoms,
      Tile.Construction.Passes.Lift.Lift1J.spellC, Tile.Construction.Passes.Lift.Lift1J.spellW, *]

theorem good_stationWord (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    GoodWord (stationWord p j mu b l) := by
  induction l
  case shear l k ih => exact good_shearWord _ _ ih
  case missing => exact good_txt _ (by simp [NoHot])
  all_goals exact good_copyAtoms _ _ _ (baseWord_good _ _ _)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem unpaint_station_local (p : Parity) (j : Pass) (mu : Mode)
    (b : Bool) (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    unpaint
      (Tile.Construction.Passes.Lift.Lift1J.spellW
        (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘
            Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b) l) =
      Tile.Construction.Passes.Lift.Lift1J.spellC p identityState b l := by
  rw [← SourceWord.paint_stationWord,
    unpaint_word _ (SourceWord.good_stationWord p j mu b l), SourceWord.old_stationWord]

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp TBr LoBr)

open Tile.Construction.Passes.Out.BtermLiftJ (mem_dirs)

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem StationFace_canon {p : Parity} {b : Bool} {gamma :
                                                    Tile.Construction.Passes.Lift.Lift1J.GLab}
    (h : StationFace p b gamma) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB gamma =
        true := by
  obtain ⟨en, hen, e, he⟩ := h
  exact Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p
      Tile.Construction.Passes.Lift.CopyFamily.identityState b en
    (by simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen) e gamma he

theorem StationFace_unpaint {p : Parity} (j : Pass) (mu : Mode) {b : Bool}
    {gamma : Tile.Construction.Passes.Lift.Lift1J.GLab} (h : StationFace p b gamma) :
    unpaint (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu gamma) =
        Tile.Construction.Passes.Lift.Lift1J.spellG gamma := by
  obtain ⟨en, hen, e, he⟩ := h
  change (en.t e).map (Tile.Construction.Passes.Lift.Lift1J.tag p
      Tile.Construction.Passes.Lift.CopyFamily.identityState b) =
    some gamma at he
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp he
  rw [Tile.Construction.Passes.Lift.Lift1J.spellG2_tag,
      Tile.Construction.Passes.Lift.Lift1J.spellG_tag]
  exact unpaint_station_local p j mu b l

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

theorem noR_append {xs ys : List Char} (hx : NoR xs) (hy : NoR ys) :
    NoR (xs ++ ys) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (hx c) (hy c)

theorem old_cold (s : String) (hc : NoHot s) (hr : NoR s.toList) : Old s :=
  ⟨hr, fun tail _ => unpaintChars_clean_append _ tail hc⟩

theorem old_append {s t : String} (hs : Old s) (ht : Old t) : Old (s ++ t) := by
  refine ⟨?_, ?_⟩
  · simpa only [String.toList_append] using noR_append hs.1 ht.1
  · intro tail htail
    simp only [String.toList_append, List.append_assoc]
    rw [hs.2 _ (noR_append ht.1 htail), ht.2 _ htail]

theorem old_lft1 : Old "LFT1" := by
  refine ⟨by simp [NoR], ?_⟩
  intro tail _
  simp [unpaintChars]
  exact unpaintChars_clean_append ['1'] tail (by simp)

theorem old_T : Old "T" := by
  refine ⟨by simp [NoR], ?_⟩
  intro tail htail
  change unpaintChars ('T' :: tail) = 'T' :: unpaintChars tail
  conv_lhs => unfold unpaintChars
  simp only [show ('T' : Char) ≠ 'L' by decide, if_false, if_true]
  split <;> simp_all [NoR]

theorem old_nat (n : Nat) : Old (toString n) := by
  refine old_cold _ (noHot_nat n) ?_
  intro c hc he
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hc)
  subst c
  exact (by decide : ('R' : Char).isDigit ≠ true) hd

theorem old_par (p : Parity) : Old (paritySpell p) := by
  cases p <;> exact old_cold _ (by simp [NoHot, paritySpell]) (by simp [NoR, paritySpell])

theorem old_bit (b : Bool) : Old (bitSpell b) := by
  cases b <;> exact old_cold _ (by simp [NoHot, bitSpell]) (by simp [NoR, bitSpell])

theorem old_edge (e : StoreEdge) : Old (storeEdgeSpell e) := by
  cases e <;> exact old_cold _ (by simp [NoHot, storeEdgeSpell]) (by simp [NoR, storeEdgeSpell])

theorem old_ite (c : Prop) [Decidable c] {a b : String}
    (ha : Old a) (hb : Old b) : Old (if c then a else b) := by
  split <;> assumption

theorem old_key (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
    Old (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) := by
  cases k
  · change Old ("LFT1" ++ "D")
    exact old_append old_lft1 (old_cold _ (by simp [NoHot]) (by simp [NoR]))
  · change Old ("LFT1" ++ "T")
    exact old_append old_lft1 old_T
  · exact old_cold _ (by simp [Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey, NoHot])
      (by simp [Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey, NoR])

theorem old_state (s : State) :
    Old (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q n =>
    change Old (("LFT1" ++ ".q") ++ toString n)
    exact old_append (old_append old_lft1
      (old_cold _ (by simp [NoHot]) (by simp [NoR]))) (old_nat n)
  | header =>
    change Old ("LFT1" ++ ".H")
    exact old_append old_lft1 (old_cold _ (by simp [NoHot]) (by simp [NoR]))
  | final k =>
    change Old (("LFT1" ++ ".END.") ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k)
    exact old_append (old_append old_lft1
      (old_cold _ (by simp [NoHot]) (by simp [NoR]))) (old_key k)

theorem old_fixed {s : String} (hs : Old s) : unpaint s = s := by
  have h := hs.2 [] (by simp [NoR])
  simp only [List.append_nil, unpaintChars] at h
  exact (congrArg String.ofList h).trans String.ofList_toList

theorem old_resetToken (s : State) : Old (resetTokenSpell s) := by
  unfold resetTokenSpell
  cases Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
  | none =>
    apply old_append (old_cold _ (by simp [NoHot]) (by simp [NoR]))
    exact old_state s
  | some k =>
    cases k with
    | D => exact old_key .D
    | T => exact old_key .T
    | dormantBad => exact old_key .dormantBad

attribute [local irreducible] Old

theorem old_scopedState (p : Parity) (s : State) :
    Old (Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
          first
              | with_reducible_and_instances
                  apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
              | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                  simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                    Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))

theorem old_transition (tr : Transition) : Old (transitionTuple tr) := by
  dsimp only [transitionTuple, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
          first
              | with_reducible_and_instances
                  apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
              | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                  simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                    Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))

/-- Reuse the actual common north wrapper instead of re-expanding its
literal prefix independently in each semantic NorthPort constructor. -/
theorem old_northBase (s : String) (hs : Old s) : Old (northBase s) := by
  dsimp only [northBase]
  exact old_append
    (old_append (old_cold _ (by simp [NoHot]) (by simp [NoR])) hs)
    (old_cold _ (by simp [NoHot]) (by simp [NoR]))

theorem old_north (g : NorthPort) : Old (northPortSpell g) := by
  cases g
  case bridge tr n out =>
    dsimp only [northPortSpell]
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
            first
                | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_scopedState _ _
                | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_transition _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
                      first
                          | with_reducible_and_instances
                              apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
                          | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
                          | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                              simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                                Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))))
  all_goals
    dsimp only [northPortSpell]
    apply old_northBase
    ((
        repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
            first
                | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_scopedState _ _
                | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_transition _
                | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
                      first
                          | with_reducible_and_instances
                              apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
                          | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
                          | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                              simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                                Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))))

theorem old_guide (p : Parity) (s : State) (g : GuidePort) :
    Old (guidePortSpell p s g) := by
  cases g <;> dsimp only [guidePortSpell] <;> ((
                                                  repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
                                                      first
                                                          | with_reducible_and_instances
                                                              apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
                                                          | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
                                                          | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
                                                          | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                                                              simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                                                                Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))

theorem old_reset (p : Parity) (s : State) : Old (resetStartSpell p s) := by
  dsimp only [resetStartSpell]
  ((
      repeat' (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Lift Tile.Construction.Passes.Lift.LftCopyGrammar Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Lift.CopyFamily Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Family.FOrientCore Tile.Construction.Travel.TrvComponentOrient Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling in (
          first
              | with_reducible_and_instances
                  apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
              | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
              | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
              | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                  simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                    Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))))

theorem old_shear (s : String) (n : Nat) (hs : Old s) :
    Old (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  repeat' first | exact hs | ((
                                 first
                                     | with_reducible_and_instances
                                         apply Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_append
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_state _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_par _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_bit _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_edge _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_routeKey _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_resetToken _
                                     | with_reducible exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_nat _
                                     | with_reducible apply @Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_ite
                                     | (refine Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.old_cold _ ?_ ?_ <;>
                                         simp [Tile.Construction.Passes.Lift.LftCopyGrammar.NoHot,
                                           Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.NoR])))

theorem old_base (p : Parity) (s : State) (b : Bool) (l : LL) :
    Old (Tile.Construction.Passes.Lift.Lift1J.baseL p s b l) := by
  cases l <;> dsimp only [Tile.Construction.Passes.Lift.Lift1J.baseL]
  all_goals first
    | exact old_north _
    | exact old_guide _ _ _
    | exact old_reset _ _
    | exact old_cold _ (by simp [Tile.Construction.Passes.Lift.Lift1J.baseL, NoHot])
        (by simp [Tile.Construction.Passes.Lift.Lift1J.baseL, NoR])

theorem old_station (p : Parity) (s : State) (b : Bool) (l : LL) :
    Old (Tile.Construction.Passes.Lift.Lift1J.spellC p s b l) := by
  induction l
  case shear l n ih => exact old_shear _ n ih
  case missing =>
    change Old "<missing-crossing>"
    exact old_cold _ (by simp [NoHot]) (by simp [NoR])
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.spellC,
        Tile.Construction.Passes.Lift.Lift1J.spellW]
    exact old_base p s b _

theorem unpaint_station (p : Parity) (s : State) (b : Bool) (l : LL) :
    unpaint (Tile.Construction.Passes.Lift.Lift1J.spellC p s b l) =
        Tile.Construction.Passes.Lift.Lift1J.spellC p s b l :=
  old_fixed (old_station p s b l)

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar



end

-- source: Tile.Construction.Passes.Out.BtermLiftRegistration
section

set_option autoImplicit false

open Tile.Checker.FiniteSingletonTrace in
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Lift.Lift1J.stockG

namespace Tile.Construction.Passes.Out.BtermLiftOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Delay.DepositRepairStock

namespace BtermZ10B

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end BtermZ10B

end Tile.Construction.Passes.Out.BtermLiftOwnership

namespace Tile.Construction.Passes.Out.BtermLiftContact

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (GLab LL Ent ents tag tag' relabel spellG spellC recvTile readerTileL)

open Tile.Construction.Passes.Lift.Lft1Control (initial)

open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile)

open Tile.Construction.Passes.Lift.LftCopyGrammar (unpaint StationFace RecvCopy StationFace_canon StationFace_unpaint RouteFace)

theorem initialLabel_unpaint (p : Parity) :
    unpaint (initialLabel p) = initialLabel p := by
  change unpaint (spellC p initial false (.lo false 3)) =
    spellC p initial false (.lo false 3)
  exact Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.unpaint_station
    p initial false (.lo false 3)

theorem identity_tag_ne_initial
    (p q : Parity) (b : Bool) (l : LL) :
    tag q identityState b l ≠ GLab.rdr p initial (.lo false 3) := by
  have hs : identityState ≠ initial := by decide
  cases l <;> simp [tag, tag', Tile.Construction.Passes.Lift.CopyFamily.identity_step, hs]

theorem copy_station_label_ne_initial_proof
    (p q : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (b : Bool) (gamma : GLab)
    (hg : StationFace q b gamma) :
    Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu gamma ≠ initialLabel p := by
  intro h
  have hu := congrArg unpaint h
  rw [StationFace_unpaint j mu hg, initialLabel_unpaint] at hu
  have he : gamma = GLab.rdr p initial (.lo false 3) :=
    Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
      Tile.Construction.Family.FStationCodebook.liftName
          Tile.Construction.Family.FStationCodebook.liftFinal
      _ _ (StationFace_canon hg) rfl hu
  obtain ⟨en, hen, e, hface⟩ := hg
  change (en.t e).map (tag q identityState b) = some gamma at hface
  obtain ⟨l, _, htag⟩ := Option.map_eq_some_iff.mp hface
  exact identity_tag_ne_initial p q b l (htag.trans he)

end Tile.Construction.Passes.Out.BtermLiftContact

namespace Tile.Construction.Passes.Out.BtermLiftCbp

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

end Tile.Construction.Passes.Out.BtermLiftCbp

namespace Tile.Construction.Passes.Out.BtermLiftF

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.F0TaggedCore (FGlue render)

open Tile.Construction.Passes.Out.BtermLiftContact (initialLabel initialLU)

end Tile.Construction.Passes.Out.BtermLiftF

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Family.SelectKeyedRoute (sourceFaces spell)

noncomputable section

end

end Tile.Construction.Passes.Out.BtermLiftRegistration

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

end Tile.Construction.Passes.Out.BtermLiftRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.BtermLiftContact in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (xm xp ym yp zm zp) in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamGroupA in
open Tile.Construction.Family.OwnedFamGroupB in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems) in
open Tile.Construction.Passes.Delay.DepositRepairStock in
open Tile.Construction.Prefix.DropSource in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (GLab LL Ent ents tag tag' relabel spellG spellC recvTile readerTileL) in
open Tile.Construction.Passes.Lift.Lft1Control (initial) in
open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (unpaint StationFace RecvCopy RouteFace) in
theorem solution :
    ∀ (p q : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (b : Bool) (gamma : GLab)
    (hg : StationFace q b gamma),
    Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu gamma ≠ initialLabel p :=
  @Tile.Construction.Passes.Out.BtermLiftContact.copy_station_label_ne_initial_proof
end
