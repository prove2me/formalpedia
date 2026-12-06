-- Prove2me | solution 1 for Tile.Construction.Return.KeyedFibre.extra_keyed
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:18:07.011+00:00
-- url     : https://prove2.me/submissions/3f5566c0-99c5-4a29-ae84-dc8f214d703e

import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
import Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp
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

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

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

/-- **Exactly one match.** If no match of `pat` starts in `A` or in `B`, then
`(A ++ (pat ++ B)).replace pat r = A ++ (r ++ B)`. -/
theorem replace_one (A pat B r : String) (hpat : pat ≠ "")
    (hA0 : 0 < A.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize)
    (hA : NoStartIn A pat) (hB : NoStartIn B pat) :
    (A ++ (pat ++ B)).replace pat r = A ++ (r ++ B) := by
  let s := (A ++ (pat ++ B)).toSlice
  have he : s.copy = A ++ (pat ++ B) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ B := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < A.utf8ByteSize
    exact hA0
  have hpost : finish < s.endPos := by
    change (A ++ pat).utf8ByteSize < (A ++ (pat ++ B)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ B).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (A ++ pat).toByteArray ++ B.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ B).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq hqe
    have hqi : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hqe' : q.offset.byteIdx < (A ++ pat).toByteArray.size + B.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ (pat ++ B)).utf8ByteSize := hqe
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s B _ hB _ q hqi hqe'
    intro i hi
    rw [key1, getElem?_pos ((A ++ pat).toByteArray ++ B.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos B.toByteArray i hi, ByteArray.getElem_append_right (by omega)]
    congr 2
    omega
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (A ++ (pat ++ B)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq]

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- A piece admitting no start, then a piece with no occurrence. -/
theorem noOcc_append {p q pat : String} (hp : NoStartIn p pat) (hq : NoOcc q pat) :
    NoOcc (p ++ q) pat := by
  intro i hi hlen
  simp only [String.toByteArray_append, ByteArray.size_append] at hi hlen ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hne⟩ := hq (i - p.toByteArray.size) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hik : i - p.toByteArray.size + k < q.toByteArray.size := by omega
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- **No match** (weak form of `replace_none`). -/
theorem replace_none_occ (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoOcc s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq hm
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
      have hlen' : q.offset.byteIdx + pat.toByteArray.size ≤ s.toByteArray.size := by
        simpa using hlen
      obtain ⟨k, hk, hne⟩ := hn q.offset.byteIdx (by simpa using hq') hlen'
      have h2 : s.toSlice.copy.toByteArray[q.offset.byteIdx + k]? = pat.toByteArray[k]? := by
        rw [getElem?_pos s.toSlice.copy.toByteArray _ (by omega),
          getElem?_pos pat.toByteArray _ hk, hb k hk]
      rw [String.copy_toSlice] at h2
      exact hne h2
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- The side spelling of `c43-r1-BF0 ++ T`. -/
theorem side_tail (k : Fin 4) (T : String) (hT0 : 0 < T.utf8ByteSize) (hB : NoByte 66 T)
    (hF : NoOcc T "FUP0") :
    sideSpell k ("c43-r1-BF0" ++ T) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ T) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" T _ (by decide) (by decide) hT0 (by decide +kernel)
      (noStartIn_of_noByte' 66 h0BF hbBF hB)]
  apply replace_none_occ _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noOcc_append (prefix_noFUP k.val k.isLt) hF

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := String.toList_inj.mp (by simpa using h)
  simpa using h'

@[simp] theorem toDigits_eq_iff (i j : ℕ) : Nat.toDigits 10 i = Nat.toDigits 10 j ↔ i = j :=
  ⟨toDigits_inj, fun h => h ▸ rfl⟩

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

/-- The non-launch spelling: prefix, stem, key suffix. -/
theorem spell_nonlaunch (side : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key) (a : Port) (ha : a ≠ .launch) :
    (spell side parity key a).toList =
      "c43-r1-BF".toList ++ (Nat.toDigits 10 side.val ++ (':' ::
        ((stem parity a).toList ++ ('#' :: (keyName key).toList)))) := by
  cases a <;> first | exact absurd rfl ha | simp [spell]

/-- `stemDec` decodes every non-launch stem (one goal per port and parity). -/
theorem stemDec_stem (parity : Bool) (a : Port) (ha : a ≠ .launch) :
    stemDec parity (stem parity a).toList = some a := by
  cases parity <;> rcases a with _ | _ | (_ | _) | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
    (try exact absurd rfl ha) <;>
  simp (config := {decide := true}) [stemDec, stem, parityName, phaseName, edgeDec, litDec, alt,
    cutPre, String.toList_append, toString_str, Nat.ofDigitChars_ten_toDigits]

/-- **The stems are injective on the non-launch ports.** -/
theorem stem_inj (parity : Bool) (a b : Port) (ha : a ≠ .launch) (hb : b ≠ .launch)
    (h : (stem parity a).toList = (stem parity b).toList) : a = b := by
  have hb' := stemDec_stem parity b hb
  rw [← h, stemDec_stem parity a ha] at hb'
  exact Option.some.inj hb'

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Return.KeyedReturnLinks
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem nativeSpell_zero (odd : Bool) (c : Nat) (b : Bool) (T : String)
    (h : (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[c]? = some (0, b, T)) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (c, []) = some T := by
  unfold Tile.Construction.Family.SelectSpelling.nativeSpell?
  dsimp only
  rw [h]
  rfl

/-- The key-head classes `keyId key` of the exporter's template table: arity zero, the side-`0` prefix
and the structural text (one lookup per parity and key). -/
theorem tail_template (odd : Bool) (key : Key) :
    (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[keyId key]? =
      some (0, false, "c43-r1-BF0" ++ tailText odd key) := by
  cases odd <;> cases key <;> decide +kernel

/-- The side-free string facts of the text: nonempty, no `B`, no `FUP0` inside. -/
theorem tailText_ok (odd : Bool) (key : Key) :
    0 < (tailText odd key).utf8ByteSize ∧
      Tile.Construction.Select.StoreSpelling.NoByte 66 (tailText odd key) ∧
      Tile.Construction.Select.SpellInj.NoOcc (tailText odd key) "FUP0" := by
  cases odd <;> cases key <;> decide +kernel

/-- **The key heads' `+z` labels** are the keyed returns' spelled `tailEdge 0`. -/
theorem spell_head (side : Fin 4) (odd : Bool) (key : Key) :
    Tile.Construction.Family.SelectSpelling.spell side (odd, (keyId key, [])) =
      Tile.Construction.Family.SelectKeyedRoute.spell side odd key (.tailEdge 0) := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨h0, hB, hF⟩ := tailText_ok odd key
  change Tile.Construction.Family.SelectSpelling.sideSpell side
    ((Tile.Construction.Family.SelectSpelling.nativeSpell? odd (keyId key, [])).getD _) = _
  rw [nativeSpell_zero odd (keyId key) false _ (tail_template odd key), Option.getD_some,
    Tile.Construction.Select.SpellInj.side_tail side _ h0 hB hF]
  unfold Tile.Construction.Family.SelectKeyedRoute.spell
  simp only [htoString]
  rw [← show ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" by decide]
  unfold tailText
  repeat rw [String.append_assoc]

end Spell

end Tile.Construction.Return.KeyedReturnLinks



end

-- source: Tile.Construction.Return.KeyedFibre
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedFibre

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role spell launchSpell stem keyName parityName phaseName)

theorem stem_head (parity : Bool) (a : Port) (ha : a ≠ .launch) :
    ∃ h ∈ stemHeads, h <+: (stem parity a).toList := by
  cases a with
  | launch => exact absurd rfl ha
  | tailEdge i => exact ⟨"edge[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | tailFork => exact ⟨"reset-tail-fork[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | resetLower ph => exact ⟨"reset-lower[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | lowerEdge ph i => exact ⟨"edge[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | resetWestIn => exact ⟨"reset-west-in[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | westEdge i => exact ⟨"edge[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | resetArrive => exact ⟨"reset-arrive[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | resetUpper => exact ⟨"reset-upper[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩
  | headEdge i => exact ⟨"edge[".toList, by simp [stemHeads], by
      simp [stem, String.toList_append]⟩

theorem bfk_eq (k : Fin 4) : "c43-r1-BF".toList ++ Nat.toDigits 10 k.val = bfk k := by
  fin_cases k <;> decide

/-- A non-launch keyed spelling is `c43-r1-BF<k>:` followed by its stem and key. -/
theorem nonlaunch_list (k : Fin 4) (parity : Bool) (key : Key) (a : Port) (ha : a ≠ .launch) :
    (spell k parity key a).toList =
      bfk k ++ (':' :: ((stem parity a).toList ++ ('#' :: (keyName key).toList))) := by
  rw [Tile.Construction.Passes.Delay.SpellFaithful2.spell_nonlaunch k parity key a
      ha, ← List.append_assoc, bfk_eq]

theorem head_of_stemHead {h s : List Char} (hh : h ∈ stemHeads) (hp : h <+: s) :
    s.head? = some 'e' ∨ s.head? = some 'r' := by
  obtain ⟨u, rfl⟩ := hp
  simp only [stemHeads, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The character after `c43-r1-BF<k>:` of a non-launch keyed spelling is `e` or `r`. -/
theorem nonlaunch_char11 (k : Fin 4) (parity : Bool) (key : Key) (a : Port) (ha : a ≠ .launch)
    (rest : List Char) :
    ((spell k parity key a).toList ++ rest)[11]? = some 'e' ∨
      ((spell k parity key a).toList ++ rest)[11]? = some 'r' := by
  rw [nonlaunch_list k parity key a ha]
  obtain ⟨h, hh, hp⟩ := stem_head parity a ha
  have hs := head_of_stemHead hh (hp.trans (List.prefix_append _ (('#' :: (keyName key).toList))))
  cases hst : (stem parity a).toList with
  | nil => rw [hst] at hs; simp at hs
  | cons c cs =>
    rw [hst] at hs
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hs
    fin_cases k <;> simp [bfk, hs]

/-- No keyed launch spells like a non-launch keyed port. -/
theorem launch_ne_nonlaunch (k : Fin 4) (p p' : Bool) (κ κ' : Key) (b : Port) (hb : b ≠ .launch) :
    launchSpell k p κ ≠ spell k p' κ' b := by
  intro h
  have h11 := nonlaunch_char11 k p' κ' b hb []
  have h7 : (spell k p' κ' b).toList[7]? = some 'B' := by
    rw [nonlaunch_list k p' κ' b hb]; fin_cases k <;> rfl
  rw [List.append_nil, ← h] at h11
  rw [← h] at h7
  revert h11 h7
  fin_cases k <;> cases p <;> cases κ <;> decide +kernel

/-- The key names end in four distinct characters. -/
theorem keyName_last (κ κ' : Key) (X Y : List Char)
    (h : X ++ ('#' :: (keyName κ).toList) = Y ++ ('#' :: (keyName κ').toList)) :
    κ = κ' ∧ X = Y := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons] at hr
  have hk : κ = κ' := by
    have hh := congrArg List.head? hr
    cases κ <;> cases κ' <;> simp [keyName] at hh ⊢
  subst hk
  exact ⟨rfl, List.append_cancel_right h⟩

/-- Stems determine parity and port. -/
theorem stem_full_inj (p p' : Bool) (a b : Port) (ha : a ≠ .launch) (hb : b ≠ .launch)
    (h : (stem p a).toList = (stem p' b).toList) : p = p' ∧ a = b := by
  cases p <;> cases p'
  · exact ⟨rfl, Tile.Construction.Passes.Delay.SpellFaithful2.stem_inj false a b ha hb h⟩
  · exfalso
    rcases a with _ | _ | (_ | _) | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
    rcases b with _ | _ | (_ | _) | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
    first
    | exact absurd rfl ha
    | exact absurd rfl hb
    | simp [stem, parityName, phaseName] at h
  · exfalso
    rcases a with _ | _ | (_ | _) | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
    rcases b with _ | _ | (_ | _) | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
    first
    | exact absurd rfl ha
    | exact absurd rfl hb
    | simp [stem, parityName, phaseName] at h
  · exact ⟨rfl, Tile.Construction.Passes.Delay.SpellFaithful2.stem_inj true a b ha hb h⟩

/-- **Keyed spelling is injective on non-launch ports**, jointly in parity, key and port. -/
theorem keyed_inj (k : Fin 4) (p p' : Bool) (κ κ' : Key) (a b : Port) (hb : b ≠ .launch)
    (h : spell k p κ a = spell k p' κ' b) : a = b ∧ p = p' ∧ κ = κ' := by
  have ha : a ≠ .launch := by
    rintro rfl
    exact launch_ne_nonlaunch k p p' κ κ' b hb h
  have hl := congrArg String.toList h
  rw [nonlaunch_list k p κ a ha, nonlaunch_list k p' κ' b hb] at hl
  simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at hl
  obtain ⟨hk, hs⟩ := keyName_last κ κ' _ _ hl
  obtain ⟨hp, hab⟩ := stem_full_inj p p' a b ha hb hs
  exact ⟨hab, hp, hk⟩

section Station

open Tile.Construction.Family.SelectSpelling (nativeSpell? evenTemplates oddTemplates keyNames stationNames evenPrivate oddPrivate)

open Tile.Construction.Select.Select

theorem key_of_lt4 (c : ℕ) (hc : c < 4) : ∃ κ : Key,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId κ = c := by
  interval_cases c
  exacts [⟨.align, rfl⟩, ⟨.fup, rfl⟩, ⟨.pace, rfl⟩, ⟨.bterm, rfl⟩]

/-- A key-head class `< 4` with no value spells the keyed `tailEdge 0`. -/
theorem head_class_keyed (k : Fin 4) (b : Bool) (c : ℕ) (hc : c < 4) (p : Bool) (κ : Key)
    (a : Port) (ha : a ≠ .launch) (h : Tile.Construction.Family.SelectSpelling.spell k
        (b, (c, [])) = spell k p κ a) :
    a = .tailEdge 0 := by
  obtain ⟨κ', rfl⟩ := key_of_lt4 c hc
  rw [Tile.Construction.Return.KeyedReturnLinks.spell_head] at h
  exact (keyed_inj k b p κ' κ _ a ha h).1.symm

end Station

section Fibre

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Extras of either parity: only the `+z` face of a key head, port `tailEdge 0`. -/
theorem extra_keyed_proof (k : Fin 4) (b : Bool) (R : ℕ) (q : Direction 3) (l : Label)
    (hok : extraFace R q (some l) = true)
    (hR : ∀ w, w < 4 → ∀ p κ a, a ≠ .launch →
      Tile.Construction.Family.SelectSpelling.spell k (b, (R, [w])) ≠ spell k p κ a)
    (p : Bool) (κ : Key) (a : Port) (ha : a ≠ .launch)
    (h : Tile.Construction.Family.SelectSpelling.spell k (b, l) = spell k p κ a) :
    a = .tailEdge 0 ∧ q = Tile.Construction.Family.SelectKeyedRoute.zp := by
  obtain ⟨c, vals⟩ := l
  simp only [extraFace, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hq, rfl⟩, hv⟩ | ⟨⟨hq, hc⟩, hv⟩
  · exfalso
    rcases vals with _ | ⟨w, _ | ⟨_, _⟩⟩
    · simp at hv
    · simp only [decide_eq_true_eq] at hv
      exact hR w hv p κ a ha h
    · simp at hv
  · have hv' : vals = [] := List.isEmpty_iff.mp hv
    subst hv'
    exact ⟨head_class_keyed k b c hc p κ a ha h, hq⟩

end Fibre

end Tile.Construction.Return.KeyedFibre



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.KeyedFibre in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role spell launchSpell stem keyName parityName phaseName) in
open Tile.Construction.Family.SelectSpelling (nativeSpell? evenTemplates oddTemplates keyNames stationNames evenPrivate oddPrivate) in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select in
open Tile.Checker.FiniteSingletonTrace (PhysicalTile) in
theorem solution :
    ∀ (k : Fin 4) (b : Bool) (R : ℕ) (q : Direction 3) (l : Label)
    (hok : extraFace R q (some l) = true)
    (hR : ∀ w, w < 4 → ∀ p κ a, a ≠ .launch →
      Tile.Construction.Family.SelectSpelling.spell k (b, (R, [w])) ≠ spell k p κ a)
    (p : Bool) (κ : Key) (a : Port) (ha : a ≠ .launch)
    (h : Tile.Construction.Family.SelectSpelling.spell k (b, l) = spell k p κ a),
    a = .tailEdge 0 ∧ q = Tile.Construction.Family.SelectKeyedRoute.zp :=
  @Tile.Construction.Return.KeyedFibre.extra_keyed_proof
end
