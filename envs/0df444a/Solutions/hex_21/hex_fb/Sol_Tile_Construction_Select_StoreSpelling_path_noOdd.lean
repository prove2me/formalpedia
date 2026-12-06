-- Prove2me | solution 1 for Tile.Construction.Select.StoreSpelling.path_noOdd
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:09:22.439415+00:00
-- url     : https://prove2.me/submissions/0ceaaca2-542f-416d-bae9-640c17892790

import Definitions.hex_94.hex_3f.Def_Tile_Construction_Labels_LabelOwnershipR1Gates_grp
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Char.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Prelude
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Computability.Primrec.List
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

-- source: Tile.Construction.Prefix.EvenCodebookAscii
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ECodebook

open Tile.Checker.IndexTree

theorem utf8Encode_data_toList (l : List Char) :
    l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
  rw [List.utf8Encode, List.data_toByteArray, List.toList_toArray]

/-- **Transfer.** A successful ASCII decode of the UTF-8 bytes of `l` returns `l`. -/
theorem asciiDecode_flatMap :
    ∀ (l cs : List Char), asciiDecode (l.flatMap String.utf8EncodeChar) = some cs → l = cs
  | [], cs, h => by
      simp only [List.flatMap_nil, asciiDecode, Option.some.injEq] at h
      exact h
  | c :: l, cs, h => by
      rw [List.flatMap_cons] at h
      unfold String.utf8EncodeChar at h
      dsimp only at h
      split_ifs at h with h1 h2 h3
      · simp only [List.cons_append, List.nil_append, asciiDecode] at h
        have hlt : (UInt8.ofNat c.val.toNat).toNat < 128 := by
          rw [UInt8.toNat_ofNat']
          omega
        rw [if_pos hlt] at h
        obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [asciiDecode_flatMap l cs' hcs']
        have hn : (UInt8.ofNat c.val.toNat).toNat = c.toNat := by
          rw [UInt8.toNat_ofNat', Char.toNat_val]
          rw [← Char.toNat_val]
          omega
        rw [hn, Char.ofNat_toNat]
      all_goals
        simp only [List.cons_append, asciiDecode] at h
        rw [if_neg (by rw [UInt8.toNat_ofNat']; omega)] at h
        cases h

theorem asciiDecode_toList (s : String) (cs : List Char)
    (h : asciiDecode s.toByteArray.data.toList = some cs) : s.toList = cs := by
  rw [← String.utf8Encode_toList, utf8Encode_data_toList] at h
  exact asciiDecode_flatMap _ _ h

end Tile.Construction.Prefix.Q6ECodebook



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

/-- **No match.** -/
theorem replace_none (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoStartIn s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      apply noMatch_of_noStartIn pat hpat s.toSlice s 0 hn _ q (Nat.zero_le _)
        (by simp only [String.size_toByteArray]; omega)
      intro i hi
      rw [String.copy_toSlice, Nat.zero_add]
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- Kept prefix of a search (the kept-prefix part of the `Tile.Construction.Return.RetReplacePrefix`
argument). -/
theorem keep_from (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    ∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact ⟨"", by simp [output]⟩
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    exact ⟨r ++ output r xs, by simp [output, chunk]⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨tail, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨tail, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      refine ⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab),
        ← String.append_assoc, slice_concat]

/-- A search with no match in `[pos, bound)` and a match `[bound, finish)` renders the slice
`[pos, bound)`, then the replacement, then the rendering of a valid search from `finish`. -/
theorem output_hit (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound finish : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q)
    (hm : IsLongestMatchAt pat bound finish) :
    ∃ ys, IsValidSearchFrom pat finish ys ∧
      output r xs = (s.slice pos bound hb).copy ++ (r ++ output r ys) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    exact False.elim ((Std.not_lt_of_ge finish.le_endPos) hm.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    have hbf : b = finish := hab.eq hm
    subst hbf
    refine ⟨xs, hv, ?_⟩
    simp [output, chunk]
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨ys, hys, ht⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨ys, hys, ?_⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
      rw [ht, hsplit, ← String.append_assoc, slice_concat]
    · have hlt : bound < b := by grind
      exact False.elim (hnom bound hb hlt hm.matchesAt)

/-- **Prefix kept.** No match starts in `p`, so every replacement keeps `p`. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
    rw [he, String.toByteArray_append]
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < p.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s p 0 hn _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key, Nat.zero_add,
      getElem?_pos (p.toByteArray ++ tail.toByteArray) i (by rw [ByteArray.size_append]; omega),
      getElem?_pos p.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨rest, hr⟩ := keep_from pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Hit, then prefix kept.** No match starts in `A`; `pat` follows; no match starts in `Q`.
The rendering is `A`, the replacement, then `Q` and an unknown remainder. -/
theorem replace_hit_keep (A pat Q T r : String) (hpat : pat ≠ "")
    (hA : NoStartIn A pat) (hQ : NoStartIn Q pat) :
    ∃ T', (A ++ (pat ++ (Q ++ T))).replace pat r = A ++ (r ++ (Q ++ T')) := by
  let s := (A ++ (pat ++ (Q ++ T))).toSlice
  have he : s.copy = A ++ (pat ++ (Q ++ T)) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ (Q ++ T) := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have he'' : s.copy = ((A ++ pat) ++ Q) ++ T := he'.trans (String.append_assoc ..).symm
  let bound2 := Slice.Pos.ofEqAppend he''
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hfb : finish ≤ bound2 := by
    change (A ++ pat).utf8ByteSize ≤ (A ++ pat ++ Q).utf8ByteSize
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
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = ((A ++ pat) ++ Q).toByteArray ++ T.toByteArray := by
    rw [he'', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ (Q ++ T)).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < bound2 → ¬ MatchesAt pat q := by
    intro q hq hq2
    have hlo : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hhi : q.offset.byteIdx < (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ pat ++ Q).utf8ByteSize := hq2
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s Q _ hQ _ q hlo hhi
    intro i hi
    have hsz : ((A ++ pat) ++ Q).toByteArray.size =
        (A ++ pat).toByteArray.size + Q.toByteArray.size := by
      simp [String.toByteArray_append, ByteArray.size_append]
    rw [key1, getElem?_pos (((A ++ pat) ++ Q).toByteArray ++ T.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos Q.toByteArray i hi, ByteArray.getElem_append_left (by omega)]
    simp only [String.toByteArray_append]
    rw [ByteArray.getElem_append_right (by simp)]
    congr 2
    simp
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨ys, hys, hout⟩ := output_hit pat r hpat s s.startPos bound finish _ hv
    (Slice.Pos.startPos_le _) hno1 hm
  obtain ⟨T', hT'⟩ := keep_from pat r hpat s finish bound2 ys hys hfb hno2
  refine ⟨T', ?_⟩
  have hQ' : (s.slice finish bound2 hfb).copy = Q := by
    have hh := slice_concat s s.startPos finish bound2 (Slice.Pos.startPos_le _) hfb
    rw [Slice.slice_startPos, Slice.slice_startPos,
      (Slice.Pos.splits_ofEqAppend he'').copy_sliceTo_eq,
      (Slice.Pos.splits_ofEqAppend he').copy_sliceTo_eq] at hh
    exact (String.append_right_inj (A ++ pat)).mp hh
  rw [replace_of_certificate _ pat r hpat _ hv, hout, hT', hQ', Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StoreSpellingGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

/-- A string whose character list has `pre` as a prefix begins with `pre`. -/
theorem prefix_of_isPrefixOf {s : String} {cs pre : List Char} (ht : s.toList = cs)
    (h : pre.isPrefixOf cs = true) : ∃ R, s = String.ofList pre ++ R := by
  obtain ⟨R, hR⟩ := List.isPrefixOf_iff_prefix.mp h
  refine ⟨String.ofList R, ?_⟩
  apply String.toList_injective
  rw [ht, ← hR]
  simp [String.toList_append]

end Tile.Construction.Select.StoreSpelling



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

/-- A station name carries no `{`, `B` or `F` byte. -/
theorem stateText_noByte (s : StateName) :
    NoByte 123 s.text ∧ NoByte 66 s.text ∧ NoByte 70 s.text := by
  cases s with
  | q n =>
    exact ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
      NoByte.append (by decide) (noByte_toString 66 (by decide) n),
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)⟩
  | sel | al | pa | out => exact ⟨by decide, by decide, by decide⟩

/-- `Tile.Construction.Passes.Delay.SpellingFields.nat_separator_absent`, for the comma. -/
theorem comma_not_mem_toString (n : Nat) : ',' ∉ (toString n).toList := by
  intro hm
  have hd : (',').isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  exact absurd hd (by decide)

/-- A station name has no comma
(`Tile.Construction.Native.CommonSelectSourceDecoder.StateName.comma_free`). -/
theorem stateText_comma (s : StateName) : ',' ∉ s.text.toList := by
  cases s with
  | q n =>
    simpa [StateName.text, String.toList_append] using comma_not_mem_toString n
  | sel | al | pa | out => decide

/-- `Tile.Construction.Passes.Delay.SpellingFields.list_separator_inj`, for characters. -/
theorem sep_inj (sep : Char) :
    ∀ (a b c d : List Char), sep ∉ a → sep ∉ c → a ++ sep :: b = c ++ sep :: d →
      a = c ∧ b = d
  | [], b, [], d, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _, x :: xs, _, _, hc, h => by
      have he : sep = x := (List.cons.inj h).1
      exact False.elim (hc (by simp [he]))
  | x :: xs, _, [], _, ha, _, h => by
      have he : x = sep := (List.cons.inj h).1
      exact False.elim (ha (by simp [he]))
  | x :: xs, b, y :: ys, d, ha, hc, h => by
      obtain ⟨hxy, htail⟩ := List.cons.inj h
      obtain ⟨hp, hs⟩ := sep_inj sep xs b ys d (fun hm => ha (List.mem_cons_of_mem x hm))
        (fun hm => hc (List.mem_cons_of_mem y hm)) htail
      exact ⟨by rw [hxy, hp], hs⟩

/-- Two lists with prefix-incomparable heads are different. -/
theorem prefix_contra {a b c d : List Char} (h : a ++ b = c ++ d) (h1 : ¬ a <+: c)
    (h2 : ¬ c <+: a) : False := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hc, -⟩ | ⟨c', ha, -⟩
  · exact h1 ⟨a', hc.symm⟩
  · exact h2 ⟨c', ha.symm⟩

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem noStartIn_append' {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoStartIn p pat) (hq : NoByte b q) :
    NoStartIn (p ++ q) pat :=
  noStartIn_append h0 hp (hb ▸ hq)

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide

theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide

theorem h0P0 : 0 < "{0}".toByteArray.size := by decide

theorem hbP0 : "{0}".toByteArray[0]'h0P0 = 123 := by decide

theorem h0P1 : 0 < "{1}".toByteArray.size := by decide

theorem hbP1 : "{1}".toByteArray[0]'h0P1 = 123 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

/-- A prefix with no start of `BF0` or `FUP0` is kept. -/
theorem side_keep (d : Fin 4) (P R : String) (hB : NoStartIn P "BF0")
    (hF : NoStartIn P "FUP0") : ∃ R', sideSpell d (P ++ R) = P ++ R' := by
  unfold sideSpell
  obtain ⟨R1, h1⟩ := replace_keep P R "BF0" ("BF" ++ toString d.val) (by decide) hB
  rw [h1]
  exact replace_keep P R1 "FUP0" _ (by decide) hF

/-- `c43-r1-BF0` and a head `Q` without `B`, `F`: the side changes and the head is kept. -/
theorem side_bf (d : Fin 4) (Q R : String) (hB : NoByte 66 Q) (hF : NoByte 70 Q) :
    ∃ R', sideSpell d ("c43-r1-BF0" ++ Q ++ R) =
      "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold sideSpell
  have e : "c43-r1-BF0" ++ Q ++ R = "c43-r1-" ++ ("BF0" ++ (Q ++ R)) := by
    rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide]
    simp only [String.append_assoc]
  rw [e]
  obtain ⟨T1, h1⟩ := replace_hit_keep "c43-r1-" "BF0" Q R ("BF" ++ toString d.val) (by decide)
    (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF hB)
  rw [h1]
  have e2 : "c43-r1-" ++ (("BF" ++ toString d.val) ++ (Q ++ T1)) =
      ("c43-r1-" ++ ("BF" ++ toString d.val) ++ Q) ++ T1 := by
    simp only [String.append_assoc]
  rw [e2]
  exact replace_keep _ T1 "FUP0" _ (by decide)
    (noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) hF)

/-- `c43-r1-FUP0`: the side changes, keeping `c43-r1-F`. -/
theorem side_fup (d : Fin 4) (R : String) :
    ∃ R', sideSpell d ("c43-r1-FUP0" ++ R) = "c43-r1-F" ++ R' := by
  unfold sideSpell
  obtain ⟨R1, h1⟩ := replace_keep "c43-r1-FUP0" R "BF0" ("BF" ++ toString d.val) (by decide)
    (by decide +kernel)
  rw [h1]
  have e : "c43-r1-FUP0" ++ R1 = "c43-r1-" ++ ("FUP0" ++ ("" ++ R1)) := by
    rw [show ("c43-r1-FUP0" : String) = "c43-r1-" ++ "FUP0" by decide]
    simp only [String.append_assoc, String.empty_append]
  rw [e]
  obtain ⟨T1, h2⟩ := replace_hit_keep "c43-r1-" "FUP0" "" R1 ("FUP" ++ toString d.val)
    (by decide) (by decide +kernel) (by decide +kernel)
  rw [h2]
  refine ⟨"UP" ++ toString d.val ++ T1, ?_⟩
  rw [show ("c43-r1-F" : String) = "c43-r1-" ++ "F" by decide,
    show ("FUP" : String) = "F" ++ "UP" by decide]
  simp only [String.append_assoc, String.empty_append]

theorem NoB.append {x y : String} (hx : NoB x) (hy : NoB y) : NoB (x ++ y) :=
  ⟨NoByte.append hx.1 hy.1, NoByte.append hx.2.1 hy.2.1, NoByte.append hx.2.2 hy.2.2⟩

/-- What `nativeSpell?` can return. -/
theorem nativeSpell_some (odd : Bool) (l : Label) (v : String) (h : nativeSpell? odd l = some v) :
    (∃ (ar : Nat) (km : Bool) (t : String),
      (if odd then oddTemplates else evenTemplates)[l.1]? = some (ar, km, t) ∧
      ((ar = 0 ∧ v = t) ∨ (ar = 1 ∧ ∃ x : String, v = t.replace "{0}" x) ∨
        (ar = 2 ∧ ∃ x y : String, (km = false → x ∈ stationNames ∧ y ∈ stationNames) ∧
          v = (t.replace "{0}" x).replace "{1}" y))) ∨
    (∃ j : Nat, (if odd then oddPrivate else evenPrivate)[j]? = some v) := by
  unfold nativeSpell? at h
  generalize (if odd then oddTemplates else evenTemplates) = T at h ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P at h ⊢
  dsimp only at h
  split at h
  · rename_i ar km t ht
    left
    refine ⟨ar, km, t, ht, ?_⟩
    split at h
    · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, -, hx⟩ := h
      exact Or.inr (Or.inl ⟨rfl, x, (Option.some.inj hx).symm⟩)
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, hv⟩ := h
      refine Or.inr (Or.inr ⟨rfl, x, y, fun hk => ?_, (Option.some.inj hv).symm⟩)
      subst hk
      simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
      exact ⟨Array.mem_of_getElem? hx, Array.mem_of_getElem? hy⟩
    · cases h
  · right
    split at h
    · exact ⟨_, h⟩
    · cases h

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellHead
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

/-- `nativeSpell?` at a template class returns one of its three substitution forms. -/
theorem nativeSpell_of_template (odd : Bool) (l : Label) (e : Nat × Bool × String) (v : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some e)
    (h : nativeSpell? odd l = some v) :
    v = e.2.2 ∨ (∃ x : String, v = e.2.2.replace "{0}" x) ∨
      ∃ x y : String, v = (e.2.2.replace "{0}" x).replace "{1}" y := by
  unfold nativeSpell? at h
  generalize (if odd then oddTemplates else evenTemplates) = T at h ht
  generalize (if odd then oddPrivate else evenPrivate) = P at h
  dsimp only at h
  rw [ht] at h
  obtain ⟨ar, km, t⟩ := e
  dsimp only at h ⊢
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, hx⟩ := h
    exact Or.inr (Or.inl ⟨x, (Option.some.inj hx).symm⟩)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, hv⟩ := h
    exact Or.inr (Or.inr ⟨x, y, (Option.some.inj hv).symm⟩)
  · cases h

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StockSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions)

/-- `spell_head` when `nativeSpell?` succeeds. -/
theorem spell_head_some (odd : Bool) (d : Fin 4) (l : Label) (Q R : String) (ar : Nat)
    (km : Bool) (ht : (if odd then oddTemplates else evenTemplates)[l.1]? =
      some (ar, km, "c43-r1-BF0" ++ Q ++ R))
    (hQ : NoB Q) (v : String) (hv : nativeSpell? odd l = some v) :
    ∃ R', spell d (odd, l) = "c43-r1-" ++ ("BF" ++ toString d.val) ++ Q ++ R' := by
  unfold spell
  rw [hv, Option.getD_some]
  have hn : NoByte 123 ("c43-r1-BF0" ++ Q) := NoByte.append (by decide) hQ.1
  have n0 := noStartIn_of_noByte' 123 h0P0 hbP0 hn
  have n1 := noStartIn_of_noByte' 123 h0P1 hbP1 hn
  have hkeep : ∃ R1, v = "c43-r1-BF0" ++ Q ++ R1 := by
    rcases nativeSpell_of_template odd l _ v ht hv with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · exact ⟨R, rfl⟩
    · exact replace_keep _ R "{0}" x (by decide) n0
    · obtain ⟨R1, h1⟩ := replace_keep _ R "{0}" x (by decide) n0
      rw [h1]
      exact replace_keep _ R1 "{1}" y (by decide) n1
  obtain ⟨R1, rfl⟩ := hkeep
  exact side_bf d Q R1 hQ.2.1 hQ.2.2

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.OddSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions)

theorem tmplHeads5 : tmplHeadsOK true heads5 = true := by decide +kernel

theorem privHeads5 : privHeadsOK true heads5 exc5 = true := by decide +kernel

theorem heads5_noB : ∀ h ∈ heads5, NoB (String.ofList h) := by decide +kernel

theorem headListOK_spec {s : String} {cs : List Char} {heads : List (List Char)}
    (ht : s.toList = cs) (h : headListOK heads cs = true) :
    ∃ hd ∈ heads, ∃ R, s = "c43-r1-BF0" ++ String.ofList hd ++ R := by
  obtain ⟨hd, hm, hp⟩ := List.any_eq_true.mp h
  obtain ⟨R, hR⟩ := List.isPrefixOf_iff_prefix.mp hp
  refine ⟨hd, hm, String.ofList R, ?_⟩
  apply String.toList_injective
  rw [ht, ← hR]
  simp [String.toList_append, bf0Chars]

/-- **A valid spelling** begins `c43-r1-BF<d>` and a listed head, or `c43-r1-F`, or `c43-r1-n`,
or is the side spelling of an exception. -/
theorem spell_cases (odd : Bool) (heads : List (List Char)) (exc : List String)
    (htm : tmplHeadsOK odd heads = true) (hpr : privHeadsOK odd heads exc = true)
    (hn : ∀ h ∈ heads, NoB (String.ofList h)) (d : Fin 4) (l : Label) (v : String)
    (hv : nativeSpell? odd l = some v) :
    (∃ h ∈ heads, ∃ R', spell d (odd, l) =
        "c43-r1-" ++ ("BF" ++ toString d.val) ++ String.ofList h ++ R') ∨
      (∃ R, spell d (odd, l) = "c43-r1-F" ++ R) ∨ (∃ R, spell d (odd, l) = "c43-r1-n" ++ R) ∨
      (v ∈ exc ∧ spell d (odd, l) = sideSpell d v) := by
  have hsp : spell d (odd, l) = sideSpell d v := by
    unfold spell
    rw [hv, Option.getD_some]
  rcases nativeSpell_some odd l v hv with ⟨ar, km, t, htm', -⟩ | ⟨j, hj⟩
  · left
    unfold tmplHeadsOK at htm
    have hmem : (ar, km, t) ∈ (if odd then oddTemplates else evenTemplates).toList :=
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? htm')
    have h1 := List.all_eq_true.mp htm _ hmem
    dsimp only at h1
    split at h1
    · cases h1
    · rename_i cs hcs
      obtain ⟨hd, hm, R, hR⟩ := headListOK_spec (asciiDecode_toList t cs hcs) h1
      subst hR
      exact ⟨hd, hm, spell_head_some odd d l _ R ar km htm' (hn hd hm) v hv⟩
  · unfold privHeadsOK at hpr
    have hmem : v ∈ (if odd then oddPrivate else evenPrivate).toList :=
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj)
    have h1 := List.all_eq_true.mp hpr _ hmem
    rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
    · exact Or.inr (Or.inr (Or.inr ⟨of_decide_eq_true h2, hsp⟩))
    · split at h2
      · cases h2
      · rename_i cs hcs
        have ht := asciiDecode_toList v cs hcs
        rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
        · rcases Bool.or_eq_true_iff.mp h3 with h4 | h4
          · left
            obtain ⟨hd, hm, R, rfl⟩ := headListOK_spec ht h4
            rw [hsp]
            exact ⟨hd, hm, side_bf d _ R (hn hd hm).2.1 (hn hd hm).2.2⟩
          · right; left
            obtain ⟨R, hR⟩ := prefix_of_isPrefixOf ht h4
            rw [hsp, hR]
            exact side_fup d R
        · right; right; left
          obtain ⟨R, hR⟩ := prefix_of_isPrefixOf ht h3
          rw [hsp, hR]
          exact side_keep d _ R (by decide +kernel) (by decide +kernel)

/-- **A valid odd spelling separated by its heads** from an even spelling with head `P` is an
exception. -/
theorem sep_or_exc (odd : Bool) (heads : List (List Char)) (exc : List String)
    (htm : tmplHeadsOK odd heads = true) (hpr : privHeadsOK odd heads exc = true)
    (hn : ∀ h ∈ heads, NoB (String.ofList h))
    (P : String) (hP : ∀ h ∈ heads, ¬ h <+: P.toList ∧ ¬ P.toList <+: h)
    (d : Fin 4) (l : Label) (v : String) (hv : nativeSpell? odd l = some v) (X : String)
    (h : spell d (odd, l) = "c43-r1-" ++ ("BF" ++ toString d.val) ++ P ++ X) :
    v ∈ exc ∧ spell d (odd, l) = sideSpell d v := by
  have hhead : (("c43-r1-" : String) ++ ("BF" ++ toString d.val) ++ P ++ X).toList =
      ['c', '4', '3', '-', 'r', '1', '-', 'B'] ++ ('F' :: ((toString d.val).toList ++
        (P.toList ++ X.toList))) := by
    simp [String.toList_append]
  rcases spell_cases odd heads exc htm hpr hn d l v hv with
    ⟨hd, hm, R', hR'⟩ | ⟨R, hR⟩ | ⟨R, hR⟩ | hex
  · exfalso
    have hl := congrArg String.toList (hR'.symm.trans h)
    simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
    obtain ⟨h1, h2⟩ := hP hd hm
    exact prefix_contra (List.append_cancel_left (List.append_cancel_left
      (List.append_cancel_left hl))) h1 h2
  · exfalso
    have hl := congrArg String.toList (hR.symm.trans h)
    rw [hhead, String.toList_append] at hl
    exact prefix_contra hl (by decide) (by decide)
  · exfalso
    have hl := congrArg String.toList (hR.symm.trans h)
    rw [hhead, String.toList_append] at hl
    exact prefix_contra hl (by decide) (by decide)
  · exact hex

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem stationName_noB (n : Nat) (h : n < stationNames.size) : NoB (stationNames[n]'h) := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_noByte _

/-- The side spelling of `c43-r1-BF0` + `P` + `y` (no `B`, `F` in `P`, `y`). -/
theorem side_exact (d : Fin 4) (P y : String) (hP : NoB P) (hy : NoB y)
    (hP0 : 0 < P.utf8ByteSize) :
    sideSpell d ("c43-r1-BF0" ++ (P ++ y)) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ y)) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" _ _ (by decide) (by decide) (pos_append_left _ hP0)
      (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF (hP.append hy).2.1)]
  apply replace_none _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) (hP.append hy).2.2

/-- The side spelling of an arity-one template `c43-r1-BF0` + `P` + `{0}` + `B` at `x`. -/
theorem spell_one_exact (d : Fin 4) (P B x : String) (hP : NoB P) (hB : NoB B) (hx : NoB x)
    (hP0 : 0 < P.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize) :
    sideSpell d ((("c43-r1-BF0" ++ P) ++ ("{0}" ++ B)).replace "{0}" x) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ (x ++ B))) := by
  rw [replace_one _ "{0}" B x (by decide) (pos_append_left _ (by decide)) hB0
    (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP.1))
    (noStartIn_of_noByte' 123 h0P0 hbP0 hB.1), String.append_assoc]
  exact side_exact d P (x ++ B) hP (hx.append hB) hP0

theorem P5_noB : NoB P5 := by decide

theorem sep5 : ∀ h ∈ heads5, ¬ h <+: P5.toList ∧ ¬ P5.toList <+: h := by decide +kernel

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.GateKinds
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Checker.FiniteSingletonTrace (directions)

theorem stationName_comma (n : Nat) (h : n < stationNames.size) :
    ',' ∉ (stationNames[n]'h).toList := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_comma _

/-- `nativeSpell_one_inv` with station names. -/
theorem nativeSpell_one_inv_station (odd : Bool) (l : Label) (t : String) (v : String)
    (ht : (if odd then oddTemplates else evenTemplates)[l.1]? = some (1, false, t))
    (hv : nativeSpell? odd l = some v) :
    ∃ (a : Nat) (ha : a < stationNames.size), l.2 = [a] ∧
      v = t.replace "{0}" (stationNames[a]'ha) := by
  unfold nativeSpell? at hv
  generalize (if odd then oddTemplates else evenTemplates) = T at ht hv
  generalize (if odd then oddPrivate else evenPrivate) = P at hv
  dsimp only at hv
  rw [ht] at hv
  simp only [Bool.false_eq_true, ↓reduceIte] at hv
  generalize stationNames = N at hv ⊢
  obtain ⟨c, vs⟩ := l
  dsimp only at hv ⊢
  rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · cases hv
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, hv⟩ := hv
    obtain ⟨ha, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    exact ⟨a, ha, rfl, (Option.some.inj hv).symm⟩
  · cases rest <;> cases hv

theorem evenTemplates_91 :
    evenTemplates[91]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ",0]]]")) := by
  decide +kernel

theorem evenTemplates_92 :
    evenTemplates[92]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ",1]]]")) := by
  decide +kernel

theorem evenTemplates_93 :
    evenTemplates[93]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ",2]]]")) := by
  decide +kernel

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.PathSepData
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectKeyedRoute (Key Port)

theorem evenHeadCheck_ok : evenHeadCheck = true := by decide +kernel

theorem tmplHeadsPO : tmplHeadsOK true headsPO = true := by decide +kernel

theorem privHeadsPO : privHeadsOK true headsPO exc5 = true := by decide +kernel

theorem headsPE_noB : ∀ h ∈ headsPE, NoB (String.ofList h) := by decide +kernel

theorem headsPO_noB : ∀ h ∈ headsPO, NoB (String.ofList h) := by decide +kernel

theorem sepPEPO : ∀ a ∈ headsPE, ∀ b ∈ headsPO, ¬ b <+: a ∧ ¬ a <+: b := by decide +kernel

theorem sepPE5 : ∀ a ∈ headsPE, ¬ a <+: P5.toList ∧ ¬ P5.toList <+: a := by decide +kernel

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.PathSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectKeyedRoute (Key Port)

/-- **An internal even label (but `91, 92, 93`) spells with a `headsPE` head.** -/
theorem even_int_head (k : Fin 4) (l : Label) (hc : l.1 ∈ intClasses) (hn : l.1 ∉ [91, 92, 93])
    (v : String) (hv : nativeSpell? false l = some v) :
    ∃ h ∈ headsPE, ∃ R', spell k (false, l) =
      "c43-r1-" ++ ("BF" ++ toString k.val) ++ String.ofList h ++ R' := by
  have h1 := List.all_eq_true.mp evenHeadCheck_ok l.1 hc
  rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
  · exact absurd (of_decide_eq_true h2) hn
  · split at h2
    · rename_i e he
      split at h2
      · rename_i cs hcs
        obtain ⟨hd, hm, R, hR⟩ :=
            headListOK_spec (Tile.Construction.Prefix.Q6ECodebook.asciiDecode_toList _ cs hcs) h2
        obtain ⟨ar, km, t⟩ := e
        simp only at hR
        subst hR
        exact ⟨hd, hm, spell_head_some false k l _ R ar km (by simpa using he)
          (headsPE_noB hd hm) v hv⟩
      · cases h2
    · cases h2

/-- The exact spelling of a `91, 92, 93` label. -/
theorem lo_spell (k : Fin 4) (l : Label) (v : String) (B : String) (hBn : NoB B)
    (hB0 : 0 < B.utf8ByteSize)
    (ht : evenTemplates[l.1]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ B)))
    (hv : nativeSpell? false l = some v) :
    ∃ (a : Nat) (ha : a < stationNames.size), spell k (false, l) =
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ (stationNames[a] ++ B))) := by
  obtain ⟨a, ha, -, rfl⟩ := nativeSpell_one_inv_station false l _ v (by simpa using ht) hv
  refine ⟨a, ha, ?_⟩
  unfold spell
  rw [hv, Option.getD_some]
  exact spell_one_exact k P5 B _ P5_noB hBn (stationName_noB a ha) (by decide) hB0

/-- The `91, 92, 93` spellings differ from a `…,3]]]` spelling in the last field. -/
theorem lo_ne (k : Fin 4) (a : Nat) (ha : a < stationNames.size) (D : Char) (hD : D ≠ '3')
    (nm : String) (hnm : ',' ∉ nm.toList) :
    "c43-r1-" ++ (("BF" ++ toString k.val) ++
        (P5 ++ (stationNames[a] ++ ("," ++ String.singleton D ++ "]]]")))) ≠
      "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ (nm ++ ",3]]]"))) := by
  intro h
  simp only [String.append_right_inj] at h
  have hl := congrArg String.toList h
  simp only [String.toList_append, String.toList_singleton] at hl
  have hl' : (stationNames[a]).toList ++ ',' :: (D :: [']', ']', ']']) =
      nm.toList ++ ',' :: ['3', ']', ']', ']'] := by
    simpa using hl
  obtain ⟨-, h2⟩ := sep_inj ',' _ _ _ _ (stationName_comma a ha) hnm hl'
  exact hD (List.cons.inj h2).1

/-- The side spellings of the two `exc5` entries. -/
theorem exc5_spell (k : Fin 4) (w : String) (hw : w ∈ exc5) :
    ∃ nm : String, ',' ∉ nm.toList ∧
      sideSpell k w = "c43-r1-" ++ (("BF" ++ toString k.val) ++ (P5 ++ (nm ++ ",3]]]"))) := by
  simp only [exc5, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine ⟨"H.al", by decide, ?_⟩
    rw [show ("c43-r1-BF0:north[north17[base,lo[e,e:kH.al,3]]]" : String) =
        "c43-r1-BF0" ++ (P5 ++ ("H.al" ++ ",3]]]")) by decide]
    exact side_exact k P5 _ P5_noB (by decide) (by decide)
  · refine ⟨"H.pa", by decide, ?_⟩
    rw [show ("c43-r1-BF0:north[north17[base,lo[e,e:kH.pa,3]]]" : String) =
        "c43-r1-BF0" ++ (P5 ++ ("H.pa" ++ ",3]]]")) by decide]
    exact side_exact k P5 _ P5_noB (by decide) (by decide)

/-- The three `lo` classes, with their last field. -/
theorem lo_cases (c : Nat) (hc : c ∈ [91, 92, 93]) :
    ∃ D : Char, D ≠ '3' ∧ NoB ("," ++ String.singleton D ++ "]]]") ∧
      0 < ("," ++ String.singleton D ++ "]]]").utf8ByteSize ∧
      evenTemplates[c]? =
        some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ("," ++ String.singleton D ++
            "]]]"))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨'0', by decide, by decide, by decide, evenTemplates_91⟩
  · exact ⟨'1', by decide, by decide, by decide, evenTemplates_92⟩
  · exact ⟨'2', by decide, by decide, by decide, evenTemplates_93⟩

/-- **No valid odd label spells an internal even label.** -/
theorem path_noOdd_proof (k : Fin 4) (l : Label) (hc : l.1 ∈ intClasses) (v : String)
    (hv : nativeSpell? false l = some v) (l' : Label) (v' : String)
    (hv' : nativeSpell? true l' = some v') : spell k (true, l') ≠ spell k (false, l) := by
  intro h
  by_cases hn : l.1 ∈ [91, 92, 93]
  · obtain ⟨D, hD, hBn, hB0, ht⟩ := lo_cases l.1 hn
    obtain ⟨a, ha, hs⟩ := lo_spell k l v _ hBn hB0 ht hv
    have h' : spell k (true, l') = "c43-r1-" ++ ("BF" ++ toString k.val) ++ P5 ++
        (stationNames[a] ++ ("," ++ String.singleton D ++ "]]]")) := by
      rw [h, hs]; simp only [String.append_assoc]
    obtain ⟨hexc, hsp⟩ := sep_or_exc true heads5 exc5 tmplHeads5 privHeads5 heads5_noB P5 sep5
      k l' v' hv' _ h'
    obtain ⟨nm, hnm, hw⟩ := exc5_spell k v' hexc
    rw [hsp, hw, hs] at h
    exact lo_ne k a ha D hD nm hnm h.symm
  · obtain ⟨he, hhe, R', hR'⟩ := even_int_head k l hc hn v hv
    obtain ⟨hexc, hsp⟩ := sep_or_exc true headsPO exc5 tmplHeadsPO privHeadsPO headsPO_noB
      (String.ofList he) (fun ho hho => by
        rw [String.toList_ofList]; exact sepPEPO he hhe ho hho) k l' v' hv' R' (h.trans hR')
    obtain ⟨nm, -, hw⟩ := exc5_spell k v' hexc
    have hl := congrArg String.toList ((hw.symm.trans hsp.symm).trans (h.trans hR'))
    simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hl
    obtain ⟨s1, s2⟩ := sepPE5 he hhe
    exact prefix_contra (List.append_cancel_left (List.append_cancel_left
      (List.append_cancel_left hl))) s2 s1

end Tile.Construction.Select.StoreSpelling



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.StoreSpelling in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.Select in
open Tile.Construction.Family.SelectKeyedRoute (Key Port) in
theorem solution :
    ∀ (k : Fin 4) (l : Label) (hc : l.1 ∈ intClasses) (v : String)
    (hv : nativeSpell? false l = some v) (l' : Label) (v' : String)
    (hv' : nativeSpell? true l' = some v'),
    spell k (true, l') ≠ spell k (false, l) :=
  @Tile.Construction.Select.StoreSpelling.path_noOdd_proof
end
