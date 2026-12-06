-- Prove2me | solution 1 for Tile.Construction.Return.KeyedFibre.station_keyed
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:47:50.257359+00:00
-- url     : https://prove2.me/submissions/d37fe4f8-024c-4d87-b3b0-2ef64573dccc

import Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp
import Theorems.hex_0f.hex_e4.Thm_Tile_Construction_Return_KeyedFibre_extra_keyed
import Theorems.hex_d9.hex_c0.Thm_Tile_Construction_Select_StoreSpelling_launch_noKeyed
import Theorems.hex_19.hex_12.Thm_Tile_Construction_Select_StoreSpelling_path_noKeyed
import Theorems.hex_f8.hex_8d.Thm_Tile_Construction_Orientation_OddReset_oddOriginalStation_no_keyed_nonlaunch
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

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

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

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

theorem complete_of_completeB (h : D.completeB = true) : D.Complete := by
  unfold completeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  constructor
  · intro b bp x hx q c hc
    have hbb : (b, bp) ∈ ([(false, false), (false, true), (true, false), (true, true)] :
        List (Bool × Bool)) := by cases b <;> cases bp <;> simp
    have := hs _ hbb x hx q (mem_directions q)
    rw [hc] at this
    simpa using this
  · intro v hv q L hL
    have := he v hv q (mem_directions q)
    rw [hL] at this
    simpa using this

end Data

namespace Data

variable (D : Data)

end Data

end Tile.Construction.Select.Select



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

/-- The class-site check reads the stock only. -/
theorem withTable_completeB : (D.withTable kt ot).completeB = D.completeB := rfl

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

theorem NoB.append {x y : String} (hx : NoB x) (hy : NoB y) : NoB (x ++ y) :=
  ⟨NoByte.append hx.1 hy.1, NoByte.append hx.2.1 hy.2.1, NoByte.append hx.2.2 hy.2.2⟩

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

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_complete : data.completeB = true := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.StockSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions mem_directions)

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

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

/-- **The class sites of the BF1e stock are complete** (the `BF` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF.data_complete

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

/-- **The class sites of the BF2e stock are complete** (the `BF` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF.data_complete

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

/-- **The class sites of the BF3e stock are complete** (the `BF` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF.data_complete

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

/-- The post-elbow stock: the rewritten shapes at every row, and the extras. -/
theorem stock_elbow (D : Data) :
    D.elbow.stock =
      ((D.rows.flatMap fun r => (elbowSlots (D.slots r.b r.bp)).map fun x => D.tile x.2.1 r) ++
        D.extras).toFinset := rfl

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

theorem evenTemplates_5 :
    evenTemplates[5]? = some (1, false, ("c43-r1-BF0" ++ P5) ++ ("{0}" ++ ",3]]]")) := by
  decide +kernel

theorem evenTemplates_37 :
    evenTemplates[37]? = some (1, true, ("c43-r1-BF0" ++ P37) ++ ("{0}" ++ "]")) := by
  decide +kernel

/-- `nativeSpell_one` with station names. -/
theorem nativeSpell_one_station (odd : Bool) (c a : ℕ) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, false, t))
    (ha : a < stationNames.size) :
    nativeSpell? odd (c, [a]) = some (t.replace "{0}" (stationNames[a]'ha)) := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize stationNames = N at ha ⊢
  simp [Array.getElem?_eq_getElem ha]

/-- `nativeSpell_one` with key names. -/
theorem nativeSpell_one_key (odd : Bool) (c a : ℕ) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, true, t))
    (ha : a < keyNames.size) :
    nativeSpell? odd (c, [a]) = some (t.replace "{0}" (keyNames[a]'ha)) := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  simp only [↓reduceIte]
  generalize keyNames = N at ha ⊢
  simp [Array.getElem?_eq_getElem ha]

/-- `nativeSpell?` at an arity-one template and an index out of range. -/
theorem nativeSpell_one_none (odd : Bool) (c a : ℕ) (km : Bool) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, km, t))
    (ha : ¬ a < (if km then keyNames else stationNames).size) :
    nativeSpell? odd (c, [a]) = none := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  generalize (if km = true then keyNames else stationNames) = N at ha ⊢
  simp [Array.getElem?_eq_none (Nat.le_of_not_gt ha)]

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

theorem P37_noB : NoB P37 := by decide

/-- **The even head label has the head `P37`**, for a key index in range. -/
theorem head_prefix (k : Fin 4) (v : Nat) (hv : v < keyNames.size) :
    ∃ R', spell k (false, (37, [v])) = "c43-r1-" ++ ("BF" ++ toString k.val) ++ P37 ++ R' :=
  spell_head_some false k (37, [v]) P37 ("{0}" ++ "]") 1 true (by simpa using evenTemplates_37)
    P37_noB _ (nativeSpell_one_key false 37 v _ (by simpa using evenTemplates_37) hv)

/-- An invalid arity-one label spells with a leading `~`. -/
theorem invalid_tilde (odd : Bool) (k : Fin 4) (c a : Nat) (h : nativeSpell? odd (c, [a]) = none) :
    ∃ R, spell k (odd, (c, [a])) = "~" ++ R := by
  unfold spell
  rw [h, Option.getD_none,
    show ("~CBP-invalid:" : String) = "~" ++ "CBP-invalid:" by decide, String.append_assoc]
  exact side_keep k "~" _ (by decide +kernel) (by decide +kernel)

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.KeyedSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Family.SelectKeyedRoute (Key Port)

theorem htoString (s : String) : toString s = s := rfl

theorem stemHead_prefix (parity : Bool) (p : Port) :
    stemHead p <+: (Tile.Construction.Family.SelectKeyedRoute.stem parity p).toList := by
  cases p <;>
    simp [Tile.Construction.Family.SelectKeyedRoute.stem, stemHead, htoString, String.toList_append]

theorem stemHead_mem (p : Port) (hp : p ≠ .launch) : stemHead p ∈ heads := by
  cases p <;> first | exact absurd rfl hp | simp [stemHead, heads]

/-- Side `k`, prefix `c43-r1-BF<k>:` and any stem head: incomparable with `P5full k` and
`P37full k`, and beginning with `c`. -/
theorem heads_ok (k : Fin 4) : ∀ h ∈ heads,
    ¬ P5full k <+: preK k ++ h ∧ ¬ preK k ++ h <+: P5full k ∧
      ¬ P37full k <+: preK k ++ h ∧ ¬ preK k ++ h <+: P37full k ∧ ['c'] <+: preK k := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel

theorem spell_prefix (k : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (hp : p ≠ .launch) :
    preK k ++ stemHead p <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key
        p).toList := by
  have hs : Tile.Construction.Family.SelectKeyedRoute.spell k parity key p =
      ("c43-r1-BF" ++ toString k.val ++ ":") ++
        (Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          ("#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key)) := by
    cases p with
    | launch => exact absurd rfl hp
    | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
            [String.append_assoc, htoString]
  rw [hs, String.toList_append, preK]
  refine (List.prefix_append_right_inj _).mpr ((stemHead_prefix parity p).trans ?_)
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem keyed_spec (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    ((p = .launch ∧ parity = true ∧ (key = .align ∨ key = .pace)) ∨
      ¬ P5full k <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList) ∧
    ¬ P37full k <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList ∧
    ['c'] <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList := by
  by_cases hp : p = .launch
  · subst hp
    match k with
    | 0 => cases parity <;> cases key <;> decide +kernel
    | 1 => cases parity <;> cases key <;> decide +kernel
    | 2 => cases parity <;> cases key <;> decide +kernel
    | 3 => cases parity <;> cases key <;> decide +kernel
  · have hA := spell_prefix k parity key p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := heads_ok k (stemHead p) (stemHead_mem p hp)
    refine ⟨Or.inr fun h => ?_, fun h => ?_, h5.trans ((List.prefix_append _ _).trans hA)⟩
    · rcases List.prefix_or_prefix_of_prefix h hA with h' | h'
      · exact h1 h'
      · exact h2 h'
    · rcases List.prefix_or_prefix_of_prefix h hA with h' | h'
      · exact h3 h'
      · exact h4 h'

/-- No keyed spelling has the even head-label prefix; every keyed spelling begins with `c`. -/
theorem keyed37 (k : Fin 4) (parity : Bool) (key : Key) (p : Port) :
    ¬ P37full k <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList ∧
    ['c'] <+: (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p).toList :=
  (keyed_spec k parity key p).2

theorem tilde_not_c (s R : String) (h : s = "~" ++ R) : ¬ ['c'] <+: s.toList := by
  rw [h]
  rintro ⟨u, hu⟩
  simp [String.toList_append] at hu

/-- **`headSep.noKeyed`.** -/
theorem head_noKeyed (k : Fin 4) (w : Nat) (parity : Bool) (key : Key) (p : Port) :
    Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠
        spell k (false, (37, [w])) := by
  intro h
  by_cases hw : w < keyNames.size
  · obtain ⟨R', hR'⟩ := head_prefix k w hw
    apply (keyed37 k parity key p).1
    rw [h, hR']
    exact ⟨R'.toList, by simp [P37full, String.toList_append]⟩
  · obtain ⟨R', hR'⟩ := invalid_tilde false k 37 w
      (nativeSpell_one_none false 37 w true _ (by simpa using evenTemplates_37) (by simpa using hw))
    exact tilde_not_c _ R' (h.trans hR') (keyed37 k parity key p).2

end Tile.Construction.Select.StoreSpelling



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

/-- The non-launch spelling: prefix, stem, key suffix. -/
theorem spell_nonlaunch (side : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key) (a : Port) (ha : a ≠ .launch) :
    (spell side parity key a).toList =
      "c43-r1-BF".toList ++ (Nat.toDigits 10 side.val ++ (':' ::
        ((stem parity a).toList ++ ('#' :: (keyName key).toList)))) := by
  cases a <;> first | exact absurd rfl ha | simp [spell]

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

theorem stationNames_al : Tile.Construction.Family.SelectSpelling.stationNames[0]? =
    some "H.al" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames, Array.getElem?_map]
  change ((#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    Tile.Construction.Family.SelectSpelling.stationPositiveQOrder.map
        (fun k => StateName.q (k + 1)))[0]?).map
      StateName.text = _
  rw [Array.getElem?_append_left (by simp)]
  rfl

theorem stationNames_pa : Tile.Construction.Family.SelectSpelling.stationNames[2]? =
    some "H.pa" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames, Array.getElem?_map]
  change ((#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    Tile.Construction.Family.SelectSpelling.stationPositiveQOrder.map
        (fun k => StateName.q (k + 1)))[2]?).map
      StateName.text = _
  rw [Array.getElem?_append_left (by simp)]
  rfl

/-- A station-name lookup that succeeds is in range. -/
theorem stationName_at {n : Nat} {x : String}
    (h : Tile.Construction.Family.SelectSpelling.stationNames[n]? = some x) :
    ∃ hn : n < Tile.Construction.Family.SelectSpelling.stationNames.size,
      Tile.Construction.Family.SelectSpelling.stationNames[n]'hn = x := by
  have hn : n < Tile.Construction.Family.SelectSpelling.stationNames.size := by
    by_contra hc
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt hc)] at h
    cases h
  refine ⟨hn, ?_⟩
  rw [Array.getElem?_eq_getElem hn] at h
  exact Option.some.inj h

/-- The LU launch class `5` of the exporter's template table: arity one, the side-`0` prefix,
the structural head, the placeholder and `,3]]]` (one lookup per parity). -/
theorem launch_template (p : Bool) :
    (if p then Tile.Construction.Family.SelectSpelling.oddTemplates else
                Tile.Construction.Family.SelectSpelling.evenTemplates)[5]? =
      some (1, false, ("c43-r1-BF0" ++ launchHead p) ++ ("{0}" ++ ",3]]]")) := by
  cases p <;> decide +kernel

/-- The side-free string facts of the launch head: no `{`, `B`, `F`; nonempty. -/
theorem launchHead_ok (p : Bool) :
    Tile.Construction.Select.StoreSpelling.NoB (launchHead p) ∧
      0 < (launchHead p).utf8ByteSize := by
  cases p <;> decide +kernel

/-- The class-`5` label of parity `p` at station `s`, spelled, for every side. -/
theorem launch_spelled (side : Fin 4) (p : Bool) (s : Nat)
    (hs : s < Tile.Construction.Family.SelectSpelling.stationNames.size) :
    Tile.Construction.Family.SelectSpelling.spell side (p, (5, [s])) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (launchHead p ++ (Tile.Construction.Family.SelectSpelling.stationNames[s] ++
            ",3]]]"))) := by
  unfold Tile.Construction.Family.SelectSpelling.spell
  rw [Tile.Construction.Select.StoreSpelling.nativeSpell_one_station p 5 s _ (launch_template p) hs,
    Option.getD_some]
  exact Tile.Construction.Select.StoreSpelling.spell_one_exact side (launchHead p) ",3]]]" _
    (launchHead_ok p).1 (by decide) (Tile.Construction.Select.StoreSpelling.stationName_noB s hs)
    (launchHead_ok p).2 (by decide)

/-- **The ALIGN/PACE launch labels**: the `-z` label `(5, [s])` of the LU of parity `p` at the
ALIGN (`s = 0`) / PACE (`s = 2`) start state is the launch of a return of parity `!p`. -/
theorem spell_launch (side : Fin 4) (p : Bool) :
    Tile.Construction.Family.SelectSpelling.spell side (p, (5, [0])) =
        Tile.Construction.Family.SelectKeyedRoute.launchSpell side (!p) .align ∧
      Tile.Construction.Family.SelectSpelling.spell side (p, (5, [2])) =
        Tile.Construction.Family.SelectKeyedRoute.launchSpell side (!p) .pace := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨h0, hal⟩ := stationName_at stationNames_al
  obtain ⟨h2, hpa⟩ := stationName_at stationNames_pa
  rw [launch_spelled side p 0 h0, launch_spelled side p 2 h2, hal, hpa]
  unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
  simp only [htoString, Bool.not_not]
  unfold launchHead
  constructor <;> repeat rw [String.append_assoc]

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

section Station

open Tile.Construction.Family.SelectSpelling (nativeSpell? evenTemplates oddTemplates keyNames stationNames evenPrivate oddPrivate)

open Tile.Construction.Select.Select

/-- An invalid label spells with a leading `~`. -/
theorem invalid_tilde_any (odd : Bool) (k : Fin 4) (l : Label) (h : nativeSpell? odd l = none) :
    ∃ R, Tile.Construction.Family.SelectSpelling.spell k (odd, l) = "~" ++ R := by
  unfold Tile.Construction.Family.SelectSpelling.spell
  rw [h, Option.getD_none,
    show ("~CBP-invalid:" : String) = "~" ++ "CBP-invalid:" by decide, String.append_assoc]
  exact Tile.Construction.Select.StoreSpelling.side_keep k "~" _ (by decide +kernel)
      (by decide +kernel)

/-- A keyed spelling never begins with `~`. -/
theorem keyed_ne_tilde (k : Fin 4) (p : Bool) (κ : Key) (a : Port) (R : String) :
    spell k p κ a ≠ "~" ++ R := by
  intro h
  exact Tile.Construction.Select.StoreSpelling.tilde_not_c _ R h
      (Tile.Construction.Select.StoreSpelling.keyed37 k p κ a).2

/-- An arity-one template at a non-singleton value list spells nothing. -/
theorem nativeSpell_one_len (odd : Bool) (c : ℕ) (vals : List ℕ) (km : Bool) (T : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, km, T))
    (hv : ∀ a, vals ≠ [a]) : nativeSpell? odd (c, vals) = none := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = Tm at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  dsimp only
  rcases vals with _ | ⟨a, _ | ⟨b, _ | ⟨x, rest⟩⟩⟩
  · rfl
  · exact absurd rfl (hv a)
  · rfl
  · rfl

/-- The classes of an even station: below `4`, `5`, `37`, or internal. -/
theorem even_class_cases : ∀ c, c < 288 →
    c < 4 ∨ c = 5 ∨ c = 37 ∨ c ∈ Tile.Construction.Select.StoreSpelling.intClasses := by
  intro c hc
  simp only [Tile.Construction.Select.StoreSpelling.intClasses, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
  omega

/-- **An even station label spelling a keyed port.** -/
theorem even_label_keyed (k : Fin 4) (l : Label) (hc : l.1 < 288) (p : Bool) (κ : Key) (a : Port)
    (ha : a ≠ .launch) (h : Tile.Construction.Family.SelectSpelling.spell k (false, l) =
        spell k p κ a) :
    l.1 < 4 := by
  obtain ⟨c, vals⟩ := l
  rcases even_class_cases c hc with h4 | rfl | rfl | hint
  · exact h4
  · exfalso
    by_cases hs : ∃ t, vals = [t]
    · obtain ⟨t, rfl⟩ := hs
      by_cases h0 : t = 0
      · subst h0
        rw [(Tile.Construction.Return.KeyedReturnLinks.spell_launch k false).1] at h
        exact launch_ne_nonlaunch k true p .align κ a ha h
      by_cases h2 : t = 2
      · subst h2
        rw [(Tile.Construction.Return.KeyedReturnLinks.spell_launch k false).2] at h
        exact launch_ne_nonlaunch k true p .pace κ a ha h
      exact Tile.Construction.Select.StoreSpelling.launch_noKeyed k t h0 h2 p κ a h.symm
    · push_neg at hs
      obtain ⟨R, hR⟩ := invalid_tilde_any false k (5, vals)
        (nativeSpell_one_len false 5 vals false _ (by
            simpa using Tile.Construction.Select.StoreSpelling.evenTemplates_5) hs)
      exact keyed_ne_tilde k p κ a R (h.symm.trans hR)
  · exfalso
    by_cases hs : ∃ w, vals = [w]
    · obtain ⟨w, rfl⟩ := hs
      exact Tile.Construction.Select.StoreSpelling.head_noKeyed k w p κ a h.symm
    · push_neg at hs
      obtain ⟨R, hR⟩ := invalid_tilde_any false k (37, vals)
        (nativeSpell_one_len false 37 vals true _ (by
            simpa using Tile.Construction.Select.StoreSpelling.evenTemplates_37) hs)
      exact keyed_ne_tilde k p κ a R (h.symm.trans hR)
  · exfalso
    cases hv : nativeSpell? false (c, vals) with
    | none =>
      obtain ⟨R, hR⟩ := invalid_tilde_any false k (c, vals) hv
      exact keyed_ne_tilde k p κ a R (h.symm.trans hR)
    | some v =>
      exact Tile.Construction.Select.StoreSpelling.path_noKeyed k (c, vals) hint v hv p κ a h.symm

theorem even_extras_check (k : Fin 4) :
    (Tile.Construction.Family.Select.evenData k).extras.all (fun v =>
      (Tile.Checker.FiniteSingletonTrace.directions 3).all fun q => extraFace 37 q (v q)) =
          true := by
  fin_cases k <;> decide +kernel

theorem odd_extras_check (k : Fin 4) :
    (Tile.Construction.Family.Select.oddData k).extras.all (fun v =>
      (Tile.Checker.FiniteSingletonTrace.directions 3).all fun q => extraFace 42 q (v q)) =
          true := by
  fin_cases k <;> decide +kernel

theorem even_extras_ok (k : Fin 4) :
    ∀ v ∈ (Tile.Construction.Family.Select.evenData k).extras, ∀ q, extraFace 37 q (v q) =
        true := by
  intro v hv q
  have h := List.all_eq_true.mp (even_extras_check k) v hv
  exact List.all_eq_true.mp h q (Tile.Checker.FiniteSingletonTrace.mem_directions q)

theorem odd_extras_ok (k : Fin 4) :
    ∀ v ∈ (Tile.Construction.Family.Select.oddData k).extras, ∀ q, extraFace 42 q (v q) = true := by
  intro v hv q
  have h := List.all_eq_true.mp (odd_extras_check k) v hv
  exact List.all_eq_true.mp h q (Tile.Checker.FiniteSingletonTrace.mem_directions q)

theorem even_complete (k : Fin 4) : (Tile.Construction.Family.Select.evenData k).Complete := by
  fin_cases k
  · exact Data.complete_of_completeB _ Tile.Construction.Select.Select.BF.data_complete
  · exact Data.complete_of_completeB _ Tile.Construction.Select.Select.BF1e.data_complete
  · exact Data.complete_of_completeB _ Tile.Construction.Select.Select.BF2e.data_complete
  · exact Data.complete_of_completeB _ Tile.Construction.Select.Select.BF3e.data_complete

theorem even_nClasses (k : Fin 4) : (Tile.Construction.Family.Select.evenData k).nClasses =
    288 := by
  fin_cases k <;> rfl

theorem even_sites_nil (k : Fin 4) (c : ℕ) (hc : c < 4) :
    (Tile.Construction.Family.Select.evenData k).sitesOf c = [] := by
  fin_cases k <;> interval_cases c <;> decide +kernel

theorem oddTemplates_42 :
    oddTemplates[42]? = some (1, true, "c43-r1-BF0" ++ ":reset-start[o," ++ "{0}]") := by
  decide +kernel

/-- The odd key-head reset label begins `c43-r1-BF<k>:reset-start[o,`. -/
theorem odd42_list (k : Fin 4) (w : ℕ) (hw : w < 4) :
    ∃ R, (Tile.Construction.Family.SelectSpelling.spell k (true, (42, [w]))).toList =
      bfk k ++ (':' :: ("reset-start[".toList ++ R)) := by
  have hk : w < keyNames.size := by
    have : 4 ≤ keyNames.size := by
      rw [Tile.Construction.Family.SelectSpelling.keyNames, List.size_toArray, List.length_append,
          List.length_append]
      exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (by omega : 4 ≤ 12))
    omega
  obtain ⟨R', hR'⟩ := Tile.Construction.Select.StoreSpelling.spell_head_some true k (42, [w])
      ":reset-start[o,"
    "{0}]" 1 true (by simpa using oddTemplates_42) (by decide) _
    (Tile.Construction.Select.StoreSpelling.nativeSpell_one_key true 42 w _
        (by simpa using oddTemplates_42) hk)
  refine ⟨"o,".toList ++ R'.toList, ?_⟩
  rw [hR', show "c43-r1-" ++ ("BF" ++ toString k.val) ++ ":reset-start[o," ++ R' =
    ("c43-r1-" ++ ("BF" ++ toString k.val)) ++ (":reset-start[o," ++ R') by
      simp only [String.append_assoc]]
  have hd : ("c43-r1-" ++ ("BF" ++ toString k.val)).toList = bfk k := by
    fin_cases k <;> decide
  rw [String.toList_append, hd]
  congr 1
  simp [String.toList_append]

/-- No stem is compatible with `reset-start[`. -/
theorem stemHeads_sep : ∀ h ∈ stemHeads,
    ¬ h <+: "reset-start[".toList ∧ ¬ "reset-start[".toList <+: h := by
  decide +kernel

theorem odd42_ne_keyed (k : Fin 4) (w : ℕ) (hw : w < 4) (p : Bool) (κ : Key) (a : Port)
    (ha : a ≠ .launch) : Tile.Construction.Family.SelectSpelling.spell k (true, (42, [w])) ≠
        spell k p κ a := by
  intro h
  obtain ⟨R, hR⟩ := odd42_list k w hw
  rw [h, nonlaunch_list k p κ a ha] at hR
  simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at hR
  set S := (stem p a).toList ++ ('#' :: (keyName κ).toList) with hSdef
  have p1 : "reset-start[".toList <+: S := ⟨R, hR.symm⟩
  obtain ⟨hd, hh, hp⟩ := stem_head p a ha
  have p2 : hd <+: S := hp.trans (List.prefix_append _ _)
  have hlen : "reset-start[".toList.length = 12 := by decide
  rcases le_total hd.length 12 with hl | hl
  · exact (stemHeads_sep hd hh).1 (List.prefix_of_prefix_length_le p2 p1 (by omega))
  · exact (stemHeads_sep hd hh).2 (List.prefix_of_prefix_length_le p1 p2 (by omega))

end Station

section Fibre

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Orientation.OddReset (oddOriginalStation_no_keyed_nonlaunch)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Even station rows never spell a keyed non-launch port. -/
theorem even_row_no_keyed (k : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.evenData k).slots r.b r.bp) (q : Direction 3)
        (l : Label)
    (hl : (Tile.Construction.Family.Select.evenData k).tile x.2.1 r q = some l) (p : Bool) (κ : Key)
        (a : Port)
    (ha : a ≠ .launch) (h : Tile.Construction.Family.SelectSpelling.spell k (false, l) =
        spell k p κ a) : False := by
  rw [Data.tile_apply] at hl
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hcl : x.2.1.classAt q = some f.1 := by simp [Kind.classAt, hf]
  obtain ⟨hlt, hsite⟩ := (even_complete k).slots r.b r.bp x hx q f.1 hcl
  rw [even_nClasses] at hlt
  have h4 := even_label_keyed k (f.1, f.2.map (evalSel
      (Tile.Construction.Family.Select.evenData k).keyOf r))
    hlt p κ a ha h
  rw [even_sites_nil k f.1 h4] at hsite
  exact absurd hsite (List.not_mem_nil)

theorem even_extra_keyed (k : Fin 4) (v : PTile) (hv : v ∈
    (Tile.Construction.Family.Select.evenData k).extras)
    (q : Direction 3) (l : Label) (hl : v q = some l) (p : Bool) (κ : Key) (a : Port)
    (ha : a ≠ .launch) (h : Tile.Construction.Family.SelectSpelling.spell k (false, l) =
        spell k p κ a) :
    a = .tailEdge 0 ∧ q = Tile.Construction.Family.SelectKeyedRoute.zp := by
  have hok := even_extras_ok k v hv q
  rw [hl] at hok
  exact extra_keyed k false 37 q l hok
    (fun w _ p κ a _ h => Tile.Construction.Select.StoreSpelling.head_noKeyed k w p κ a h.symm) p κ
        a ha h

theorem odd_extra_keyed (k : Fin 4) (v : PTile) (hv : v ∈
    (Tile.Construction.Family.Select.oddData k).extras)
    (q : Direction 3) (l : Label) (hl : v q = some l) (p : Bool) (κ : Key) (a : Port)
    (ha : a ≠ .launch) (h : Tile.Construction.Family.SelectSpelling.spell k (true, l) =
        spell k p κ a) :
    a = .tailEdge 0 ∧ q = Tile.Construction.Family.SelectKeyedRoute.zp := by
  have hok := odd_extras_ok k v hv q
  rw [hl] at hok
  exact extra_keyed k true 42 q l hok
    (fun w hw p κ a ha h => odd42_ne_keyed k w hw p κ a ha h) p κ a ha h

/-- **The station part** (both parities): a framed station tile with a keyed non-launch face
is a key head, on its `+z` face, with port `tailEdge 0`. -/
theorem station_keyed_proof (side : Fin 4)
    (u : PhysicalTile 3 (Bool × Label)) (hu : u ∈ (Tile.Construction.Passes.Cbp.Elbow.cbp
        side).stock)
    (e : Direction 3) (p : Bool) (κ : Key) (π : Port) (hπ : π ≠ .launch)
    (he : Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell side) u) e =
        some (keyedLabel side p κ π)) :
    π = .tailEdge 0 ∧ (σ side).symm e = Tile.Construction.Family.SelectKeyedRoute.zp := by
  rw [Tile.Construction.Family.Select.cbp_data, Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily,
      Finset.mem_union] at hu
  simp only [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply] at he
  obtain ⟨L, hL, hLe⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hL
  have hsp := Tile.Construction.Frames.Frozen.label_injective _ hLe
  rcases hu with hu | hu
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [GlueLift.liftTile_apply] at hl'
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hl'
    rcases (Data.mem_stock _ v).mp hv with ⟨r, -, x, hx, rfl⟩ | hext
    · exact (even_row_no_keyed side r x hx _ l hl p κ π hπ hsp).elim
    · exact even_extra_keyed side v hext _ l hl p κ π hπ hsp
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [GlueLift.liftTile_apply] at hl'
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hl'
    rw [Tile.Construction.Passes.Cbp.Elbow.stock_elbow] at hv
    simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_map] at hv
    rcases hv with ⟨r, hr, x, hx, rfl⟩ | hext
    · exfalso
      apply oddOriginalStation_no_keyed_nonlaunch side r hr x hx e p κ π hπ
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      simp only [Tile.Construction.Native.SelectClassifier.renderSelect,
          Tile.Construction.Frames.Frozen.tile_apply,
        GlueLift.liftTile_apply, hl, Option.map_some]
      rw [hsp]
    · exact odd_extra_keyed side v hext _ l hl p κ π hπ hsp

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
    ∀ (side : Fin 4)
    (u : PhysicalTile 3 (Bool × Label)) (hu : u ∈ (Tile.Construction.Passes.Cbp.Elbow.cbp
        side).stock)
    (e : Direction 3) (p : Bool) (κ : Key) (π : Port) (hπ : π ≠ .launch)
    (he : Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell side) u) e =
        some (keyedLabel side p κ π)),
    π = .tailEdge 0 ∧ (σ side).symm e = Tile.Construction.Family.SelectKeyedRoute.zp :=
  @Tile.Construction.Return.KeyedFibre.station_keyed_proof
end
