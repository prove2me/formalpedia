-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_prepared_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T12:34:29.759869+00:00
-- url     : https://prove2.me/submissions/5e49eac7-7f0d-49a1-b1ba-aa30dfafaae8

import Definitions.hex_c1.hex_d9.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedWindow
import Theorems.hex_3a.hex_2b.Thm_DynApproxIdx_Main_native_good_prepared_first_patch_window
import Theorems.hex_9e.hex_51.Thm_DynApproxIdx_Main_native_good_prepared_canonical_names_stable
import Theorems.hex_07.hex_2c.Thm_DynApproxIdx_Main_native_good_prepared_canonical_window_words

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalPreparedWindow DynApproxIdx.Main.NativeGoodCanonicalTextImage
open DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeGoodPreparedFirstPatchWindow
open DynApproxIdx.Main.NativeGoodPreparedCanonicalNamesStable DynApproxIdx.Main.NativeGoodPreparedCanonicalWindowWords
open DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativePatchRelay

private theorem idxOf_eq_of_get? {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) (i : ℕ) (hn : l.Nodup) (h : l[i]? = some a) : l.idxOf a = i := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero] at h
          cases h
          rw [List.idxOf_cons]
          simp
      | succ i =>
          simp only [List.getElem?_cons_succ] at h
          have hn' : l.Nodup := (List.nodup_cons.mp hn).2
          have hnot : a ≠ b := by
            intro hab
            have hmem : b ∈ l := (List.mem_iff_getElem?).2 ⟨i, by simpa [hab] using h⟩
            exact (List.nodup_cons.mp hn).1 hmem
          have hidx := ih i hn' h
          rw [List.idxOf_cons]
          have hb : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hnot)
          simp [hb, hidx]

theorem solution : NativeGoodCanonicalPreparedWindow.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m paired
  intro R B top wb bo bn row rb i t L e s u d words L' parseTop rows xs dones decs parseNames
    parsed high represents prepared witness
  rcases witness with ⟨fw, hL, aligned⟩
  have oldNames : ∀ x ∈ L, parseNames 0 x = L.idxOf x := by
    intro x hx
    have hmem : x ∈ fw.L := by simpa [hL] using hx
    simpa [hL] using aligned x hmem
  let name' : ParseSymbol → ℕ := fun x => L'.idxOf x
  have preserve : ∀ x ∈ L, name' x = parseNames 0 x := by
    intro x hx
    have hstable := native_good_prepared_canonical_names_stable R B top wb bo bn row rb i t L e ts
      s u d words L' prepared x hx
    dsimp [name']
    exact hstable.trans (oldNames x hx).symm
  have canonical : ∀ x ∈ L', name' x = L'.idxOf x := by
    intro x hx
    rfl
  let char := ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)
  have hnamed : L'[u.mem 56]? = some char := by
    simpa [char] using prepared.entered.named
  have hnodup : L'.Nodup := prepared.entered.model.2.1
  have charNamed : name' char = u.mem 56 := by
    dsimp [name']
    exact idxOf_eq_of_get? L' char (u.mem 56) hnodup hnamed
  obtain ⟨oldWords, newWords⟩ :=
    native_good_prepared_canonical_window_words R B top wb bo bn row rb i t L e ts s u d words L'
      prepared
  have textImage : NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m :=
    ⟨paired, parseTop, rows, xs, dones, decs, parseNames, parsed, high, represents⟩
  obtain ⟨pre, suf, oldText, newText, _, _⟩ :=
    native_good_prepared_first_patch_window w sc M X E N C D H U ops arenas es ts coins m
      textImage R B top wb bo bn row rb i t L e s u d words L' prepared
  refine ⟨⟨pre, suf, oldText, newText⟩, ?_⟩
  refine ⟨name', preserve, canonical, ?_⟩
  change (let char := ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)
    name' char = u.mem 56 ∧
      wordsAt d.mem bo (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.oldLength char))) ∧
      wordsAt d.mem bn (source (spelling L') (fun _ => false)
        (List.map name' (List.replicate e.newLength char))) )
  exact ⟨charNamed, ⟨oldWords, newWords⟩⟩
