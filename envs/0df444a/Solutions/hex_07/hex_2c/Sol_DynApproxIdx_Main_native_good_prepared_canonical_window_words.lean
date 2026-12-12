-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_canonical_window_words
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T10:46:52.014514+00:00
-- url     : https://prove2.me/submissions/86f932ca-2bb4-4c67-bf6b-e02b25892973

import Definitions.hex_44.hex_3b.Def_DynApproxIdx_Main_NativeGoodPreparedCanonicalWindowWords

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedCanonicalWindowWords
open DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.LocalParseSplice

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

theorem solution : NativeGoodPreparedCanonicalWindowWords.Spec := by
  intro R B top wb bo bn row rb i t L e T s u d words L' prepared
  let char := ParseSymbol.letter (NativeLetterIngress.editLetter e T i)
  have hnamed : L'[u.mem 56]? = some char := by
    simpa [char] using prepared.entered.named
  have hnodup : L'.Nodup := prepared.entered.model.2.1
  have hidx : L'.idxOf char = u.mem 56 := idxOf_eq_of_get? L' char (u.mem 56) hnodup hnamed
  have hmap (n : ℕ) : List.map (fun x => L'.idxOf x) (List.replicate n char) = List.replicate n (u.mem 56) := by
    cases n with
    | zero => simp
    | succ n => simp [hidx]
  rcases prepared.buffers with ⟨_, _, oldSource, newSource⟩
  constructor
  · rw [hmap]
    simpa [char, NativeStartEditDirectory.before, NativeNumericFormation.source] using oldSource
  · rw [hmap]
    simpa [char, NativeStartEditDirectory.after, NativeNumericFormation.source] using newSource
