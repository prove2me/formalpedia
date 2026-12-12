-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_first_patch_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T10:09:42.56584+00:00
-- url     : https://prove2.me/submissions/e6aebe93-8c2d-4291-8527-7773cb9dfd89

import Definitions.hex_e7.hex_af.Def_DynApproxIdx_Main_NativeGoodPreparedFirstPatchWindow
import Theorems.hex_06.hex_f1.Thm_DynApproxIdx_Main_native_good_prepared_patch_windows

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedFirstPatchWindow DynApproxIdx.Main.NativeGoodPreparedPatchWindows
open DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativeGoodTextPatchSchedule DynApproxIdx.Main.NativeParsePatchSchedule
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.LocalParseSplice

theorem solution : NativeGoodPreparedFirstPatchWindow.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
    R B top wb bo bn row rb i t L e s u d words L' prepared
  rcases native_good_prepared_patch_windows w sc M X E N C D H U ops arenas es ts coins m image
    R B top wb bo bn row rb i t L e s u d words L' prepared with
      ⟨parseTop, rows, xs, dones, decs, names, _, _, windows⟩
  rcases windows 0 (Nat.zero_le H) with ⟨pre, suf, _, hold, hnew, _, _⟩
  let id := u.mem 56
  let char := NativeLetterIngress.editLetter e ts i
  have hnamed : L'[id]? = some (ParseSymbol.letter char) := by
    simpa [id, char] using prepared.entered.named
  have hspell : NativePatchRelay.spelling L' id = 1 := by
    simp [NativePatchRelay.spelling, hnamed, ParseSymbol.spell]
  have hsrc (n : ℕ) : NativeNumericFormation.source (NativePatchRelay.spelling L')
      (fun _ => false) (List.replicate n id) = List.flatten (List.replicate n [id, 1, 0]) := by
    induction n with
    | zero => simp [NativeNumericFormation.source]
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ]
      simp only [NativeNumericFormation.source, List.flatMap_cons, List.flatten_cons]
      rw [show NativeNumericFormation.triple (NativePatchRelay.spelling L') (fun _ => false) id = [id, 1, 0] by
        simp [NativeNumericFormation.triple, hspell]]
      congr 1
  have hbefore := hsrc e.oldLength
  have hafter := hsrc e.newLength
  rcases prepared.buffers with ⟨_, _, oldSource, newSource⟩
  have oldWords : NativeNumericFormation.wordsAt d.mem bo
      (List.flatten (List.replicate e.oldLength [u.mem 56, 1, 0])) := by
    rw [← hbefore]
    simpa [id, NativeStartEditDirectory.before] using oldSource
  have newWords : NativeNumericFormation.wordsAt d.mem bn
      (List.flatten (List.replicate e.newLength [u.mem 56, 1, 0])) := by
    rw [← hafter]
    simpa [id, NativeStartEditDirectory.after] using newSource
  refine ⟨pre, suf, ?_, ?_, ?_, ?_⟩
  · simpa [levelText, NativeParsePatchSchedule.patchAt, NativeLetterIngress.Cut] using hold
  · simpa [levelText, NativeParsePatchSchedule.patchAt, NativeLetterIngress.Cut] using hnew
  · simpa using oldWords
  · simpa using newWords
