-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_patch_windows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T09:34:36.948579+00:00
-- url     : https://prove2.me/submissions/82c6ce25-ddb1-4867-836e-1a0c55ee1b83

import Definitions.hex_91.hex_2e.Def_DynApproxIdx_Main_NativeGoodPreparedPatchWindows
import Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds
import Theorems.hex_38.hex_2d.Thm_DynApproxIdx_Main_native_patch_window_coordinates

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedPatchWindows DynApproxIdx.Main.NativeGoodPreparedPatchScheduleBounds
open DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeGoodTextPatchSchedule
open DynApproxIdx.Main.NativeParsePatchSchedule DynApproxIdx.Main.NativePatchWindowCoordinates
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.LocalParseSplice
open DynApproxIdx.Main.FixedScaleController (PassRow)

theorem solution : NativeGoodPreparedPatchWindows.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
    R B top wb bo bn row rb i t L e s u d words L' prepared
  have h := native_good_prepared_patch_schedule_bounds w sc M X E N C D H U ops arenas es ts coins m image
      R B top wb bo bn row rb i t L e s u d words L' prepared
  rcases h with ⟨parseTop, rows, xs, dones, decs, names, himage, htext, hpatch⟩
  refine ⟨parseTop, rows, xs, dones, decs, names, himage, htext, ?_⟩
  intro j hj
  let initial := DynApproxIdx.Main.NativeLetterIngress.Cut e i
    (DynApproxIdx.Main.NativeLetterIngress.editLetter e ts i)
  let trees := DynApproxIdx.Main.NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names
  let patch := DynApproxIdx.Main.NativeParsePatchSchedule.patchAt ops trees initial j
  have happly := (hpatch j hj).1
  rcases native_patch_window_coordinates patch
      (DynApproxIdx.Main.NativeGoodTextImage.levelText ops (ts.map DynApproxIdx.Main.ParseSymbol.letter) j)
      (DynApproxIdx.Main.NativeGoodTextImage.levelText ops
        (((e.operation i).apply ts).map DynApproxIdx.Main.ParseSymbol.letter) j) happly with
    ⟨pre, suf, hpre, hold, hnew, _, _, _, _, _, _, _⟩
  refine ⟨pre, suf, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [patch, trees] using hpre
  · simpa [patch, trees] using hold
  · simpa [patch, trees] using hnew
  · simpa [patch, trees, initial] using (hpatch j hj).2.1
  · simpa [patch, trees, initial] using (hpatch j hj).2.2
