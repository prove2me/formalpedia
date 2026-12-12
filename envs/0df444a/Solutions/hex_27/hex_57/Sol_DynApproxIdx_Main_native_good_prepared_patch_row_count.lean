-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_patch_row_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T19:38:45.768677+00:00
-- url     : https://prove2.me/submissions/e926aa3f-67df-4489-8ade-5ac6f928ec4a

import Definitions.hex_83.hex_ca.Def_DynApproxIdx_Main_NativeGoodPreparedPatchRowCount
import Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedPatchRowCount
open DynApproxIdx.Main.NativeGoodPreparedPatchScheduleBounds
open DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeParsePatchSchedule
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.FixedScaleController (PassRow)

theorem solution : DynApproxIdx.Main.NativeGoodPreparedPatchRowCount.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
  intro R B top wb bo bn row rb i t L e s u d words L' prepared
  obtain ⟨parseTop, rows, xs, dones, decs, names, hImage, hPatch⟩ :=
    native_good_prepared_patch_schedule_bounds w sc M X E N C D H U ops arenas es ts coins m
      image R B top wb bo bn row rb i t L e s u d words L' prepared
  refine ⟨parseTop, rows, xs, dones, decs, names, hImage, ?_⟩
  intro j hj initial rs hRows
  have hNew := (hPatch.2 j (Nat.le_of_lt hj)).2.2
  have hLength : rs.length =
      (NativeParsePatchSchedule.patchAt ops
        (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
        (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).new.length := by
    have h := congrArg List.length hRows
    simpa using h
  rw [hLength]
  simpa [initial] using hNew

