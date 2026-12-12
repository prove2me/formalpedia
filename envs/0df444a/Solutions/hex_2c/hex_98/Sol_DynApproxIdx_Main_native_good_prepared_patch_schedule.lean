-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_patch_schedule
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T09:00:58.98956+00:00
-- url     : https://prove2.me/submissions/966b7a54-5b45-43f9-8326-70a677725fe6

import Definitions.hex_6d.hex_38.Def_DynApproxIdx_Main_NativeGoodPreparedPatchSchedule
import Theorems.hex_b8.hex_25.Thm_DynApproxIdx_Main_native_good_text_patch_schedule

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedPatchSchedule DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeGoodPairedImage
open DynApproxIdx.Main.NativeGoodTextPatchSchedule DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.LocalParseSplice
open DynApproxIdx.Main.FixedScaleController (PassRow)

theorem solution : DynApproxIdx.Main.NativeGoodPreparedPatchSchedule.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
    R B top wb bo bn row rb i t L e s u d words L' prepared
  rcases image with ⟨paired, parseTop, rows, xs, dones, decs, names, parsed, high, represents⟩
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  have appliesInitial : LocalParseSplice.applies initial (ts.map ParseSymbol.letter)
      (((e.operation i).apply ts).map ParseSymbol.letter) := by
    simpa [initial] using prepared.entered.edit
  have schedule := native_good_text_patch_schedule w D H parseTop U ops arenas
    rows xs dones decs names m (ts.map ParseSymbol.letter) parsed represents
    (((e.operation i).apply ts).map ParseSymbol.letter) initial appliesInitial
  refine ⟨parseTop, rows, xs, dones, decs, names, parsed, represents, ?_⟩
  intro j hj
  simpa [initial] using schedule j hj

