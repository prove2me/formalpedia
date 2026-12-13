-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_empty_ingress_concrete_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T05:03:59.951573+00:00
-- url     : https://prove2.me/submissions/93efa756-983c-475f-928c-252f2ea39469

import Definitions.hex_3b.hex_35.Def_DynApproxIdx_Main_NativeGoodPreparedEmptyIngressConcreteRows
import Theorems.hex_3e.hex_ed.Thm_DynApproxIdx_Main_native_good_prepared_empty_decoder_rebase_v2
import Theorems.hex_cb.hex_6f.Thm_DynApproxIdx_Main_native_scheduled_concrete_row_arrays

open DynApproxIdx.Main
open NativeGoodPreparedEmptyIngressConcreteRows NativeGoodPreparedEmptyDecoderRebase
open NativeGoodTextImage NativeParseLevelsNoLetter NativeGoodTextPatchSchedule
open NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule
open NativeExecuteEditLayer NativeReplacementTree NativeEditLayerMeaning
open NativeNumericFormation NativeMeasuredSplice NativeScheduledConcreteRowArrays
open NativeFaithfulExtend FixedScaleController OrderedNameTable NativeEditFringes DualPatchFringes

theorem solution :
    NativeGoodPreparedEmptyIngressConcreteRows.Spec := by
  intro w D H U ops arenas ts m parseTop rows xs dones decs names hImage hEmpty represents
  intro R B top wb bo bn row rb i t e s u d words L' prepared hH
  have hprefix : [] <+: L' := by simpa using prepared.entered.extendsNames
  let char := ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)
  let id := u.mem 56
  have hnamed : L'[id]? = some char := by
    simpa [char, id] using prepared.entered.named
  obtain ⟨decs', names', hImage', hchar, hsequence⟩ :=
    native_good_prepared_empty_decoder_rebase_v2 ops arenas D H parseTop U rows xs dones decs names
      (NativeGoodPairedImage.state m) L' id char hImage hEmpty hprefix hnamed
  have hrepresents : ∀ j, j < H →
      NativeEditFringes.sequence (decs' j) (DualPatchFringes.form (xs j)) =
        NativeGoodTextImage.levelText ops (ts.map ParseSymbol.letter) j := by
    intro j hj
    rw [hsequence j hj]
    exact represents j hj
  refine ⟨decs', names', hImage', hrepresents, ?_⟩
  intro p Lmid Lnew so sn wo wn root c z hdec hPlans
  let trees := NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs' names'
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  let itemRow : NativeReplacementTree.Row := (NumericParsePass.Item.keep id, id)
  let baseOld := List.replicate e.oldLength itemRow
  let baseNew := List.replicate e.newLength itemRow
  have hbaseOld : baseOld.map (fun r => decs' 0 r.2) = initial.old := by
    cases e <;> simp [baseOld, itemRow, id, initial, NativeLetterIngress.Cut,
      NativeLetterIngress.Edit.oldLength, NativeLetterIngress.Edit.newLength, hchar, char]
  have hbaseNew : baseNew.map (fun r => decs' 0 r.2) = initial.new := by
    cases e <;> simp [baseNew, itemRow, id, initial, NativeLetterIngress.Cut,
      NativeLetterIngress.Edit.oldLength, NativeLetterIngress.Edit.newLength, hchar, char]
  have hbaseOld' : baseOld.map (fun r => decs' 0 r.2) =
      (NativeParsePatchSchedule.patchAt ops trees initial 0).old := by
    simpa [NativeParsePatchSchedule.patchAt] using hbaseOld
  have hbaseNew' : baseNew.map (fun r => decs' 0 r.2) =
      (NativeParsePatchSchedule.patchAt ops trees initial 0).new := by
    simpa [NativeParsePatchSchedule.patchAt] using hbaseNew
  simpa [trees, initial] using
    (native_scheduled_concrete_row_arrays H ops trees initial decs' p Lmid Lnew so sn wo wn root
      c z baseOld baseNew hdec hbaseOld' hbaseNew' hPlans)

