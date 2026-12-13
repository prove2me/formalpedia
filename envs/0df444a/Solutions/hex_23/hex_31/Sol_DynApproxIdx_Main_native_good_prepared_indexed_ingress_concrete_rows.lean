-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_indexed_ingress_concrete_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T04:15:37.703218+00:00
-- url     : https://prove2.me/submissions/1e5e7807-609f-41a1-895b-619b46469508

import Definitions.hex_40.hex_05.Def_DynApproxIdx_Main_NativeGoodPreparedIndexedIngressConcreteRows
import Theorems.hex_58.hex_e1.Thm_DynApproxIdx_Main_native_good_prepared_indexed_decoder_rebase
import Theorems.hex_cb.hex_6f.Thm_DynApproxIdx_Main_native_scheduled_concrete_row_arrays

open DynApproxIdx.Main
open NativeGoodPreparedIndexedIngressConcreteRows NativeGoodPreparedIndexedDecoderRebase
open NativeGoodPreparedDecoderRebase NativeGoodTextImage NativeParseLevelsNoLetter
open NativeGoodTextPatchSchedule NativeLetterIngress NativeStartEditDirectory
open NativeParsePatchSchedule NativeExecuteEditLayer NativeReplacementTree
open NativeEditLayerMeaning NativeFaithfulExtend NativeNumericFormation NativeMeasuredSplice
open NativeScheduledConcreteRowArrays FixedScaleController NativeFaithfulExtend
open OrderedNameTable NativeEditFringes DualPatchFringes

theorem solution :
    NativeGoodPreparedIndexedIngressConcreteRows.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m image
  intro R B top wb bo bn row rb i t L e s u d words L' prepared hH vocabularyFacts
  rcases image with ⟨paired, parseTop, rows, xs, dones, decs, names, hImage, high, represents⟩
  have hmodelCanonical := vocabularyFacts parseTop rows xs dones decs names hImage represents
  rcases hmodelCanonical with ⟨hmodel, hnodup, hname⟩
  have hprefix : L <+: L' := prepared.entered.extendsNames
  let char := ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)
  have hnamed : L'[u.mem 56]? = some char := by
    simpa [char] using prepared.entered.named
  obtain ⟨decs', names', hImage', hchar, hsequence⟩ :=
    native_good_prepared_indexed_decoder_rebase ops arenas D H parseTop U rows xs dones decs names
      (NativeGoodPairedImage.state m) L L' (u.mem 56) char hImage (by omega) hmodel hnodup
      hname hprefix hnamed
  have hrepresents : ∀ j, j < H →
      NativeEditFringes.sequence (decs' j) (DualPatchFringes.form (xs j)) =
        NativeGoodTextImage.levelText ops (ts.map ParseSymbol.letter) j := by
    intro j hj
    rw [hsequence j hj]
    exact represents j hj
  refine ⟨parseTop, rows, xs, dones, decs', names', hImage', ?_⟩
  intro p Lmid Lnew so sn wo wn root c z hdec hPlans
  let trees := NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs' names'
  let initial := NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)
  let id := u.mem 56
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

