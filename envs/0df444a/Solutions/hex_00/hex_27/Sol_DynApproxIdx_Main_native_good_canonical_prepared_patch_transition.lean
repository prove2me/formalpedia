-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_prepared_patch_transition
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T14:49:50.727729+00:00
-- url     : https://prove2.me/submissions/a45dec03-c36f-4cae-b332-3aae589adabe

import Definitions.hex_13.hex_93.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchTransition
import Theorems.hex_da.hex_c0.Thm_DynApproxIdx_Main_native_good_canonical_prepared_patch_program_input
import Theorems.hex_9b.hex_2e.Thm_DynApproxIdx_Main_native_good_canonical_prepared_patch_execution

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchTransition
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchProgramInput
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchExecution
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchInput
open DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared
open DynApproxIdx.Main.NativeGoodDistinctPointerInstall
open DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.FixedScaleController (PassRow)
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeGoodCanonicalPreparedPatchTransition.Spec := by
  intro ops ts L parseNames e i mid parseU R B top wb row rb t T s u d words L'
    hparse hmid hR hsep hsum hzero prepared window
  have preparedInput := native_good_canonical_prepared_patch_program_input ops ts L parseNames e i mid
    parseU R B top wb row rb t T s u d words L' hparse hmid hR hsep hsum hzero prepared window
  rcases preparedInput with ⟨bo, bn, d', hloc, hpointers, hOldPtr, hNewPtr, window', hframe, hlayout⟩
  refine ⟨bo, bn, d', hloc, hpointers, hOldPtr, hNewPtr, window', hframe, ?_⟩
  intro op a D j H parseTop U levelRow x done dec name before after hR' hbefore hafter layout
  have hrw : a.R = R := hR'
  exact native_good_canonical_prepared_patch_execution R ops ts L parseNames e i bo bn u d d' L'
    window' hpointers hOldPtr hNewPtr op a D j H parseTop U levelRow x done dec name before after
    hrw hbefore hafter layout
