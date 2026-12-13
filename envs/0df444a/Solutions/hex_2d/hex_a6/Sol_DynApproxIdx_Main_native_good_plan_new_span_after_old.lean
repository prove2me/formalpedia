-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_plan_new_span_after_old
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:46:14.387075+00:00
-- url     : https://prove2.me/submissions/b98d6096-2a8f-4857-b2ab-a229b24232a2

import Definitions.hex_e2.hex_d4.Def_DynApproxIdx_Main_NativeGoodPlanNewSpanAfterOld
import Theorems.hex_99.hex_02.Thm_DynApproxIdx_Main_native_good_fallback_patch_bank_separation
import Theorems.hex_6f.hex_ef.Thm_DynApproxIdx_Main_native_good_prepared_new_span_after_old_separated

open DynApproxIdx.Main NativeGoodPlanNewSpanAfterOld NativeExecuteEditLayer NativeExecutePatchPair
open NativePatchWindowLoad NativeAdvanceEditPatchHeader NativeGoodFallbackPatchBankSeparation
open NativeGoodPreparedNewSpanAfterOldSeparated NativeRunBoundaries DualPatchFringes
open NativeEnterRejectedMode SignatureArena

theorem solution : NativeGoodPlanNewSpanAfterOld.Spec := by
  intro bits σ B top words start parseU fallbackU phase p w side before after hU hphase hbank
    hframe hspan hscale hparse hlower halloc hmid htop hstart
  have hbankSep := native_good_fallback_patch_bank_separation parseU fallbackU phase p.edges.lower
    hscale hlower
  have hleft : p.left.limit = oldEnd (NativeGoodFallbackPatchBankSeparation.bank parseU fallbackU)
      parseU phase := by
    simp [NativeExecuteEditLayer.Plan.left, NativeEmitParentPatch.window,
      NativeAdvanceEditPatchHeader.oldEnd, hU, hphase, hbank]
  have hright : p.right.source = p.newMiddle - 3*p.edges.lower.toList.length := by
    rfl
  have hsep : p.left.limit ≤ p.right.source := by
    rw [hleft, hright]
    exact le_trans hbankSep (Nat.sub_le_sub_right hmid (3*p.edges.lower.toList.length))
  exact native_good_prepared_new_span_after_old_separated σ B top words start parseU fallbackU
    p.edges p.left p.right w side before after hframe hspan (Or.inl hsep) hright
    hscale hparse hlower halloc hmid htop hstart
