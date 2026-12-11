-- Prove2me | solution 1 for DynApproxIdx.Main.native_fallback_ledger_stable
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T09:16:20.999861+00:00
-- url     : https://prove2.me/submissions/52b1cd0d-2ff1-49fc-b86d-46b500ec5b49

import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger
import Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame
import Theorems.hex_7b.hex_fb.Thm_DynApproxIdx_Main_native_count_cells_by_frame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeFallbackLedger
open DynApproxIdx.Main.FixedScaleController (header)
open DynApproxIdx.Main.NativeEnterRejectedMode (width)

theorem solution : NativeFallbackLedger.Spec := by
  intro w sc M X E N C n T a b fb agree
  obtain ⟨U,inv,B,top,t,L,old,live,nN,nonempty,names,radixB,MU,roomTop,cells,growthE,editC,queryC⟩:=fb
  have descInv := live.scale.2.1
  have topInv : top ≤ inv := by
    unfold width at roomTop;unfold NativeEnterRejectedMode.descriptor at descInv
    have := Nat.le_add_right top ((N-n)*E);omega
  refine ⟨U,inv,B,top,t,L,old,?_,nN,nonempty,names,radixB,MU,roomTop,?_,growthE,editC,queryC⟩
  · exact native_rejected_live_frame (cap sc) U inv B top t L old T _ _ live topInv
      (fun j lo _ nc=>by simp only [];rw [agree j lo nc])
  · rw [native_count_cells_by_frame.2.2.1 w a b _ (fun j hj=>agree j hj.1 hj.2.1)];exact cells
