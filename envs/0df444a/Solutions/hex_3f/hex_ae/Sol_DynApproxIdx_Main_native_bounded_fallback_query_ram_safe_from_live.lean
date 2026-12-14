-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_ram_safe_from_live
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T23:39:10.098668+00:00
-- url     : https://prove2.me/submissions/eaeca50d-6615-4909-8af4-9fa1aff3b996

import Definitions.hex_bc.hex_c4.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMSafeFromLive
import Theorems.hex_1d.hex_90.Thm_DynApproxIdx_Main_native_ready_rejected_query_from_live
import Theorems.hex_07.hex_b5.Thm_DynApproxIdx_Main_native_bounded_fallback_input_from_live
import Theorems.hex_06.hex_cd.Thm_DynApproxIdx_Main_native_bounded_fallback_query_ram_safe_from_ready

namespace DynApproxIdx.Main
open RangeTree.RAM SignatureArena
open NativeBoundedFallbackQueryRAMSafeFromLive
open NativeFallbackEditFrame (base)

private theorem rootBound {B R top p : ℕ} {s : NatState} {x : Option SignatureArena.Bin}
    (r : NativeLetterIngress.rootAt B R top s p x) : p ≤ top := by
  cases x with
  | none => change p=0 at r; omega
  | some b => unfold NativeLetterIngress.rootAt placed at r; have := r.2.1; omega

theorem solution_impl : Spec := by
  intro R U inv B top k t L old T P tail κ s u live topInv lenK pRaw short kFit pathFit
    uIn u0 u4 u5 u6 heap
  have cutoffLe : NativeBoundedFallbackQueryInput.cutoff κ T.length k ≤ T.length+k := by
    unfold NativeBoundedFallbackQueryInput.cutoff
    by_cases h : ShortWindow.canEdit κ <;> simp [h] <;> omega
  have pLength : P.length<U := lt_of_le_of_lt (short.trans cutoffLe) lenK
  have tLength : T.length<U := by omega
  have UltR : U<R := by
    have scratchRoom := live.scale.2.2
    unfold NativeEnterRejectedMode.scratch at scratchRoom
    omega
  have rootAtLive : NativeLetterIngress.rootAt B R top s (s.mem FixedScaleController.directory)
      (old.map SignatureArena.encode) := live.tree.1
  have ready := native_ready_rejected_query_from_live R U inv B top k t L old T P tail κ s u
    live topInv tLength pLength rootAtLive kFit pathFit pRaw uIn u0 u4 u5 u6 heap
  have rootBelow : s.mem FixedScaleController.directory ≤ top := rootBound live.tree.1
  have rootFit : s.mem FixedScaleController.directory<R := by
    have scratchRoom := live.scale.2.2
    unfold NativeEnterRejectedMode.scratch at scratchRoom
    omega
  have input := native_bounded_fallback_input_from_live R U inv B top k t L old T P tail κ s u
    live topInv (by omega) pRaw (pLength.trans UltR) kFit rootFit uIn u0 u4 u5 u6 heap
  exact native_bounded_fallback_query_ram_safe_from_ready R U B top inv
    (s.mem FixedScaleController.directory) k base (old.map SignatureArena.encode) L P T tail κ u
    ready input
end DynApproxIdx.Main

open DynApproxIdx.Main
theorem solution : DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafeFromLive.Spec := DynApproxIdx.Main.solution_impl
