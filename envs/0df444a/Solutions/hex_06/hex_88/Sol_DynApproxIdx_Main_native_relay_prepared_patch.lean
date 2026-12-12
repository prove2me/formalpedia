-- Prove2me | solution 1 for DynApproxIdx.Main.native_relay_prepared_patch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T05:27:57.891383+00:00
-- url     : https://prove2.me/submissions/890ed5e1-9f7a-4944-bac2-e2af68dd4565

import Definitions.hex_40.hex_0f.Def_DynApproxIdx_Main_NativeRelayPreparedPatch
import Theorems.hex_93.hex_8e.Thm_DynApproxIdx_Main_native_relay_prepared_windows

open DynApproxIdx.Main NativeRelayPreparedPatch NativeRelayPreparedWindows
open NativeStartEditDirectory NativeLetterIngress NativeNumericFormation
open NativePatchRelay
open NumericParsePass
open RangeTree.RAM

theorem solution : NativeRelayPreparedPatch.Spec := by
  intro R B top wb bo bn row rb i t L e T s u d words L' dst₁ dst₂ prepared
    xs ys loBo loBn loD₁ loD₂ hiBo hiD₁ hiBn hiD₂ sepOld sepNew dstSep dstOldNew dstNewOld fitOld fitNew
  have oldData : wordsAt d.mem bo xs := by
    simpa [xs] using prepared.buffers.2.2.1
  have newData : wordsAt d.mem bn ys := by
    simpa [ys] using prepared.buffers.2.2.2
  obtain ⟨out,run,oldWindow,newWindow,_,_,inEq,outEq⟩ :=
    native_relay_prepared_windows R bo dst₁ bn dst₂ xs ys d
      loBo loD₁ loBn loD₂ hiBo hiD₁ hiBn hiD₂ sepOld sepNew dstSep dstOldNew dstNewOld
      oldData newData fitOld fitNew
  exact ⟨out,run,oldWindow,newWindow,inEq,outEq⟩
