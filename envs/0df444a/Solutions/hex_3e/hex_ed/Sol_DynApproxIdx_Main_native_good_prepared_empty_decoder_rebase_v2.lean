-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_empty_decoder_rebase_v2
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T04:56:45.015577+00:00
-- url     : https://prove2.me/submissions/520e4c50-7a42-4c9c-b588-732b1de03729

import Definitions.hex_1a.hex_e5.Def_DynApproxIdx_Main_NativeGoodPreparedEmptyDecoderRebase
import Theorems.hex_75.hex_ed.Thm_DynApproxIdx_Main_native_good_prepared_decoder_rebase

open DynApproxIdx.Main
open NativeGoodPreparedEmptyDecoderRebase NativeGoodPreparedDecoderRebase
open NativeParseLevelsNoLetter NativeEditFringes DualPatchFringes

theorem solution : NativeGoodPreparedEmptyDecoderRebase.Spec := by
  intro ops arenas D H top U rows xs dones decs names state L' id char hImage hEmpty hprefix hnamed
  have hcanonical : ∀ x, x ∈ ([] : List ParseSymbol) → names 0 x = ([] : List ParseSymbol).idxOf x := by
    intro x hx
    simp at hx
  have hcovered : ∀ t, t ∈ xs 0 → ∀ q,
      NativeGoodPreparedDecoderRebase.Uses q (SignatureArena.encode t) → decs 0 q ∈ ([] : List ParseSymbol) := by
    intro t ht q hq
    rw [hEmpty] at ht
    simp at ht
  exact native_good_prepared_decoder_rebase ops arenas D H top U rows xs dones decs names state
    [] L' id char hImage (by simpa using hprefix) hcanonical hcovered hnamed
