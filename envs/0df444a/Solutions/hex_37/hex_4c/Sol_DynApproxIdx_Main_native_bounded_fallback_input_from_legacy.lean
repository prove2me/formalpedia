-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_input_from_legacy
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T17:45:31.383196+00:00
-- url     : https://prove2.me/submissions/87ff1dba-b203-4457-9303-88e09ba2b813

import Definitions.hex_58.hex_27.Def_DynApproxIdx_Main_NativeBoundedFallbackInputFromLegacy

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeFallbackQueryInput (Input)
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input cutoff)

theorem solution : NativeBoundedFallbackInputFromLegacy.Spec := by
  intro R frame a b tmp root inv k n κ P tail s old short bufferRange cutoffRange
  refine ⟨old.frameBounds,old.buffer.1,bufferRange,old.config,old.encoded,old.values,old.dataIn,old.letters,?_,cutoffRange⟩
  omega
