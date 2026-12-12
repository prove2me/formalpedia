-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_fallback_frame_allocation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T20:04:08.799461+00:00
-- url     : https://prove2.me/submissions/032c6270-d9f3-4db4-b484-2a3e5183c942

import Definitions.hex_24.hex_6c.Def_DynApproxIdx_Main_NativeGoodFallbackFrameAllocation

open DynApproxIdx.Main.NativeEnterRejectedMode

theorem solution : DynApproxIdx.Main.NativeGoodFallbackFrameAllocation.Spec := by
  intro parseU remaining perOp hparse
  change parseU + 1 ≤ parseU + remaining * perOp + 1 ∧
    66 * parseU + 32 ≤ 66 * parseU + 32 ∧
    66 * parseU + 32 + remaining * perOp ≤ 68 * (parseU + remaining * perOp + 1)
  omega
