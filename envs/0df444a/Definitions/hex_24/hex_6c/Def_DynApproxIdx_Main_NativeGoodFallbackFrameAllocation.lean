-- Prove2me | Definitions.hex_24.hex_6c.Def_DynApproxIdx_Main_NativeGoodFallbackFrameAllocation
-- name    : DynApproxIdx_Main_NativeGoodFallbackFrameAllocation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T20:01:51.757876+00:00
-- url     : https://prove2.me/theorems/246c1050-b00f-5074-91e2-1bcef66c466f
-- title:
--   Choose fallback heap space above the parse companion region
-- statement:
--   For any parse arena size and remaining operation budget, choose a larger fallback arena and an initial fallback heap cursor above the parse companion region, while retaining room for all remaining per-operation allocations.
-- source:
--   A layout consequence for the native fixed-scale handler interface, derived from the arena width formula in Definitions.Def_DynApproxIdx_Main_NativeEnterRejectedMode.

import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main.NativeGoodFallbackFrameAllocation
open NativeEnterRejectedMode

/-- Choose the fallback arena and its initial cursor so the raw fallback heap starts above the
parse-level companion region, while retaining room for all remaining per-operation allocations. -/
def Spec : Prop :=
  ∀ (parseU remaining perOp : ℕ),
    160 ≤ parseU →
    let fallbackU := parseU + remaining * perOp + 1
    let top := 66 * parseU + 32
    parseU + 1 ≤ fallbackU ∧
    66 * parseU + 32 ≤ top ∧
    top + remaining * perOp ≤ width fallbackU

end DynApproxIdx.Main.NativeGoodFallbackFrameAllocation


