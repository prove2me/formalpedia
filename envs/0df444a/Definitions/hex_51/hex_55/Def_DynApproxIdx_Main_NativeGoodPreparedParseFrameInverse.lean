-- Prove2me | Definitions.hex_51.hex_55.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameInverse
-- name    : DynApproxIdx_Main_NativeGoodPreparedParseFrameInverse
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T13:42:01.120047+00:00
-- url     : https://prove2.me/theorems/51550efe-6b2b-5250-87e2-513747323617
-- title:
--   The fallback inverse plane clears the standard companion plane
-- statement:
--   If the fallback allocation is at least one unit larger than the parse arena, the inverse pointer required by the fallback live invariant lies beyond every standard parse companion record.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_1b.hex_49.Def_DynApproxIdx_Main_NativeGoodCanonicalTextImage

namespace DynApproxIdx.Main.NativeGoodPreparedParseFrameInverse
open NativeGoodCanonicalTextImage NativeRejectedLive NativeEnterRejectedMode

/-- The fallback inverse plane begins beyond the standard companion records when its
allocation is at least one unit larger than the parse arena. -/
def Spec : Prop :=
  ∀ (w sc M X E N C : ℕ) (ts : List ℕ) (m : ℕ → BitVec w)
    (fw : FallbackWitness sc M X E N C ts m) (parseU : ℕ),
    parseU + 1 ≤ fw.U → 66 * parseU + 32 ≤ fw.inv

end DynApproxIdx.Main.NativeGoodPreparedParseFrameInverse


