-- Prove2me | Definitions.hex_e2.hex_1e.Def_DynApproxIdx_Main_NativeGoodPreparedBufferSeparation
-- name    : DynApproxIdx_Main_NativeGoodPreparedBufferSeparation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T13:32:04.772487+00:00
-- url     : https://prove2.me/theorems/e21e9400-74ba-576e-b9d1-2d323a2492b0
-- title:
--   Ingress buffers are beyond parse scratch when arena sizes are separated
-- statement:
--   Let the parse arena have size $U$ and the fallback allocation have size $V$. When $U+1\le V$, the ingress middle buffer at $69V+8$ lies far enough above the parse scratch region beginning at $69U$ to satisfy the fringe separation bound $69U+67\le (69V+8)-3$. This is the coordinate condition required by the level-zero patch input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal coordinate lemma for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode
import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativeGoodPreparedBufferSeparation
open NativeEnterRejectedMode DualPatchFringes

/-- If the fallback allocation is at least one arena unit larger than the parse arena,
the prepared ingress buffers lie beyond the parser's reserved fringe scratch region. -/
def Spec : Prop :=
  ∀ (parseU fallbackU : ℕ), parseU + 1 ≤ fallbackU →
    DualPatchFringes.scratch parseU + 67 ≤ NativeEnterRejectedMode.middle fallbackU - 3 ∧
    DualPatchFringes.scratch parseU + 67 ≤ NativeEnterRejectedMode.middle fallbackU - 3

end DynApproxIdx.Main.NativeGoodPreparedBufferSeparation


