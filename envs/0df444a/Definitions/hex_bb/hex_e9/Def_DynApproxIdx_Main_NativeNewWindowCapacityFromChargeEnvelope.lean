-- Prove2me | Definitions.hex_bb.hex_e9.Def_DynApproxIdx_Main_NativeNewWindowCapacityFromChargeEnvelope
-- name    : DynApproxIdx_Main_NativeNewWindowCapacityFromChargeEnvelope
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T23:21:14.346024+00:00
-- url     : https://prove2.me/theorems/bbe90549-63e6-522d-a53d-e81557a6261f
-- title:
--   Fallback gap reserves room for post-publication names
-- statement:
--   If the updated table top is below the parse scale, the fallback scale is at least one larger, and the complete hierarchy's name charge is at most 68 times the parse scale, then the updated top plus any individual charge lies below the prepared source for a one-fragment lower boundary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Arithmetic consequence of NativeEnterRejectedMode.middle and the one-fragment source layout.

import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode
import Definitions.hex_e6.hex_bb.Def_DynApproxIdx_Main_NativeRunBoundaries

namespace DynApproxIdx.Main.NativeNewWindowCapacityFromChargeEnvelope
open NativeEnterRejectedMode DynApproxIdx.Main.NativeRunBoundaries

/-- A one-scale fallback gap absorbs the old updated top plus an individual charge whenever
the complete hierarchy's charge is at most 68 times the parse scale. -/
def Spec : Prop :=
  ∀ (parseU fallbackU top words : ℕ) (lower : DynApproxIdx.Main.NativeRunBoundaries.Edge)
    (totalCharge individualCharge : ℕ),
    parseU + 1 ≤ fallbackU → lower.toList.length ≤ 1 →
    top + words ≤ parseU → totalCharge ≤ 68*parseU → individualCharge ≤ totalCharge →
    top + words + individualCharge < middle fallbackU - 3*lower.toList.length

end DynApproxIdx.Main.NativeNewWindowCapacityFromChargeEnvelope


