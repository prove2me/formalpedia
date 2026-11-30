-- Prove2me | solution 1 for GlobalTheory.EulerSum.ofFinset_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:14.338641+00:00
-- url     : https://prove2.me/submissions/830c6f27-3ed0-45d7-bc0a-1d5672fd457a

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_af.hex_c6.Thm_GlobalTheory_EulerSum_ofFinset_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.EulerSum
variable {I X : Type} [Zero X]
namespace GlobalTheory.EulerSum
theorem _root_.solution (S : Finset I) : Function.Injective (ofFinset (X := X) S) := by
  intro y z h; funext i; rw [← ofFinset_apply S y i, ← ofFinset_apply S z i, h]
end GlobalTheory.EulerSum
