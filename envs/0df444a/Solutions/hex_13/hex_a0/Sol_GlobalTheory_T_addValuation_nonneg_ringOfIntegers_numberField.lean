-- Prove2me | solution 1 for GlobalTheory.T.addValuation_nonneg_ringOfIntegers_numberField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:29:38.828958+00:00
-- url     : https://prove2.me/submissions/4d55a0ff-dcc2-4913-bed7-388ed690932a

import Mathlib
import Definitions.hex_dc.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddValuationNonnegRingOfIntegersNumberField
import Mathlib
import Definitions.hex_37.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddValuationNonnegRingOfIntegersNumberFieldStatement
import Theorems.hex_c6.hex_e1.Thm_GlobalTheory_addValuation_nonneg_of_ringOfIntegers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (v : AddValuation L (WithTop ℤ)) (a : 𝓞 L), 0 ≤ v (a : L) := by
  first | exact @GlobalTheory.addValuation_nonneg_of_ringOfIntegers | exact GlobalTheory.addValuation_nonneg_of_ringOfIntegers | (intros; apply GlobalTheory.addValuation_nonneg_of_ringOfIntegers <;> assumption)
end _root_.GlobalTheory.T
