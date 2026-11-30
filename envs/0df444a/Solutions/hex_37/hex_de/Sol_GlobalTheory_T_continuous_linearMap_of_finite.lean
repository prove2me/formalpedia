-- Prove2me | solution 1 for GlobalTheory.T.continuous_linearMap_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:31:50.763504+00:00
-- url     : https://prove2.me/submissions/19b714bc-d421-41a6-97b8-32a4eaa0314a

import Mathlib
import Definitions.hex_da.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearMapContinuousOfCompactSpaceOfFinite
import Mathlib
import Definitions.hex_ed.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearMapContinuousOfCompactSpaceOfFiniteStatement
import Theorems.hex_64.hex_57.Thm_GlobalTheory_linearMap_continuous_of_compactSpace_of_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] [TopologicalSpace O] [CompactSpace O] {M M' : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul O M] [T2Space M] [Module.Finite O M] [AddCommGroup M'] [Module O M'] [TopologicalSpace M'] [IsTopologicalAddGroup M'] [ContinuousSMul O M'] (f : M →ₗ[O] M'), Continuous f := by
  first | exact @GlobalTheory.linearMap_continuous_of_compactSpace_of_finite | exact GlobalTheory.linearMap_continuous_of_compactSpace_of_finite | (intros; apply GlobalTheory.linearMap_continuous_of_compactSpace_of_finite <;> assumption)
end _root_.GlobalTheory.T
