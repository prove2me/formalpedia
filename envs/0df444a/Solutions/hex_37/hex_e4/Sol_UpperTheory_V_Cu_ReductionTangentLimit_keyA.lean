-- Prove2me | solution 1 for UpperTheory.V.Cu.ReductionTangentLimit.keyA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:29.053692+00:00
-- url     : https://prove2.me/submissions/013bb36e-c6fc-4633-ac79-87e392254f95

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_97.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanFlow
import Definitions.hex_a8.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PRedTanA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Cu
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.ReductionTangentLimit
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000
namespace UpperTheory.V.Cu.ReductionTangentLimit
theorem _root_.solution : ∀ S ∈ redTypes, (-wPs ∈ S ∨ (-wBe ∈ S ∧ -wTh ∈ S ∧ S ≠ yY)) → ∃ i₀ j₀ : Fin 4, wt i₀ j₀ ∈ oddRoots ∧
    (i₀ = 0 ∧ j₀ = 3 ∨ wt 0 3 ∉ S) ∧ (i₀ = 1 ∧ j₀ = 2 ∨ wt 1 2 ∉ S) ∧
    ((i₀ = 0 ∧ j₀ = 1 ∨ wt 0 1 ∉ S) ∨ (i₀ = 1 ∧ j₀ = 0 ∨ wt 1 0 ∉ S)) := by
  decide
end UpperTheory.V.Cu.ReductionTangentLimit
