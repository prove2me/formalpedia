-- Prove2me | solution 1 for UpperTheory.Esk.Fin0Aux.lam_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:00.383781+00:00
-- url     : https://prove2.me/submissions/a7801c98-4b76-4d8c-a018-67caa800d6aa

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.Fin0Aux
namespace UpperTheory.Esk.Fin0Aux
theorem _root_.solution {J : Type} (S : Finset (J → ℂ)) (a : (J → ℂ) → ℂ) (g : (J → ℂ) → ℂ) :
    lam S a g = ∑ s ∈ S, a s * g s := by
  simp [lam, LinearMap.sum_apply]
end UpperTheory.Esk.Fin0Aux
