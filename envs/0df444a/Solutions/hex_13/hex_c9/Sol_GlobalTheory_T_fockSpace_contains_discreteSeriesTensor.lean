-- Prove2me | solution 1 for GlobalTheory.T.fockSpace_contains_discreteSeriesTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:30:57.030149+00:00
-- url     : https://prove2.me/submissions/079d5445-7ec1-41e2-a081-6a9ce2fbe3ae

import Mathlib
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSpaceContainsDiscreteSeriesTensor
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSpaceContainsDiscreteSeriesTensorStatement
import Theorems.hex_60.hex_09.Thm_GlobalTheory_FockTensor_fock_contains_tensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ X : ProvA, admH1 X → admH2 X → DiscreteSeriesBlattner X → DiscreteSeriesPositivity X → admQ5 X → CoverHaarIntegration X → admQ7 → admQ8 → ArchimedeanRallisFirst X → ArchimedeanRallisSecond X := by
  first | exact @GlobalTheory.FockTensor.fock_contains_tensor | exact GlobalTheory.FockTensor.fock_contains_tensor | (intros; apply GlobalTheory.FockTensor.fock_contains_tensor <;> assumption)
end _root_.GlobalTheory.T
