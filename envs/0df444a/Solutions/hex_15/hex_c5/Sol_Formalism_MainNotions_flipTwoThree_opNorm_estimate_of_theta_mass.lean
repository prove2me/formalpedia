-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.opNorm_estimate_of_theta_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:28:50.656238+00:00
-- url     : https://prove2.me/submissions/ee74e9cb-6597-45cb-865a-ae7345a9a04d

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_0d.hex_ce.Thm_Formalism_MainNotions_flipTwoThree_opNorm_estimate_of_sup_theta_mass
import Theorems.hex_6e.hex_19.Thm_Formalism_MainNotions_flipTwoThree_supBound_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (Cn Cd C1 : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x Cth : ℝ),
    adm2 D Cn Cth x → Conclusion1 D Cn C1 x → Conclusion2 D Cn Cd C x := by
  obtain ⟨C, hC⟩ := opNorm_estimate_of_sup_theta_mass Cn Cd C1
  exact ⟨C, fun D x Cth h2 h1 => hC D x Cth (supBound_holds D) h2 h1⟩
end Formalism.MainNotions.flipTwoThree
