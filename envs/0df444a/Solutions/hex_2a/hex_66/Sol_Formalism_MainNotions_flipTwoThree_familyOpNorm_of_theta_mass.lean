-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.familyOpNorm_of_theta_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:34:06.559287+00:00
-- url     : https://prove2.me/submissions/af58cd8f-45ff-4860-8bd3-4fca3e8741ec

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_04.hex_b2.Thm_Formalism_MainNotions_flipTwoThree_familyOpNorm_of_sup
import Theorems.hex_1a.hex_7c.Thm_Formalism_MainNotions_flipTwoThree_familySupBound_holds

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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h2 : admF2 Fm) (h1 : ConclusionF1 Fm) : ConclusionF2 Fm := by
  exact familyOpNorm_of_sup Fm (familySupBound_holds Fm) h2 h1
end Formalism.MainNotions.flipTwoThree
