-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.antitone_natWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:10:48.711376+00:00
-- url     : https://prove2.me/submissions/cb8c5099-2790-4f57-bd62-c3e1bf168b93

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV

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
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {N : ℕ} (lam : DomWeight N) : Antitone lam.natW := by
  intro i j h
  exact Int.toNat_le_toNat (sub_le_sub_right (lam.anti h) _)
end Formalism.MainNotions.flipTwoThree
