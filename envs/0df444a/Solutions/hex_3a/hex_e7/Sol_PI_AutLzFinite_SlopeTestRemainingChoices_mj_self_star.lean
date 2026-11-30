-- Prove2me | solution 1 for PI.AutLzFinite.SlopeTestRemainingChoices.mj_self_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T09:36:47.818097+00:00
-- url     : https://prove2.me/submissions/fa81c061-7ea4-4b3d-879b-c2aeb9cb5ca0

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_2b.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismFiniteness_MulVecMapInjective
import Definitions.hex_b4.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismFiniteness_MjSmulRight
import Theorems.hex_5c.hex_49.Thm_PI_AutLzFinite_SlopeTestRemainingChoices_mj_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AutLzFinite PI.AutLzFinite.SlopeTestRemainingChoices
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
variable {S}
namespace PI.AutLzFinite.SlopeTestRemainingChoices
theorem _root_.solution (z x : S.V) : star (mj S z x x) = mj S z x x := (mj_swap z x x).symm
end PI.AutLzFinite.SlopeTestRemainingChoices
