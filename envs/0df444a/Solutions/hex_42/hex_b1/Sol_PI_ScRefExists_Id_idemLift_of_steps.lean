-- Prove2me | solution 1 for PI.ScRefExists.Id.idemLift_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:48.973052+00:00
-- url     : https://prove2.me/submissions/729d64ae-a6f2-4e20-aed2-314b143dd62d

import Mathlib
import Definitions.hex_03.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_Development
import Definitions.hex_6c.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_IdemLiftOfSteps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S IsDedekindDomain
open scoped TensorProduct
open PI PI.ScRefExists PI.ScRefExists.Id
namespace PI.ScRefExists.Id
theorem _root_.solution (h1 : LocIdem) (h2 : AdOfLoc) (h3 : FixInt) (h4 : TenStep) :
    PI.ScRefExists.Sk.IdemLift := h4 (h2 h1) h3
end PI.ScRefExists.Id
