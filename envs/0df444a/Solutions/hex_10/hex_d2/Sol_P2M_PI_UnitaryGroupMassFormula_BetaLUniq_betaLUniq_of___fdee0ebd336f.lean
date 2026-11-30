-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of___fdee0ebd336f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:49.692971+00:00
-- url     : https://prove2.me/submissions/7a45790f-93cd-45af-922e-fce6913ab3ba

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
import Theorems.hex_28.hex_24.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_line_reduction_holds
import Theorems.hex_6f.hex_1b.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of__64bb3e6431f4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.BetaLUniq
theorem _root_.solution (h1 : GramNondeg) (h2 : AgreeOnH) (h3 : WAniso) (h5 : EigenvalueLastLineOne) :
    PI.BetaLUniq := betaLUniq_of' h1 h2 h3 line_reduction_holds h5
end PI.UnitaryGroupMassFormula.BetaLUniq
