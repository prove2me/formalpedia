-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.residue_field_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:39:02.234112+00:00
-- url     : https://prove2.me/submissions/db06a93d-7ab4-4438-a3c5-8cd18d06a227

import Mathlib
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_27.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResidueFieldCard
import Theorems.hex_75.hex_9d.Thm_PI_UnitaryGroupMassFormula_CntFormula_resCard_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : ResCard := fun D p => resCard_loc _
end PI.UnitaryGroupMassFormula.CntFormula
