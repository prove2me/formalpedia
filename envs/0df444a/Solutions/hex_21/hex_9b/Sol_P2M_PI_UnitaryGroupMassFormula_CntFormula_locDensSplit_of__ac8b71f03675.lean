-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_CntFormula_locDensSplit_of__ac8b71f03675
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:33:27.518245+00:00
-- url     : https://prove2.me/submissions/ae0dc724-23a9-4b87-8754-b75825bd6d97

import Mathlib
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
import Definitions.hex_86.hex_38.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensSplit
import Definitions.hex_72.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGS
import Theorems.hex_13.hex_a9.Thm_PI_UnitaryGroupMassFormula_CntFormula_locDensSplit_of
import Theorems.hex_67.hex_df.Thm_PI_UnitaryGroupMassFormula_CntFormula_splitCount_of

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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (hO : OSplit) (hC : CoordData) (hB : CountBij) : LocDensSplit := locDensSplit_of (splitCount_of hO hC hB)
end PI.UnitaryGroupMassFormula.CntFormula
