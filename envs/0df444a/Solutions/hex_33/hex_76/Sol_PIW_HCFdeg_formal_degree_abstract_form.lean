-- Prove2me | solution 1 for PIW.HCFdeg.formal_degree_abstract_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T12:15:48.261081+00:00
-- url     : https://prove2.me/submissions/f0f324bd-136c-48b2-ab47-7305ee8d0067

import Mathlib
import Definitions.hex_59.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Partial
import Definitions.hex_aa.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_CommuteStar
import Definitions.hex_6f.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_ContinuousToL2Map
import Definitions.hex_76.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_IntegrableCf
import Definitions.hex_b0.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Unimod
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Theorems.hex_53.hex_19.Thm_PIW_HCFdeg_formal_degree_of_schur_unimodular
import Theorems.hex_3d.hex_3c.Thm_PIW_HCFdeg_stBdd
import Theorems.hex_7a.hex_70.Thm_PIW_HCFdeg_stOrthOf
import Theorems.hex_62.hex_b9.Thm_PIW_HCFdeg_stSchur
import Theorems.hex_43.hex_2d.Thm_PIW_HCFdeg_stUnimod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.HCFdeg
namespace PIW.HCFdeg
theorem _root_.solution : StableSubspaceMobius := formal_degree_of_schur_unimodular stSchur stBdd stOrthOf stUnimod
end PIW.HCFdeg
