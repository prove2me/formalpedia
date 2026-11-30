-- Prove2me | solution 1 for PI.Dv.Tr.degPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:28:35.3395+00:00
-- url     : https://prove2.me/submissions/d2d61a58-5bde-4afe-bb95-3ca06c017912

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_e8.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_TraceFormulaOfRankDegree
import Definitions.hex_be.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_CharacteristicPolynomialCompatibility
import Definitions.hex_f7.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_NormAtAddLe
import Definitions.hex_4e.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegTop
import Definitions.hex_25.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_RankIdentity
import Definitions.hex_4d.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_PerSLat
import Definitions.hex_8e.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DvTransferMain
import Theorems.hex_78.hex_14.Thm_PI_Dv_Tr_degPart_of
import Theorems.hex_60.hex_01.Thm_PI_Dv_Tr_perSBound
import Theorems.hex_e7.hex_bf.Thm_PI_Dv_Tr_splitBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.Dv PI.Dv.Tr
namespace PI.Dv.Tr
theorem _root_.solution : DegPart := degPart_of splitBound perSBound
end PI.Dv.Tr
