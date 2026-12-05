-- Prove2me | solution 1 for GlobalTheory.T.OperatorStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:50:04.894169+00:00
-- url     : https://prove2.me/submissions/5f819b82-51ec-4eb0-9965-4900a704022d

import Mathlib
import Definitions.hex_99.hex_88.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OperatorStatement
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d0.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OperatorStatementStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_50.hex_28.Thm_GlobalTheory_CompanionTheory_RgFl_stOp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : StOp := by
  first | exact @GlobalTheory.CompanionTheory.RgFl.stOp | exact GlobalTheory.CompanionTheory.RgFl.stOp | (intros; apply GlobalTheory.CompanionTheory.RgFl.stOp <;> assumption)
end _root_.GlobalTheory.T
