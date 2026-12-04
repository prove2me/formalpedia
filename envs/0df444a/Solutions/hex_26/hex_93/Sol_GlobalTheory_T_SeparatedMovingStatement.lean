-- Prove2me | solution 1 for GlobalTheory.T.SeparatedMovingStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:30:02.57502+00:00
-- url     : https://prove2.me/submissions/5da15c57-5cb4-4f3a-850c-8c14602be112

import Mathlib
import Definitions.hex_5c.hex_53.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SeparatedMovingStatement
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_37.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SeparatedMovingStatementStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1b.hex_fb.Thm_GlobalTheory_CompanionTheory_RgFl_stSepMove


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
theorem _root_.solution : StSepMove := by
  first | exact @GlobalTheory.CompanionTheory.RgFl.stSepMove | exact GlobalTheory.CompanionTheory.RgFl.stSepMove | (intros; apply GlobalTheory.CompanionTheory.RgFl.stSepMove <;> assumption)
end _root_.GlobalTheory.T
