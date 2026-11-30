-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rs_X_le_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:36:31.389834+00:00
-- url     : https://prove2.me/submissions/f8f43e85-00cb-4a57-b52a-ef590aa783ab

import Mathlib
import Definitions.hex_eb.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_PartnerVectorExists
import Definitions.hex_c9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RsMemPerpIff
import Theorems.hex_04.hex_5d.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_hT_e_X
import Theorems.hex_a4.hex_da.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_mem_perp_iff__aa440d6fb165

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution : F0.X ≤ perpS (VS D) F0.X := fun x hx =>
  (rs_mem_perp_iff' D F0 x).2 fun a => rs_hT_e_X D F0 a hx
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
