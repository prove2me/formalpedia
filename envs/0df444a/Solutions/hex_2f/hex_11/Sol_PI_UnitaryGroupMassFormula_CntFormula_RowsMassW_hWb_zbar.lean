-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hWb_zbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:41.580512+00:00
-- url     : https://prove2.me/submissions/aa6c0484-2384-460b-bc35-e7c1fb8c1d13

import Mathlib
import Definitions.hex_7b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeSameGenus
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
import Theorems.hex_0f.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hWb_mk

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
theorem _root_.solution : hWb D F0 (zbar D F0) (zbar D F0) = -T := by
  rw [zbar, hWb_mk]
  exact F0.z_norm
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
