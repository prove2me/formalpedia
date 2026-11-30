-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.aaI_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:40:40.895721+00:00
-- url     : https://prove2.me/submissions/d92f545e-2c2f-4aa1-a4e3-a0df563e83ed

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_94.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralHeckeForms
import Definitions.hex_87.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordLInjective
import Theorems.hex_b3.hex_d2.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_ddS_ne_zero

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
variable (D : D7)
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (a : Fin D.R.rS) : aaI D a ≠ 0 := by
  unfold aaI
  exact zpow_ne_zero _ (ddS_ne_zero D)
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
