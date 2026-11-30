-- Prove2me | solution 1 for unitNormRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:24.430355+00:00
-- url     : https://prove2.me/submissions/9dbf68d7-2559-4e03-aa39-d26972d538c2

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_78.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitNormRoot_UnitNormRootMain
import Definitions.hex_ae.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitNormRoot
import Theorems.hex_05.hex_85.Thm_PI_UnitNormRootW_unitNormRoot_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (E : Type) [Field E] [NumberField E] [StarRing E] : Formalism.L2.SG.IdCell.NormRoot E :=
  PI.UnitNormRootW.unitNormRoot_main
