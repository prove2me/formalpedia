-- Prove2me | solution 1 for phiDeriv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T05:34:11.221193+00:00
-- url     : https://prove2.me/submissions/1883ab28-cf03-49c9-9550-538ba522a570

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_39.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PhiDerivative_StarinvDeriv
import Definitions.hex_1e.hex_66.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SwPhiDeriv
import Theorems.hex_bf.hex_33.Thm_PI_SwBig_PhiDerivW_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (hW : PI.SwBig.LongWeylElementSquare) : PI.SwBig.PhiDeriv :=
  fun k r => PI.SwBig.PhiDerivW.main k r hW
