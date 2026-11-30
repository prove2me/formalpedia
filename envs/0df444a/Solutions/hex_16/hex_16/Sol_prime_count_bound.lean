-- Prove2me | solution 1 for prime_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:34.033048+00:00
-- url     : https://prove2.me/submissions/7cb6cef2-ff41-45ed-bb5a-030bd1484768

import Mathlib
import Definitions.hex_da.hex_69.Def_Formalism_PeriodIntegrals_PrimeCount
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_PsiLowerBoundHolds
import Definitions.hex_3c.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_ChebyshevPrimeBoundsLogFact
import Definitions.hex_71.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_CountSuccLe
import Definitions.hex_d4.hex_2c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimeCount
import Theorems.hex_20.hex_22.Thm_PI_PC_pcLarge_of
import Theorems.hex_77.hex_5d.Thm_PI_PC_pcSmall
import Theorems.hex_69.hex_67.Thm_PI_PC_primeCountBound_of
import Theorems.hex_9a.hex_3d.Thm_PI_PC_psiUpperBound_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.PrimeCountBound :=
  PI.PC.primeCountBound_of 131072 (PI.PC.pcLarge_of PI.PC.psiUpperBound_holds) PI.PC.pcSmall
