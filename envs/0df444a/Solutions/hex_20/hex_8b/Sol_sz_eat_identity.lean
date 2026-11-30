-- Prove2me | solution 1 for sz_eat_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:59:49.461466+00:00
-- url     : https://prove2.me/submissions/9ddc776d-a193-4795-b360-9d046aad2f0b

import Definitions.hex_f1.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_SizeDel
import Definitions.hex_f2.hex_87.Def_Development_AutomorphicArithmetic_OrbitLabellings_SzEatIFree
import Definitions.hex_45.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SzEatI
import Theorems.hex_89.hex_c7.Thm_PI_SzEatI_W_stepA
import Theorems.hex_93.hex_24.Thm_UpperTheory_G2_szEatI_of_stepA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SzEatI.SzEatI := UpperTheory.G2.szEatI_of_stepA PI.SzEatI.W.stepA
