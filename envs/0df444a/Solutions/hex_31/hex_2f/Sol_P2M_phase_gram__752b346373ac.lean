-- Prove2me | solution 1 for P2M_phase_gram__752b346373ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:15:33.275864+00:00
-- url     : https://prove2.me/submissions/78332789-9ad0-4a1d-ae51-9320d22abb88

import Mathlib
import Definitions.hex_ed.hex_b4.Def_Formalism_PeriodIntegrals_FglGram
import Definitions.hex_30.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_Assemble
import Definitions.hex_31.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_Expand
import Definitions.hex_48.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhGram
import Theorems.hex_9a.hex_c6.Thm_PI_UnitaryGroupMassFormula_PhGram_gram_bilinear_expansion
import Theorems.hex_fa.hex_fb.Thm_PI_UnitaryGroupMassFormula_PhGram_gram_sum_first_variable
import Theorems.hex_f7.hex_1a.Thm_PI_UnitaryGroupMassFormula_PhGram_phGram_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.FglGram.PhGram :=
  PI.UnitaryGroupMassFormula.PhGram.phGram_of_steps PI.UnitaryGroupMassFormula.PhGram.gram_bilinear_expansion PI.UnitaryGroupMassFormula.PhGram.gram_sum_first_variable
