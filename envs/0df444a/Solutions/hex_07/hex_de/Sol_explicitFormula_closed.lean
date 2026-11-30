-- Prove2me | solution 1 for explicitFormula_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:36:38.77319+00:00
-- url     : https://prove2.me/submissions/c2b3f237-4285-476b-84f2-ac2de17c46c1

import Definitions.hex_26.hex_6f.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_AnalyticInputs
import Definitions.hex_8a.hex_94.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ZerosWindow
import Definitions.hex_92.hex_59.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ExplicitFormula
import Definitions.hex_b4.hex_b3.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_ExplicitFormula
import Theorems.hex_63.hex_44.Thm_zerosWindow_closed
import Theorems.hex_02.hex_ff.Thm_chk_discFactor
import Theorems.hex_a1.hex_15.Thm_chk_discLog
import Theorems.hex_63.hex_3b.Thm_chk_lBoundRight
import Theorems.hex_0d.hex_b5.Thm_chk_lInvRight
import Theorems.hex_1c.hex_de.Thm_chk_zetaBoundRight
import Theorems.hex_75.hex_a3.Thm_explicitFormula_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.ExplicitFormula :=
  explicitFormula_of zerosWindow_closed chk_discFactor chk_discLog chk_lBoundRight chk_zetaBoundRight
    chk_lInvRight
