-- Prove2me | solution 1 for minor_span_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:25.328881+00:00
-- url     : https://prove2.me/submissions/307a9a7f-73bb-481a-aad1-70500d957c46

import Mathlib
import Definitions.hex_04.hex_40.Def_Formalism_PeriodIntegrals_MinorSpanCompl
import Definitions.hex_c7.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinorSpanComplement_RenameInitMinor
import Definitions.hex_a2.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MinorSpanCompl
import Theorems.hex_32.hex_0d.Thm_PI_MSC_minorSpanCompl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.MinorSpanCompl := PI.MSC.minorSpanCompl
