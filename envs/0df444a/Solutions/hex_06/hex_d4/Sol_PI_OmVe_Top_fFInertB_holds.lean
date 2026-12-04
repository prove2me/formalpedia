-- Prove2me | solution 1 for PI.OmVe.Top.fFInertB_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:07:43.23504+00:00
-- url     : https://prove2.me/submissions/eb34d25c-8120-4361-9cf6-6e657bb6c095

import Mathlib
import Definitions.hex_ab.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHoldsAlt
import Definitions.hex_ad.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFSplitBHolds
import Definitions.hex_59.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHolds
import Theorems.hex_ca.hex_0f.Thm_PI_OmVe_fFInertB_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.OmVe PI.OmVe.Top
namespace PI.OmVe.Top
theorem _root_.solution : PI.OmVd.FFInertB := PI.OmVe.fFInertB_holds
end PI.OmVe.Top
