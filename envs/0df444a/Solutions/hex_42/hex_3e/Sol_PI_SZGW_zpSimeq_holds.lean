-- Prove2me | solution 1 for PI.SZGW.zpSimeq_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T10:29:15.28848+00:00
-- url     : https://prove2.me/submissions/38dcb96e-ab8a-453f-b27b-c3ea5d92047c

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Definitions.hex_dd.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_IsClosedSimeqZero
import Theorems.hex_73.hex_9e.Thm_PI_SZGW_isClosed_simeq_zero
import Theorems.hex_00.hex_c5.Thm_PI_BeDiagZp_ContPf_zc_continuous
import Theorems.hex_0a.hex_31.Thm_PI_BeDiagZp_ContPf_zc_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.SZGW
open PI.BeDiagZp.ContPf
namespace PI.SZGW
theorem _root_.solution : ZpSimeq := by
  intro p _ σ G hG hN c
  have hcl' := (isClosed_simeq_zero hG).preimage zc_continuous
  refine PadicInt.denseRange_natCast.induction_on c hcl' ?_
  intro k
  show PI.BeDiagZp.Simeq _ _
  rw [zc_natCast]
  exact hN k
end PI.SZGW
