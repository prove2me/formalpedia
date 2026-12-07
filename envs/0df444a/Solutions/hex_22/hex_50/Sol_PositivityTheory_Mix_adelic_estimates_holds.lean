-- Prove2me | solution 1 for PositivityTheory.Mix.adelic_estimates_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:51:21.381435+00:00
-- url     : https://prove2.me/submissions/ac611fae-069e-4469-b23a-862ee3f9c472

import Definitions.hex_f8.hex_3f.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCGlue
import Definitions.hex_67.hex_23.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCReal
import Definitions.hex_b2.hex_a0.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_TraceNondeg
import Definitions.hex_b5.hex_e8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCPure
import Definitions.hex_6e.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_FiniteAdelicEstimatesHolds
import Definitions.hex_2b.hex_b0.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdelicEstimatesHolds
import Theorems.hex_cf.hex_0c.Thm_PositivityTheory_Mix_adelSt_of
import Theorems.hex_13.hex_ee.Thm_PositivityTheory_Mix_finite_adelic_estimates_holds
import Theorems.hex_4c.hex_4c.Thm_PositivityTheory_Mix_infSt_of
import Theorems.hex_fc.hex_bf.Thm_PositivityTheory_Mix_pure_tensor_estimates_holds
import Theorems.hex_ae.hex_1a.Thm_PositivityTheory_Mix_real_estimates_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.Mix
theorem _root_.solution : PositivityTheory.Mix.AdelSt :=
  PositivityTheory.Mix.adelSt_of PositivityTheory.Mix.pure_tensor_estimates_holds PositivityTheory.Mix.finite_adelic_estimates_holds (PositivityTheory.Mix.infSt_of PositivityTheory.Mix.real_estimates_holds)
end PositivityTheory.Mix
