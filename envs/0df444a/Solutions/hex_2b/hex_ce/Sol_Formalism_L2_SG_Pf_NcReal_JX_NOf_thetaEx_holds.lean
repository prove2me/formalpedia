-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.thetaEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:10:51.531603+00:00
-- url     : https://prove2.me/submissions/905a6ac4-e066-47db-9dd7-d47153384403

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibCut
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_4d.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibFibT
import Theorems.hex_f0.hex_21.Thm_P2M_Formalism_BasicNotions_Examples__conj_bE_1b7792543d69
import Theorems.hex_95.hex_38.Thm_P2M_Formalism_BasicNotions_Examples__conj_half_fd73dbaccdef
import Theorems.hex_cd.hex_91.Thm_P2M_Formalism_BasicNotions_Examples__isIntegral_halfB_ddb84c385864


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf
theorem _root_.solution : ThetaEx := by
  intro D
  refine ⟨(1 + D.host.sqd) / 2, Formalism.BasicNotions.Examples₂.isIntegral_halfB D.host, ?_⟩
  rw [Formalism.BasicNotions.Examples₂.conj_half, Formalism.BasicNotions.Examples₂.conj_bE]
  ring
end Formalism.L2.SG.Pf.NcReal.JX.NOf
