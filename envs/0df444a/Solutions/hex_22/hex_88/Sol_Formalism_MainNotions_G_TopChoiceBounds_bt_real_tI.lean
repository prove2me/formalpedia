-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_real_tI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:47.566142+00:00
-- url     : https://prove2.me/submissions/176646a8-56f9-418f-b722-6d94ba2cbdbb

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {sm kappaThresholdOne kappaThresholdTwo N N1 v br n' c B : ℝ} (h1 : 0 ≤ kappaThresholdOne) (h2 : 0 ≤ kappaThresholdTwo) (hN : 0 ≤ N)
    (hs : sm ≤ 2 * (N * B)) (hv : N1 * v ≤ 2 * B) (hb : br ≤ B) (h5 : n' * c ≤ N * B) :
    sm + kappaThresholdOne * N * N1 * v + kappaThresholdTwo * N * br + 2 * n' * c ≤ (4 + 2 * kappaThresholdOne + kappaThresholdTwo) * (N * B) := by
  have a1 : kappaThresholdOne * N * (N1 * v) ≤ kappaThresholdOne * N * (2 * B) := mul_le_mul_of_nonneg_left hv (mul_nonneg h1 hN)
  have a2 : kappaThresholdTwo * N * br ≤ kappaThresholdTwo * N * B := mul_le_mul_of_nonneg_left hb (mul_nonneg h2 hN)
  nlinarith
end Formalism.MainNotions.G.TopChoiceBounds
