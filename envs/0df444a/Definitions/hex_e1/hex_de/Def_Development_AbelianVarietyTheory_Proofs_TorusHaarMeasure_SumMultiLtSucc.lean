-- Prove2me | Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumMultiLtSucc
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumMultiLtSucc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T16:28:10.815811+00:00
-- url     : https://prove2.me/theorems/e1defbb3-000c-4a97-8ee2-1f0fdaebd21c
-- title:
--   Sum Multi Lt Succ
-- statement:
--   Definitions and structural lemmas for Sum Multi Lt Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SumMultiLtSucc.lean

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_c9.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_PointwiseNormConstantSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.JetsPure
open Filter Asymptotics
end GlobalTheory.JetsPure


