-- Prove2me | Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:53:23.938507+00:00
-- url     : https://prove2.me/theorems/169301ba-a21a-5499-bc2f-d2c838a02006
-- title:
--   Norm Le Of Det
-- statement:
--   Definitions and structural lemmas for Norm Le Of Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/NormLeOfDet.lean

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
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
namespace GlobalTheory.OrderToIntegral
open Filter Metric
end GlobalTheory.OrderToIntegral
namespace GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory


