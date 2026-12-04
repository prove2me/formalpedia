-- Prove2me | Definitions.hex_f2.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SingularMetricFreeDivisorSmoothCurvature
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SingularMetricFreeDivisorSmoothCurvature
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:02:59.99776+00:00
-- url     : https://prove2.me/theorems/f2d142e5-25fe-52c3-a9d0-bc9202323644
-- title:
--   Singular Metric Free Divisor Smooth Curvature
-- statement:
--   Definitions and structural lemmas for Singular Metric Free Divisor Smooth Curvature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SingularMetricFreeDivisorSmoothCurvature.lean

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_d1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtCompCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.Shares
end GlobalTheory.Shares


