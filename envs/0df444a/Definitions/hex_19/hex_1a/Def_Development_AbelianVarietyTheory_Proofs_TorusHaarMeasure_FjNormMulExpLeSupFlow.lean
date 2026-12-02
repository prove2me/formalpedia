-- Prove2me | Definitions.hex_19.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FjNormMulExpLeSupFlow
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FjNormMulExpLeSupFlow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T12:05:19.607549+00:00
-- url     : https://prove2.me/theorems/191a67ce-92a5-5968-8a6d-fda26cab04ce
-- title:
--   Fj Norm Mul Exp Le Sup Flow
-- statement:
--   Definitions and structural lemmas for Fj Norm Mul Exp Le Sup Flow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/FjNormMulExpLeSupFlow.lean

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory


