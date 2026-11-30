-- Prove2me | Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:01:58.398121+00:00
-- url     : https://prove2.me/theorems/ea28094e-874f-4633-be42-f59757e523f5
-- title:
--   Exists Mixed Proj
-- statement:
--   Definitions and structural lemmas for Exists Mixed Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsMixedProj.lean

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_2f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousInvLeadingBlockEntry
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_74.hex_58.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeLoc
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
namespace GlobalTheory.Up.PoleValue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {X : Data E r} {x0 x1 : Frame X.Ψ r}
end GlobalTheory.Up.PoleValue
namespace GlobalTheory.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.Up


