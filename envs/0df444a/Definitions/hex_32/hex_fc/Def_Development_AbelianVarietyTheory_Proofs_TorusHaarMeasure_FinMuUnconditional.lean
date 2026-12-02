-- Prove2me | Definitions.hex_32.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuUnconditional
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuUnconditional
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T11:05:14.054999+00:00
-- url     : https://prove2.me/theorems/32fc8bc9-4e96-5703-bd34-1cd014718d79
-- title:
--   Fin Mu Unconditional
-- statement:
--   Definitions and structural lemmas for Fin Mu Unconditional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/FinMuUnconditional.lean

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuOfCovolume
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsFiniteMeasureCoverUnitaryLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up MeasureTheory Topology
open scoped ComplexOrder ENNReal Matrix
namespace GlobalTheory.DriftCovolume
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.DriftCovolume


