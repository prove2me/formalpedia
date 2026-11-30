-- Prove2me | Definitions.hex_63.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_VanishOfSimpleZero
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_VanishOfSimpleZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:57:50.608615+00:00
-- url     : https://prove2.me/theorems/63b8ade3-307a-54d3-9d48-db712a4b6b7e
-- title:
--   Vanish Of Simple Zero
-- statement:
--   Definitions and structural lemmas for Vanish Of Simple Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/VanishOfSimpleZero.lean

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_52.hex_03.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Vanish
import Definitions.hex_fd.hex_01.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MvDivIntegrand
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
namespace GlobalTheory.VanishAtSimpleZero
open Filter Metric
end GlobalTheory.VanishAtSimpleZero
namespace GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory


