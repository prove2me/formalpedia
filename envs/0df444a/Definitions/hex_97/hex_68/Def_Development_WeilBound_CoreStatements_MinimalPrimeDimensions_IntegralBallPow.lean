-- Prove2me | Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
-- name    : Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:40:51.564531+00:00
-- url     : https://prove2.me/theorems/97683c6d-1210-548b-9a92-8b3666dd18f4
-- title:
--   Integral Ball Pow
-- statement:
--   Definitions and structural lemmas for Integral Ball Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralBallPow.lean

import Definitions.hex_84.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapArea
import Definitions.hex_df.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapAreaOne
import Definitions.hex_1a.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInj
import Definitions.hex_2c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInjSet
import Definitions.hex_b9.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaLocal
import Definitions.hex_86.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartGramMA
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.Heights₂.Heights Metric Set Filter Topology Matrix
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb bas)
open ReciprocityTheory.ChartRestriction.G.Geo (cxHessian maDensity)
open scoped ENNReal ComplexOrder
namespace ChowFormHeightComparison₂.CF.C
def fsDens {e n : ℕ} (v : (Fin e → ℂ) → (Fin n → ℂ)) (x : Fin e → ℂ) : ℝ :=
  (e.factorial : ℝ) / Real.pi ^ e * gramVol v x / ‖WithLp.toLp 2 (v x)‖ ^ (2 * (e + 1))
end ChowFormHeightComparison₂.CF.C


