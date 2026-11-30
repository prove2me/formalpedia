-- Prove2me | Definitions.hex_60.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralChart
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralChart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:07.540467+00:00
-- url     : https://prove2.me/theorems/60e3a973-6cad-5b3a-8d51-1707beb355de
-- title:
--   PCone Integral Chart
-- statement:
--   Definitions and structural lemmas for PCone Integral Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralChart.lean

import Mathlib
import Definitions.hex_e5.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartArea
import Definitions.hex_06.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartIntegrable
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsSheet sheetDensity ptsIntegralAt pot)
end GroundTheory.Heights₂.Heights


