-- Prove2me | Definitions.hex_a0.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeChartIntegrable
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeChartIntegrable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:08.028368+00:00
-- url     : https://prove2.me/theorems/a06eeb2a-b766-4dbc-befa-5835f10ca68d
-- title:
--   PCone Chart Integrable
-- statement:
--   Definitions and structural lemmas for PCone Chart Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeChartIntegrable.lean

import Mathlib
import Definitions.hex_06.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartIntegrable
import Definitions.hex_95.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralComponents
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
open MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
end GroundTheory.Heights₂.Heights


