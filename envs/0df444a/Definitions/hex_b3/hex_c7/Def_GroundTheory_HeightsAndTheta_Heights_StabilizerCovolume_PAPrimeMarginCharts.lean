-- Prove2me | Definitions.hex_b3.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PAPrimeMarginCharts
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PAPrimeMarginCharts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:06:17.798519+00:00
-- url     : https://prove2.me/theorems/b3c712ff-b1e0-59bd-8756-82565eda2f67
-- title:
--   PAPrime Margin Charts
-- statement:
--   Definitions and structural lemmas for PAPrime Margin Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PAPrimeMarginCharts.lean

import Mathlib
import Definitions.hex_40.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeMarginCharts
import Definitions.hex_4d.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeLeviCharts
import Definitions.hex_46.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StChartVelLiftCharts
import Definitions.hex_e0.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartMargin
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
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi)
end GroundTheory.Heights₂.Heights.NineStatements


