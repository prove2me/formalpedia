-- Prove2me | Definitions.hex_62.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcChartSemipos
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcChartSemipos
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:01:03.339131+00:00
-- url     : https://prove2.me/theorems/629f7828-fbd9-550d-a4da-5715ea013fa8
-- title:
--   PMUc Chart Semipos
-- statement:
--   Definitions and structural lemmas for PMUc Chart Semipos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PMUcChartSemipos.lean

import Mathlib
import Definitions.hex_0a.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcLeviChart
import Definitions.hex_40.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeMarginCharts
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm (levi)
end GroundTheory.Heights₂.Heights.NineStatements


