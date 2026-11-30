-- Prove2me | Definitions.hex_e0.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartMargin
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartMargin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:56:42.103626+00:00
-- url     : https://prove2.me/theorems/e0f2a87e-404e-50ec-8633-73b7dd3cc0b8
-- title:
--   PAPrime Chart Margin
-- statement:
--   Definitions and structural lemmas for PAPrime Chart Margin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PAPrimeChartMargin.lean

import Mathlib
import Definitions.hex_37.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartLevi
import Definitions.hex_97.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StChartVelLift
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
end GroundTheory.Heights₂.Heights.LowerBoundFree


