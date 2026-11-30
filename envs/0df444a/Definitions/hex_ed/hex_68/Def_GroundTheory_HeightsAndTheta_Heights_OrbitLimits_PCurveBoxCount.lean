-- Prove2me | Definitions.hex_ed.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveBoxCount
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveBoxCount
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:51.967662+00:00
-- url     : https://prove2.me/theorems/ed68856c-4fff-57c3-848d-ff97062e02c7
-- title:
--   PCurve Box Count
-- statement:
--   Definitions and structural lemmas for PCurve Box Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxCount.lean

import Mathlib
import Definitions.hex_ce.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxCount
import Definitions.hex_07.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxSmall
import Definitions.hex_a1.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.Inter
end GroundTheory.Heights₂.Heights.Targets


