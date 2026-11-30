-- Prove2me | Definitions.hex_ea.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreComponent
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreComponent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:54:35.937724+00:00
-- url     : https://prove2.me/theorems/ea2687b0-cfd0-5f94-852d-6faf844b80c2
-- title:
--   PSegre Component
-- statement:
--   Definitions and structural lemmas for PSegre Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreComponent.lean

import Mathlib
import Definitions.hex_dc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreComponent
import Definitions.hex_04.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartDimBound
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartFiniteIrrel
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w
end GroundTheory.Heights₂.Heights.Targets


