-- Prove2me | Definitions.hex_72.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitEps
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitEps
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:15:17.161136+00:00
-- url     : https://prove2.me/theorems/727dd26d-8da3-5905-983e-b1b2464e75a0
-- title:
--   PStokes Limit Eps
-- statement:
--   Definitions and structural lemmas for PStokes Limit Eps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitEps.lean

import Mathlib
import Definitions.hex_e5.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesGeo
import Definitions.hex_70.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNPoly
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
namespace StokesLimitEps
open Matrix
end StokesLimitEps
end GroundTheory.Heights₂.Heights.LowerBoundFree


