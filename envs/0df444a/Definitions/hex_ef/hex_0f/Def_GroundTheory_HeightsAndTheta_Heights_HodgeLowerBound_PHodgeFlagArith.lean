-- Prove2me | Definitions.hex_ef.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagArith
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagArith
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T22:58:24.168809+00:00
-- url     : https://prove2.me/theorems/ef0f3d55-b916-5456-bca1-82519232f7be
-- title:
--   PHodge Flag Arith
-- statement:
--   Definitions and structural lemmas for PHodge Flag Arith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFlagArith.lean

import Mathlib
import Definitions.hex_11.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagNeZero
import Definitions.hex_3a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagRatioTrdeg
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Assembly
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.CoordinateConeArithVar
end GroundTheory.Heights₂.Heights.LowerBoundFree


