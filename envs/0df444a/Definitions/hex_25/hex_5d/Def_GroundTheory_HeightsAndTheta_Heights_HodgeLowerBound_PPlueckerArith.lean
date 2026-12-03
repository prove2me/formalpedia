-- Prove2me | Definitions.hex_25.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPlueckerArith
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPlueckerArith
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T22:58:24.329127+00:00
-- url     : https://prove2.me/theorems/255d345a-1e98-5d00-b2c1-d23616bcfdda
-- title:
--   PPluecker Arith
-- statement:
--   Definitions and structural lemmas for PPluecker Arith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPlueckerArith.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerNeZero
import Definitions.hex_97.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerRatioTrdeg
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


