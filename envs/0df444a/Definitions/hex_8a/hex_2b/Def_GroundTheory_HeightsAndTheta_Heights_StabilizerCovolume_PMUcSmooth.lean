-- Prove2me | Definitions.hex_8a.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcSmooth
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcSmooth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:00:42.223277+00:00
-- url     : https://prove2.me/theorems/8a2b37ac-f109-5142-b4a1-3b9a9a3d0d91
-- title:
--   PMUc Smooth
-- statement:
--   Definitions and structural lemmas for PMUc Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PMUcSmooth.lean

import Mathlib
import Definitions.hex_9e.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcSmooth
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
namespace MUcSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end MUcSmooth
end GroundTheory.Heights₂.Heights.NineStatements


