-- Prove2me | Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:55.812038+00:00
-- url     : https://prove2.me/theorems/60834dd8-528c-5825-acbc-d97c1abcfb34
-- title:
--   PNbar Smooth
-- statement:
--   Definitions and structural lemmas for PNbar Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PNbarSmooth.lean

import Mathlib
import Definitions.hex_8a.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarSmooth
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
namespace NbarSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end NbarSmooth
end GroundTheory.Heights₂.Heights.LowerBoundFree


