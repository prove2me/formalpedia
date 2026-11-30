-- Prove2me | Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:14:49.528377+00:00
-- url     : https://prove2.me/theorems/10e9f13e-b3c9-5d1e-a348-22bd964da054
-- title:
--   PVert Factor Pos
-- statement:
--   Definitions and structural lemmas for PVert Factor Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean

import Mathlib
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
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
namespace VertFactorPos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end VertFactorPos
end GroundTheory.Heights₂.Heights.LowerBoundFree


