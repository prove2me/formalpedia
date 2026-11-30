-- Prove2me | Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:25:57.888814+00:00
-- url     : https://prove2.me/theorems/6ee3d4a8-225c-5b64-912a-b253b986638b
-- title:
--   PUpper Normalisation
-- statement:
--   Definitions and structural lemmas for PUpper Normalisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PUpperNormalisation.lean

import Mathlib
import Definitions.hex_ef.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUpperNormalisation
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
namespace UpperNormalisation
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end UpperNormalisation
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


