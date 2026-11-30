-- Prove2me | Definitions.hex_b5.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEuclideanSections
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEuclideanSections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:14:29.645789+00:00
-- url     : https://prove2.me/theorems/b56b6854-c08c-5715-a2fb-a92194c7abe6
-- title:
--   PEuclidean Sections
-- statement:
--   Definitions and structural lemmas for PEuclidean Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEuclideanSections.lean

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_9c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSectionsPower
import Definitions.hex_93.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsNonzero
import Definitions.hex_b0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
namespace EuclideanSections
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end EuclideanSections
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


