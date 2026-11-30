-- Prove2me | Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:50:26.928224+00:00
-- url     : https://prove2.me/theorems/fcefa9e4-fd6d-5fb8-8f43-ba67f26b2c5c
-- title:
--   Character Nondegenerate
-- statement:
--   Definitions and structural lemmas for Character Nondegenerate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalCoordinates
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
namespace NormCountBounded
section Coords
variable {Ω : Type} [Field Ω] {κ : Type} [Fintype κ]
end Coords
section Counts
variable {Ω : Type} [Field Ω]
end Counts
end NormCountBounded
namespace NormCountBounded
end NormCountBounded
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


