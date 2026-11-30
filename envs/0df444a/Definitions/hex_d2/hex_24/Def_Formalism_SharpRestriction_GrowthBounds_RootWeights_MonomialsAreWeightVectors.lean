-- Prove2me | Definitions.hex_d2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MonomialsAreWeightVectors
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_MonomialsAreWeightVectors
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:23:02.635177+00:00
-- url     : https://prove2.me/theorems/d2249249-7976-5ca8-a359-ca8389ca990f
-- title:
--   Monomials Are Weight Vectors
-- statement:
--   Definitions and structural lemmas for Monomials Are Weight Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MonomialsAreWeightVectors.lean

import Definitions.hex_2c.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialOperatorsGlRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
end Formalism.MainNotions.G.GLWeightTheory


