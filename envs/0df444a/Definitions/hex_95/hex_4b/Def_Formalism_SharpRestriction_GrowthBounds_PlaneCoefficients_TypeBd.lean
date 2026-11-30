-- Prove2me | Definitions.hex_95.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TypeBd
-- name    : Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TypeBd
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:19:45.186047+00:00
-- url     : https://prove2.me/theorems/954ba339-116b-5c2b-be9c-64ad338740df
-- title:
--   Type Bd
-- statement:
--   Definitions and structural lemmas for Type Bd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TypeBd.lean

import Definitions.hex_d5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TypeBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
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
namespace Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
end Formalism.MainNotions.PairMembershipBlocks


