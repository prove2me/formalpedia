-- Prove2me | Definitions.hex_8c.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegSubSingle
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegSubSingle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:03.140743+00:00
-- url     : https://prove2.me/theorems/8c5f454e-66bb-59a7-afe3-eb1e6d5b1f43
-- title:
--   Deg Sub Single
-- statement:
--   Definitions and structural lemmas for Deg Sub Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/DegSubSingle.lean

import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM Formalism.GM.M
section Comm
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}
variable [NeZero r]
end Comm
end Formalism.MainNotions.G.SymmetricFormBlocks
end


