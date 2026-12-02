-- Prove2me | Definitions.hex_e3.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommuteEPderiv
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommuteEPderiv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T12:15:44.649354+00:00
-- url     : https://prove2.me/theorems/e39d736c-9b59-5510-8520-14dd1aec60ae
-- title:
--   Commute EPderiv
-- statement:
--   Definitions and structural lemmas for Commute EPderiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CommuteEPderiv.lean

import Definitions.hex_31.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBSelfAdj
import Definitions.hex_62.hex_ff.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_PhiInt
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
open MvPolynomial Finset
section Comm
variable {p : ℕ} [Fact p.Prime] {σ : Type} {r : ℕ}
end Comm
end Formalism.MainNotions.G.SymmetricFormBlocks
end


