-- Prove2me | Definitions.hex_5a.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_UTopVal
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_UTopVal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T12:19:11.065494+00:00
-- url     : https://prove2.me/theorems/5a03d37d-a5f2-5ce6-98ca-885bd1ccedbe
-- title:
--   UTop Val
-- statement:
--   Definitions and structural lemmas for UTop Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/UTopVal.lean

import Definitions.hex_84.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMSizeOf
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
section SI
variable (hS : SegFacts C0 CE1 CE2 X)
include hS
end SI
end Formalism.MainNotions.G.SymmetricFormBlocks
end


