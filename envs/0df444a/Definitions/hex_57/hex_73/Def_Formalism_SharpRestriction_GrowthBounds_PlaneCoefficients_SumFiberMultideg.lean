-- Prove2me | Definitions.hex_57.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_SumFiberMultideg
-- name    : Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_SumFiberMultideg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T08:29:35.100039+00:00
-- url     : https://prove2.me/theorems/5773a19b-5d37-5574-8de0-2648e7bdac0f
-- title:
--   Sum Fiber Multideg
-- statement:
--   Definitions and structural lemmas for Sum Fiber Multideg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/SumFiberMultideg.lean

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.MainNotions.TestSideWords.TwistedFiltration.G3
end Formalism.MainNotions.PairMembershipBlocks


