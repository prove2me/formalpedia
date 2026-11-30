-- Prove2me | Definitions.hex_3e.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRankBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRankBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:42:44.952633+00:00
-- url     : https://prove2.me/theorems/3eb6ce82-548b-5bea-a2f9-bcd6255a96fa
-- title:
--   PNm Sections Rank Bound
-- statement:
--   Definitions and structural lemmas for PNm Sections Rank Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRankBound.lean

import Mathlib
import Definitions.hex_45.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRankBound
import Definitions.hex_3c.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsFinite
import Definitions.hex_d4.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecMRankBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace NmSectionsRankBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ κ, Fintype (ι κ)] {Ω : Type} [Field Ω]
end NmSectionsRankBound
end GroundTheory.Heights₂.Heights.HilbertSamuel


