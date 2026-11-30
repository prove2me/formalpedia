-- Prove2me | Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:01:38.9333+00:00
-- url     : https://prove2.me/theorems/ca81a655-9606-56eb-9a0c-bbadd87ecd37
-- title:
--   PNm Sections Rational
-- statement:
--   Definitions and structural lemmas for PNm Sections Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean

import Mathlib
import Definitions.hex_66.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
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
namespace NmSectionsRationalProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end NmSectionsRationalProof
end GroundTheory.Heights₂.Heights.HilbertSamuel


