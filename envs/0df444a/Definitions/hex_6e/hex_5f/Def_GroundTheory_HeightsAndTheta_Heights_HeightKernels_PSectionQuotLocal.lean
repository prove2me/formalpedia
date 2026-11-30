-- Prove2me | Definitions.hex_6e.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionQuotLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionQuotLocal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:45:28.056519+00:00
-- url     : https://prove2.me/theorems/6e5f46fc-5ec1-5b3b-a2d2-a57db2933ce9
-- title:
--   PSection Quot Local
-- statement:
--   Definitions and structural lemmas for PSection Quot Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotLocal.lean

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_72.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionQuotFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
namespace SectionQuotientLocal
variable {T : Type} {K' : Type} [Field K'] (y : (Σ _ : Unit, T) → K')
end SectionQuotientLocal
end
end GroundTheory.Heights₂.Heights


