-- Prove2me | Definitions.hex_49.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentIntegrableOfCoeff
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentIntegrableOfCoeff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:39:08.832896+00:00
-- url     : https://prove2.me/theorems/491ba46e-5a5e-5da3-ab75-285ea02123e2
-- title:
--   Idempotent Integrable Of Coeff
-- statement:
--   Definitions and structural lemmas for Idempotent Integrable Of Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentIntegrableOfCoeff.lean

import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
namespace BData
variable {X : BData}
end BData
end Formalism.MainNotions.LeviCoordinates
end


