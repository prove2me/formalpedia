-- Prove2me | Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T21:22:20.370673+00:00
-- url     : https://prove2.me/theorems/866aecf6-ee27-5414-9bf0-c2ed63aa5f3e
-- title:
--   Second Valuation Of Admitted
-- statement:
--   Definitions and structural lemmas for Second Valuation Of Admitted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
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
namespace Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
section V2
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end V2
section Fock
variable {K : Type} [Field K]
end Fock
section BB
variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))
end BB
section Num
end Num
section PROJ
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end PROJ
end Formalism.MainNotions.PlaneGram


