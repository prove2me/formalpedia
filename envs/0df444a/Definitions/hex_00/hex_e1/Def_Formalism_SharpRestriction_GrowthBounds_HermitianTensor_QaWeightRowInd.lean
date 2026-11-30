-- Prove2me | Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
-- name    : Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:05:06.024638+00:00
-- url     : https://prove2.me/theorems/00e12929-218b-5acc-8448-3d32cdd66f20
-- title:
--   Qa Weight Row Ind
-- statement:
--   Definitions and structural lemmas for Qa Weight Row Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/QaWeightRowInd.lean

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
section Basic
variable {A : Type} [CommRing A] {r : ℕ}
end Basic
def rowInd {k n : ℕ} (a : Fin k) : Fin k × Fin n → ℕ := fun v => if v.1 = a then 1 else 0
end Formalism.MainNotions.flipOneThree.Pf
end


