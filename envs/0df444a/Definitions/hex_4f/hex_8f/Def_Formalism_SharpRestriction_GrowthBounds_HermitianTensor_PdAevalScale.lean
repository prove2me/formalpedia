-- Prove2me | Definitions.hex_4f.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PdAevalScale
-- name    : Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PdAevalScale
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:20:06.650049+00:00
-- url     : https://prove2.me/theorems/4f8fdcdb-887e-53d5-914f-a4a0a8e10788
-- title:
--   Pd Aeval Scale
-- statement:
--   Definitions and structural lemmas for Pd Aeval Scale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
variable (A : Type) [CommRing A] (r : ℕ)
def pdW : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) A) := fun i j => if i = j.rev then 1 else 0
def pdZ : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) A) := fun i j => (genY A r).adjugate j.rev i
end Formalism.MainNotions.flipOneThree.Pf
end


