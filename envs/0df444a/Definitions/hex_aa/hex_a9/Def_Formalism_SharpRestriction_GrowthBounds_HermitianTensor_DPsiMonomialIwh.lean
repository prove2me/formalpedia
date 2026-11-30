-- Prove2me | Definitions.hex_aa.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DPsiMonomialIwh
-- name    : Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DPsiMonomialIwh
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:46:59.777179+00:00
-- url     : https://prove2.me/theorems/aaa98ab4-bd8a-5bad-a1b9-36ae6c29537f
-- title:
--   DPsi Monomial Iwh
-- statement:
--   Definitions and structural lemmas for DPsi Monomial Iwh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DPsiMonomialIwh.lean

import Definitions.hex_6c.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYDPsiMonomial
import Definitions.hex_8c.hex_58.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDbasisLemmas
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
def qtW (m : ℕ) (v : XY (m + 1) →₀ ℕ) : Fin (m + 1) → ℕ :=
  0 + ((∑ i : Fin (m + 1), v (Sum.inl i) • (Pi.single i 1 : Fin (m + 1) → ℕ)) +
    ∑ i : Fin (m + 1), v (Sum.inr i) • ∑ p : Fin m, (Pi.single (i.succAbove p) 1 : Fin (m + 1) → ℕ))
end Formalism.MainNotions.flipOneThree.Pf
end


