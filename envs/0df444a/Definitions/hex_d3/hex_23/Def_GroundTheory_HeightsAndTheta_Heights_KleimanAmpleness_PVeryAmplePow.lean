-- Prove2me | Definitions.hex_d3.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmplePow
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmplePow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T07:55:50.572694+00:00
-- url     : https://prove2.me/theorems/d323a881-9d41-5b55-8267-13981a98c801
-- title:
--   PVery Ample Pow
-- statement:
--   Definitions and structural lemmas for PVery Ample Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean

import Mathlib
import Definitions.hex_1e.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmplePowSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise
noncomputable section
universe u w
namespace VeryAmplePow
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
def mono {r j : ℕ} (h : Fin (r + 1) → Ω) (w : Fin j → Fin (r + 1)) : Ω := ∏ t, h (w t)
end VeryAmplePow
end
end GroundTheory.Heights₂.Heights.Kleiman


