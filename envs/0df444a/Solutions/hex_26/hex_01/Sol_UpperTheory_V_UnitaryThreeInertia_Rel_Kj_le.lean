-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.Kj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:36:25.789627+00:00
-- url     : https://prove2.me/submissions/aa1467b0-3022-4ac8-9cc5-b6c46be7f69e

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsCO O A]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
omit [GradedAlgebra 𝒜]
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution (J : Ideal A) (j : ℤ) : Kj 𝒜 J j ≤ J :=
  sup_le Ideal.mul_le_right (Ideal.span_le.2 fun _ hx => hx.1)
end UpperTheory.V.UnitaryThreeInertia.Rel
