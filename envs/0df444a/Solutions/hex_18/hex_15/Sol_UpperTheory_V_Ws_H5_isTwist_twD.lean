-- Prove2me | solution 1 for UpperTheory.V.Ws.H5.isTwist_twD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:18:43.507311+00:00
-- url     : https://prove2.me/submissions/be1d1cdc-1d35-4949-8273-0a1b5869d8a4

import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.H5
variable {n : ℕ} {A G : Type} [CommRing A] [Group G]
namespace UpperTheory.V.Ws.H5
theorem _root_.solution (D : GDet n A G) (γ : G →* Aˣ) : D.IsTwist γ (twD D γ) := fun _ _ _ _ => rfl
end UpperTheory.V.Ws.H5
