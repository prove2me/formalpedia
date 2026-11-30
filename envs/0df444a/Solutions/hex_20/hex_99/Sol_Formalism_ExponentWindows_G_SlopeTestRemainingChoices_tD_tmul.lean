-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.tD_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:29:54.703294+00:00
-- url     : https://prove2.me/submissions/b1e7e92c-391d-4240-9197-7b4b2358e821

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (τ : Ks ≃ₐ[LL] Ks) (x : Ks) (d : D) : tD D τ (x ⊗ₜ[LL] d) = τ x ⊗ₜ[LL] d := rfl
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
