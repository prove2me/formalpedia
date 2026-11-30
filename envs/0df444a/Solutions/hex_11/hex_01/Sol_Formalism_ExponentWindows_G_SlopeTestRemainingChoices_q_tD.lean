-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.q_tD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:37:14.587579+00:00
-- url     : https://prove2.me/submissions/3e67f1f6-dd07-4e2d-9484-d58736b459e0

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
theorem _root_.solution (X : Submodule LL D) (τ : Ks ≃ₐ[LL] Ks) (v : Ks ⊗[LL] D) :
    (X.mkQ).lTensor Ks (tD D τ v) = tD (D ⧸ X) τ ((X.mkQ).lTensor Ks v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x d => simp [tD]
  | add x y hx hy => simp only [map_add, hx, hy]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
