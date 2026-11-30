-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.iter_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:37:27.972314+00:00
-- url     : https://prove2.me/submissions/c0318f81-11e3-44cb-b6cc-1e7a5949aeb9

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
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (σ : Ks ≃ₐ[LL] Ks) (ℓ s E : ℕ) (h : ∀ x : Ks, (⇑σ)^[ℓ ^ s] x = x) (hE : s ≤ E)
    (x : Ks) : (⇑σ)^[ℓ ^ E] x = x := by
  have hfun : (⇑σ)^[ℓ ^ s] = id := funext h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hE
  rw [pow_add, Function.iterate_mul, hfun, Function.iterate_id]
  try rfl
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
