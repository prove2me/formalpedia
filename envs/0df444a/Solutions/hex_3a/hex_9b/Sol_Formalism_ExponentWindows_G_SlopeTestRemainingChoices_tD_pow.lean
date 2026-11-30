-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.tD_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:00:11.954172+00:00
-- url     : https://prove2.me/submissions/6e4251f3-12b4-4d6e-af9c-c6783e0de644

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_20.hex_99.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_tmul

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
theorem _root_.solution (σ : Ks ≃ₐ[LL] Ks) (N : ℕ) (h : ∀ x : Ks, (⇑σ)^[N] x = x) : tD D σ ^ N = 1 := by
  have key : ∀ n : ℕ, ∀ x : Ks, ∀ d : D, (tD D σ ^ n) (x ⊗ₜ[LL] d) = (⇑σ)^[n] x ⊗ₜ[LL] d := by
    intro n
    induction n with
    | zero => intro x d; rw [pow_zero]; rfl
    | succ n ih =>
      intro x d
      rw [pow_succ']
      show tD D σ ((tD D σ ^ n) (x ⊗ₜ[LL] d)) = _
      rw [ih, Function.iterate_succ_apply', tD_tmul]
  apply TensorProduct.ext'
  intro x d
  rw [key, h]
  rfl
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
