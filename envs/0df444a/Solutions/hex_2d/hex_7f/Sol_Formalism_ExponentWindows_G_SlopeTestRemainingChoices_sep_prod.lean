-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.sep_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:23:03.003422+00:00
-- url     : https://prove2.me/submissions/226beb7f-fa14-4d3f-8ee2-95edad41b05e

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
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (N : ℕ) (hN : (N : LL) ≠ 0) (I : Finset ℤ) (c : ℤ → LL) (h0 : ∀ i ∈ I, c i ≠ 0)
    (hinj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i ≠ c j) :
    (∏ j ∈ I, ((Polynomial.X : Polynomial LL) ^ N - Polynomial.C (c j))).Separable := by
  apply Polynomial.separable_prod'
  · intro x hx y hy hxy
    have hne : c y - c x ≠ 0 := sub_ne_zero.mpr (hinj y hy x hx (Ne.symm hxy))
    show IsCoprime ((Polynomial.X : Polynomial LL) ^ N - Polynomial.C (c x))
      ((Polynomial.X : Polynomial LL) ^ N - Polynomial.C (c y))
    refine ⟨Polynomial.C (c y - c x)⁻¹, -Polynomial.C (c y - c x)⁻¹, ?_⟩
    calc _ = Polynomial.C ((c y - c x)⁻¹ * (c y - c x)) := by
          simp only [Polynomial.C_mul, Polynomial.C_sub]
          ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, Polynomial.C_1]
  · intro x hx
    exact Polynomial.separable_X_pow_sub_C (c x) hN (h0 x hx)
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
