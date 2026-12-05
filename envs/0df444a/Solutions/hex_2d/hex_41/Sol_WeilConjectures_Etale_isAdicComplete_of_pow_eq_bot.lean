-- Prove2me | solution 1 for WeilConjectures.Etale.isAdicComplete_of_pow_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:40.732472+00:00
-- url     : https://prove2.me/submissions/04fe167f-65ee-498a-8cf4-9b654a4d22c5

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isAdicComplete_of_pow_eq_bot`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

universe u

/-- A nilpotent ideal is complete -/
theorem _root_.solution {T : Type*} [CommRing T] (I : Ideal T) (k : ℕ)
    (hk : I ^ k = ⊥) : IsAdicComplete I T := by
  have hb : ∀ n, k ≤ n → (I ^ n • ⊤ : Submodule T T) = ⊥ := fun n hn ↦ by
    rw [show I ^ n = ⊥ from le_bot_iff.1 (hk ▸ Ideal.pow_le_pow_right hn), Submodule.bot_smul]
  refine { haus' := fun x hx ↦ ?_, prec' := fun f hf ↦ ⟨f k, fun n ↦ ?_⟩ }
  · have := hx k
    rw [hb k le_rfl, SModEq.bot] at this
    exact this
  · rcases le_total n k with h | h
    · exact hf h
    · have := hf h
      rw [hb k le_rfl, SModEq.bot] at this
      rw [this]

end WeilConjectures.Etale
end

end
