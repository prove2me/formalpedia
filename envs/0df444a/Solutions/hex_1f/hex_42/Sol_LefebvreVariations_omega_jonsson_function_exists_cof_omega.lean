-- Prove2me | solution 1 for LefebvreVariations.omega_jonsson_function_exists_cof_omega
-- status  : ACCEPTED   (prove)
-- author  : @teargosling
-- created : 2026-11-27T22:02:27.854889+00:00
-- url     : https://prove2.me/submissions/c7d0527a-7e74-41ce-819a-01f306d2b551

import Mathlib
import Theorems.hex_a0.hex_7b.Thm_LefebvreVariations_omega_jonsson_function_exists

set_option autoImplicit false

universe u

theorem solution (κ : Type u) [Infinite κ]
    (hcof : Ordinal.cof (Cardinal.mk κ).ord = Cardinal.aleph0) :
    ∃ f : Set κ → κ, ∀ A : Set κ, Cardinal.mk A = Cardinal.mk κ → ∀ b : κ,
      ∃ S : Set κ, S ⊆ A ∧ S.Infinite ∧ S.Countable ∧ f S = b := by
  let _ := hcof
  exact LefebvreVariations.omega_jonsson_function_exists κ
