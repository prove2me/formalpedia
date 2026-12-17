-- Prove2me | solution 1 for Farhat2026.label_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:29:47.692509+00:00
-- url     : https://prove2.me/submissions/990a0e3f-a88e-4e5d-8e40-6a0f032dfff3

import Mathlib
import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace Farhat2026

theorem label_monotone_arch (η F s₁ s₂ : ℚ) (ℓ₁ ℓ₂ : ℤ) (hη : 0 < η) (hF : 0 < F)
    (hs₁ : |s₁| ≤ F) (hs₂ : |s₂| ≤ F) (hℓ : ℓ₁ < ℓ₂) :
    1 / 3 + η * (ℓ₁ - 19 / 3 + s₁ / (4 * F)) < 1 / 3 + η * (ℓ₂ - 19 / 3 + s₂ / (4 * F)) := by
  have hℓ' : (ℓ₁ : ℚ) + 1 ≤ ℓ₂ := by exact_mod_cast hℓ
  have b : ∀ s : ℚ, |s| ≤ F → |s / (4 * F)| ≤ 1 / 4 := by
    intro s hs
    rw [abs_div, abs_of_pos (by linarith : (0 : ℚ) < 4 * F), div_le_iff₀ (by linarith)]
    linarith
  have h1 := abs_le.mp (b s₁ hs₁)
  have h2 := abs_le.mp (b s₂ hs₂)
  have : (ℓ₁ : ℚ) - 19 / 3 + s₁ / (4 * F) < ℓ₂ - 19 / 3 + s₂ / (4 * F) := by linarith
  nlinarith

end Farhat2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Farhat2026 in
theorem solution (η F s₁ s₂ : ℚ) (ℓ₁ ℓ₂ : ℤ) (hη : 0 < η) (hF : 0 < F)
    (hs₁ : |s₁| ≤ F) (hs₂ : |s₂| ≤ F) (hℓ : ℓ₁ < ℓ₂) :
    1 / 3 + η * (ℓ₁ - 19 / 3 + s₁ / (4 * F)) < 1 / 3 + η * (ℓ₂ - 19 / 3 + s₂ / (4 * F)) := by
  apply Farhat2026.label_monotone_arch <;> assumption
