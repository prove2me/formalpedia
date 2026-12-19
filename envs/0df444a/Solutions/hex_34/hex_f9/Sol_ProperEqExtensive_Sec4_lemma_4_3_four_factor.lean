-- Prove2me | solution 1 for ProperEqExtensive.Sec4.lemma_4_3_four_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:56:09.226043+00:00
-- url     : https://prove2.me/submissions/a08e6a0e-478a-4d54-b0ef-2b23d39ad5f3

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_3_four_factor' {α β : Type} (P : Set α) (Q : Set β) (f : α → ℝ) (g : β → ℝ)
    (hf : ∀ a ∈ P, 0 < f a) (bstar : β) (hbstar : bstar ∈ Q)
    (huniq : ∀ b ∈ Q, b ≠ bstar → g b < g bstar) (a : α) (b : β) (ha : a ∈ P) (hb : b ∈ Q)
    (hmax : ∀ a' ∈ P, ∀ b' ∈ Q, f a' * g b' ≤ f a * g b) : b = bstar := by
  by_contra hne
  have h1 := huniq b hb hne
  have h2 := hmax a ha bstar hbstar
  have h3 : f a * g b < f a * g bstar := mul_lt_mul_of_pos_left h1 (hf a ha)
  linarith

end ProperEqExtensive.Sec4

theorem solution {α β : Type} (P : Set α) (Q : Set β) (f : α → ℝ) (g : β → ℝ)
    (hf : ∀ a ∈ P, 0 < f a) (bstar : β) (hbstar : bstar ∈ Q)
    (huniq : ∀ b ∈ Q, b ≠ bstar → g b < g bstar) (a : α) (b : β) (ha : a ∈ P) (hb : b ∈ Q)
    (hmax : ∀ a' ∈ P, ∀ b' ∈ Q, f a' * g b' ≤ f a * g b) : b = bstar :=
  ProperEqExtensive.Sec4.lemma_4_3_four_factor' P Q f g hf bstar hbstar huniq a b ha hb hmax
