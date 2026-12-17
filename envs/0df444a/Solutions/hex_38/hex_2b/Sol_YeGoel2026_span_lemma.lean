-- Prove2me | solution 1 for YeGoel2026.span_lemma
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:15:12.755459+00:00
-- url     : https://prove2.me/submissions/c6953d88-e5f0-4c92-ad47-b8b6d9096d36

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib
namespace YeGoel2026

theorem _root_.solution {n : ℕ} (x μ : Fin n → ℝ) (q : ℝ) (hx : Monotone x)
    (hchain : ∀ a b : Fin n, (a : ℕ) + 1 < b → 1 < |x a - x b|)
    (c c₁ c₂ : Fin n) (h₁ : (c₁ : ℕ) = c + 1) (h₂ : (c₂ : ℕ) = c + 2)
    (hm0 : μ c = 1) (hm1 : μ c₁ = 2 * q) (hm2 : μ c₂ = 1)
    (hs1 : |x c - x c₁| ≤ 1) (hs2 : |x c₁ - x c₂| ≤ 1) :
    cutTension x μ ((c : ℕ) + 1) + cutTension x μ ((c : ℕ) + 2) = 2 * q * (x c₂ - x c) := by
  have cc : ∀ i i₁ : Fin n, (i₁:ℕ) = i+1 → |x i - x i₁| ≤ 1 → cutTension x μ ((i:ℕ)+1) = μ i * μ i₁ * (x i₁ - x i) := by
    intro i i₁ hi hsee
    unfold cutTension
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i₁]
    · have : x i ≤ x i₁ := hx (Fin.le_iff_val_le_val.mpr (by omega))
      rw [if_pos ⟨by omega, by omega, hsee⟩, abs_of_nonpos (by linarith)]; ring
    · intro k _ hk
      rw [if_neg]; rintro ⟨h1, h2, h3⟩
      have hk' : (i:ℕ) + 1 < k := by
        have : (k:ℕ) ≠ i₁ := fun h => hk (Fin.ext h)
        omega
      exact absurd h3 (not_le.mpr (hchain i k hk'))
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]; rintro ⟨h1, h2, h3⟩
      have hj' : (j:ℕ) + 1 < k := by
        have : (j:ℕ) ≠ i := fun h => hj (Fin.ext h)
        omega
      exact absurd h3 (not_le.mpr (hchain j k hj'))
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [cc c c₁ h₁ hs1, show (c:ℕ)+2 = c₁ + 1 by omega, cc c₁ c₂ (by omega) hs2, hm0, hm1, hm2]; ring

end YeGoel2026

