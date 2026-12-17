-- Prove2me | solution 1 for YeGoel2026.first_inward
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:12:39.403484+00:00
-- url     : https://prove2.me/submissions/b605138f-2eba-49a7-89c3-bb698833efed

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib
namespace YeGoel2026

theorem _root_.solution {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k)
    (i₀ : Fin n) (h₀ : (i₀ : ℕ) = 0) (hsee : ∃ k : Fin n, |x i₀ - x k| ≤ 1 ∧ x i₀ ≠ x k) :
    x i₀ < wStep x μ i₀ := by
  have hmin : ∀ k, x i₀ ≤ x k := fun k => hx (Fin.le_iff_val_le_val.mpr (by omega))
  obtain ⟨k, hk1, hk2⟩ := hsee
  have hkmem : k ∈ seen x i₀ := by simp [seen, hk1]
  have hpos : 0 < seenMass x μ i₀ := Finset.sum_pos (fun j _ => hμ j) ⟨k, hkmem⟩
  unfold wStep
  rw [lt_div_iff₀ hpos, seenMass, Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro j _; nlinarith [hmin j, hμ j]
  · exact ⟨k, hkmem, by nlinarith [lt_of_le_of_ne (hmin k) hk2, hμ k]⟩

end YeGoel2026

