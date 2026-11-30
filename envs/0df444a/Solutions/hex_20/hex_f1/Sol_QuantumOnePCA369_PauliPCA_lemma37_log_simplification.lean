-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma37_log_simplification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:10:23.898131+00:00
-- url     : https://prove2.me/submissions/2c70e8cc-3a85-48f9-aad7-3de42f26f883

import Mathlib
namespace QuantumOnePCA369.PauliPCA.LG7aux
theorem lemma37_log_simplification (k p δ : ℝ) (ℓ : ℕ) (hk : 1 ≤ k) (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (8 * 2 ^ ℓ / p ^ 2 * (2 * k * 2 ^ ℓ) / δ) ≤
      6 * ((ℓ : ℝ) + 1) * Real.log (k / (p * δ)) := by
  have hk0 : 0 < k := by linarith
  have h1 : 8 * 2 ^ ℓ / p ^ 2 * (2 * k * 2 ^ ℓ) / δ
      = (2 : ℝ) ^ (2 * ℓ + 4) * k / (p ^ 2 * δ) := by
    field_simp
    ring
  rw [h1, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have hlk : 0 ≤ Real.log k := Real.log_nonneg hk
  have hlδ : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : Real.log p ≤ -Real.log 2 := by
    have := Real.log_le_log hp hp2
    rw [one_div, Real.log_inv] at this
    exact this
  set L := Real.log k - (Real.log p + Real.log δ) with hL
  have hLge : Real.log 2 ≤ L := by rw [hL]; linarith
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hprod : 0 ≤ (ℓ : ℝ) * (L - Real.log 2) := mul_nonneg hℓ (by linarith)
  push_cast
  nlinarith
end QuantumOnePCA369.PauliPCA.LG7aux
theorem solution :
    ∀ (k p δ : ℝ) (ℓ : ℕ), 1 ≤ k → 0 < p → p ≤ 1 / 2 → 0 < δ → δ ≤ 1 → Real.log (8 * 2 ^ ℓ / p ^ 2 * (2 * k * 2 ^ ℓ) / δ) ≤ 6 * ((ℓ : ℝ) + 1) * Real.log (k / (p * δ)) := by
  intro k p δ ℓ h1 h2 h3 h4 h5
  exact QuantumOnePCA369.PauliPCA.LG7aux.lemma37_log_simplification k p δ ℓ h1 h2 h3 h4 h5
