-- Prove2me | solution 1 for Chemla2026.integral_identities
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:06:33.989891+00:00
-- url     : https://prove2.me/submissions/587f0694-2ddd-4ff6-921c-31d2ea522166

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib
open Chemla2026

theorem solution :
    (∀ j : ℕ, 1 ≤ j → I j + I (j + 1) = 1 / j ∧ I (j + 1) < I j) ∧
    (∀ m : ℕ, 1 ≤ m → 1 / (2 * (m : ℝ)) ≤ I m) ∧
    (∀ m : ℕ, 2 ≤ m → I m ≤ 1 / (2 * ((m : ℝ) - 1))) := by
  have hcont : ∀ j : ℕ, ContinuousOn (fun t : ℝ => t ^ (j - 1) / (1 + t)) (Set.Icc 0 1) := by
    intro j
    apply ContinuousOn.div (continuousOn_pow _) (continuousOn_const.add continuousOn_id)
    intro t ht
    have := ht.1
    simp only [Pi.add_apply, id]
    linarith
  have hint : ∀ j : ℕ, IntervalIntegrable (fun t : ℝ => t ^ (j - 1) / (1 + t)) MeasureTheory.volume 0 1 := by
    intro j
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hcont j
  have hpow : ∀ j : ℕ, 1 ≤ j → ∫ t in (0 : ℝ)..1, t ^ (j - 1) = 1 / j := by
    intro j hj
    rw [integral_pow]
    have : ((j - 1 : ℕ) : ℝ) + 1 = j := by
      rw [Nat.cast_sub hj]; push_cast; ring
    rw [this, show j - 1 + 1 = j by omega, zero_pow (by omega)]
    simp
  have hsum : ∀ j : ℕ, 1 ≤ j → I j + I (j + 1) = 1 / j := by
    intro j hj
    unfold I
    rw [← intervalIntegral.integral_add (hint j) (hint (j + 1)), ← hpow j hj]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : 1 + t ≠ 0 := by have := ht.1; linarith
    simp only
    rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
    field_simp
  have hlt : ∀ j : ℕ, 1 ≤ j → I (j + 1) < I j := by
    intro j hj
    unfold I
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (hcont (j + 1)) (hcont j)
    · intro x hx
      apply div_le_div_of_nonneg_right _ (by linarith [hx.1])
      rw [show j + 1 - 1 = (j - 1) + 1 by omega]
      exact pow_le_pow_of_le_one hx.1.le hx.2 (by omega)
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      apply div_lt_div_of_pos_right _ (by norm_num)
      rw [show j + 1 - 1 = (j - 1) + 1 by omega]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  refine ⟨fun j hj => ⟨hsum j hj, hlt j hj⟩, ?_, ?_⟩
  · intro m hm
    have hmono : ∫ t in (0 : ℝ)..1, t ^ (m - 1) / 2 ≤ I m := by
      unfold I
      apply intervalIntegral.integral_mono_on zero_le_one
      · apply Continuous.intervalIntegrable; fun_prop
      · exact hint m
      · intro t ht
        apply div_le_div_of_nonneg_left (pow_nonneg ht.1 _) (by linarith [ht.1]) (by linarith [ht.2])
    rw [intervalIntegral.integral_div, hpow m hm] at hmono
    calc 1 / (2 * (m : ℝ)) = 1 / m / 2 := by field_simp
      _ ≤ I m := hmono
  · intro m hm
    have h1 := hsum (m - 1) (by omega)
    have h2 := hlt (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at h1 h2
    have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc] at h1
    have hpos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [show 1 / (2 * ((m : ℝ) - 1)) = (1 / ((m : ℝ) - 1)) / 2 by field_simp]
    linarith


