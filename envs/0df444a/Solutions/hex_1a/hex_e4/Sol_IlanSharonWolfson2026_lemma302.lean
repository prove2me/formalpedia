-- Prove2me | solution 1 for IlanSharonWolfson2026.lemma302
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:16:59.006378+00:00
-- url     : https://prove2.me/submissions/7fedd3d7-bfad-46ed-8795-c98d2f35a84a

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026


theorem lemma302' {K : ℕ} (hK : 1 ≤ K) (μ : ℤ) :
    survival K μ = if (K : ℤ) ∣ μ then 1 else 0 := by
  have hK0 : (K : ℂ) ≠ 0 := by
    have : 0 < K := by omega
    exact_mod_cast this.ne'
  unfold survival
  have hpow : ∀ a : ℕ, Complex.exp (2 * Real.pi * Complex.I * (a * μ) / K) =
      Complex.exp (2 * Real.pi * Complex.I * μ / K) ^ a := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hpow]
  split_ifs with hdiv
  · obtain ⟨m, rfl⟩ := hdiv
    have h1 : Complex.exp (2 * Real.pi * Complex.I * ((K * m : ℤ) : ℂ) / K) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩
      push_cast
      field_simp
    rw [h1]
    simp [hK0]
  · have hne : Complex.exp (2 * Real.pi * Complex.I * μ / K) ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdiv
      refine ⟨n, ?_⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : (μ : ℂ) = (K : ℂ) * n := by
        field_simp at hn
        linear_combination hn
      exact_mod_cast h2
    have hK1 : Complex.exp (2 * Real.pi * Complex.I * μ / K) ^ K = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨μ, ?_⟩
      field_simp
    rw [geom_sum_eq hne, hK1]
    simp

end IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026


theorem solution {K : ℕ} (hK : 1 ≤ K) (μ : ℤ) :
    survival K μ = if (K : ℤ) ∣ μ then 1 else 0 :=
  Dev.lemma302' hK μ
