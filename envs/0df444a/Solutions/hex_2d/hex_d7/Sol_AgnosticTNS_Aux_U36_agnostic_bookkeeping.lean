-- Prove2me | solution 1 for AgnosticTNS.Aux.U36.agnostic_bookkeeping
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:47:14.940101+00:00
-- url     : https://prove2.me/submissions/0a747b13-5ad1-454e-988a-949458a43e2a

import Mathlib

open Matrix
open scoped ComplexOrder

theorem solution {N : Type} [Fintype N] (ρ : Matrix N N ℂ) (hρ : ρ.PosSemidef) (ψ : N → ℂ)
    (OPT ε ϑ δ r : ℝ) (L : ℕ) (hδ : 0 ≤ δ) :
    ((L : ℝ) + 1) * (δ / (2 * (L : ℝ) + 2)) ≤ δ ∧
    (OPT < ε → OPT - ε < (star ψ ⬝ᵥ (ρ *ᵥ ψ)).re) ∧
    (0 < ε → ϑ = ε → ϑ * (min ε ϑ) ^ 4 = ε ^ 5) ∧
    (0 < ε → ε ≤ 1 → 0 < ϑ → ϑ ≤ 1 → 1 ≤ L → 1 ≤ r →
      64 / (ϑ * ε ^ 2) ≤ 64 * (L : ℝ) ^ 5 * r ^ 2 / (ϑ * (min ε ϑ) ^ 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hL : (0 : ℝ) < 2 * (L : ℝ) + 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hL]
    nlinarith [hδ, (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  · intro h
    have h0 : (0 : ℂ) ≤ star ψ ⬝ᵥ (ρ *ᵥ ψ) := hρ.dotProduct_mulVec_nonneg ψ
    have h1 : (0 : ℝ) ≤ (star ψ ⬝ᵥ (ρ *ᵥ ψ)).re := by
      have := (Complex.le_def.1 h0).1
      simpa using this
    linarith
  · intro _ h
    subst h
    rw [min_self]; ring
  · intro hε hε1 hϑ hϑ1 hL hr
    have hm0 : 0 < min ε ϑ := lt_min hε hϑ
    have hm1 : min ε ϑ ≤ 1 := le_trans (min_le_left _ _) hε1
    have hmε : min ε ϑ ≤ ε := min_le_left _ _
    have h4 : (min ε ϑ) ^ 4 ≤ ε ^ 2 := by
      calc (min ε ϑ) ^ 4 = (min ε ϑ) ^ 2 * (min ε ϑ) ^ 2 := by ring
        _ ≤ (min ε ϑ) ^ 2 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_one₀ hm0.le hm1
        _ = (min ε ϑ) ^ 2 := mul_one _
        _ ≤ ε ^ 2 := pow_le_pow_left₀ hm0.le hmε 2
    have hLr : (1 : ℝ) ≤ (L : ℝ) ^ 5 * r ^ 2 := by
      have hL' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have a : (1 : ℝ) ≤ (L : ℝ) ^ 5 := one_le_pow₀ hL'
      have b : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr
      nlinarith
    have hden : 0 < ϑ * (min ε ϑ) ^ 4 := by positivity
    rw [div_le_div_iff₀ (by positivity) hden]
    have : ϑ * (min ε ϑ) ^ 4 ≤ ϑ * ε ^ 2 := mul_le_mul_of_nonneg_left h4 hϑ.le
    have hpos : 0 < ϑ * ε ^ 2 := by positivity
    nlinarith
