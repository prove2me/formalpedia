-- Prove2me | solution 1 for AutobidInapprox.safe_update_window
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:28:49.262125+00:00
-- url     : https://prove2.me/submissions/c2b568ef-a5a1-4aae-9519-857ccaf2623e

import Mathlib
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical ENNReal
open AutobidInapprox

theorem solution (M ms c : ℝ) (ψ : ℝ≥0∞ → ℝ) (hψ : IsSafeUpdate M ms c ψ)
    (r : ℕ → ℝ≥0∞) (m : ℕ → ℝ) (s : ℝ) (hs : 0 < s) (t₁ t₂ : ℕ) (h12 : t₁ < t₂)
    (hupd : ∀ τ ∈ Finset.Icc t₁ (t₂ - 1), m (τ + 1) = ψ (r τ))
    (hr : ∀ τ ∈ Finset.Icc t₁ (t₂ - 1), ENNReal.ofReal (1 + s) ≤ r τ) :
    (∀ τ ∈ Finset.Icc (t₁ + 1) t₂, min M ((1 + c * s) * ms) ≤ m τ) ∧
      min M ((1 + c * s) * ms) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ := by
  obtain ⟨hmono, -, -, hbump⟩ := hψ
  set L := min M ((1 + c * s) * ms) with hL
  have hpt : ∀ τ ∈ Finset.Icc (t₁ + 1) t₂, L ≤ m τ := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hτ
    obtain ⟨k, rfl⟩ : ∃ k, τ = k + 1 := ⟨τ - 1, by omega⟩
    have hk : k ∈ Finset.Icc t₁ (t₂ - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [hupd k hk]
    exact (hbump s hs).trans (hmono (hr k hk))
  refine ⟨hpt, ?_⟩
  have hcard : ((Finset.Icc (t₁ + 1) t₂).card : ℝ) = (t₂ : ℝ) - t₁ := by
    rw [Nat.card_Icc]
    have : t₂ + 1 - (t₁ + 1) = t₂ - t₁ := by omega
    rw [this, Nat.cast_sub h12.le]
  have hpos : (0 : ℝ) < (t₂ : ℝ) - t₁ := by
    have : (t₁ : ℝ) < t₂ := by exact_mod_cast h12
    linarith
  have hsum : ((Finset.Icc (t₁ + 1) t₂).card : ℝ) * L ≤ ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hpt
  rw [hcard] at hsum
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hpos]
  linarith
