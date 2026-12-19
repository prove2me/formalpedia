-- Prove2me | solution 1 for AutobidInapprox.clause_win_average_shorttail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:27:52.675869+00:00
-- url     : https://prove2.me/submissions/f6d7cd07-b7aa-49b3-9bce-df82d991df68

import Mathlib

theorem solution (ε s M α : ℝ) (t₀ T : ℕ) (x p : ℕ → ℝ) (hT : t₀ ≤ T)
    (hx0 : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ x τ) (hx1 : ∀ τ ∈ Finset.Icc 1 T, x τ ≤ 1)
    (hp : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ p τ) (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hc : 1 ≤ (1 + s) * (1 + ε) - (1 + ε) / M)
    (h20 : (1 + ε) * t₀ + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t₀, x τ <
      (1 + s) * (∑ τ ∈ Finset.Icc 1 t₀, p τ + (1 + ε) * ∑ τ ∈ Finset.Icc 1 t₀, x τ))
    (hshort : (T : ℝ) - t₀ - 1 ≤ α * T) :
    (T : ℝ) - (1 + s) * ∑ τ ∈ Finset.Icc 1 T, p τ
        - ((1 + s) * (1 + ε) - (1 + ε) / M - 1) * T - α * T - 1 ≤ ∑ τ ∈ Finset.Icc 1 T, x τ := by
  set c := (1 + s) * (1 + ε) - (1 + ε) / M with hcdef
  have hsub : Finset.Icc 1 t₀ ⊆ Finset.Icc 1 T := Finset.Icc_subset_Icc le_rfl hT
  have hsub1 : ∀ τ ∈ Finset.Icc 1 t₀, τ ∈ Finset.Icc 1 T := fun τ h => hsub h
  set X1 := ∑ τ ∈ Finset.Icc 1 t₀, x τ
  set P1 := ∑ τ ∈ Finset.Icc 1 t₀, p τ
  have hX1le : X1 ≤ t₀ := by
    have := Finset.sum_le_sum (fun τ h => hx1 τ (hsub1 τ h))
    simpa using this
  have hXge : X1 ≤ ∑ τ ∈ Finset.Icc 1 T, x τ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun τ h _ => hx0 τ h)
  have hPge : P1 ≤ ∑ τ ∈ Finset.Icc 1 T, p τ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun τ h _ => hp τ h)
  have hhead : (t₀ : ℝ) - (1 + s) * P1 - (c - 1) * t₀ ≤ X1 := by
    have h1 : (1 + ε) * (t₀ : ℝ) - (1 + s) * P1 < c * X1 := by rw [hcdef]; linarith
    have h2 : (t₀ : ℝ) ≤ (1 + ε) * t₀ := by nlinarith [(Nat.cast_nonneg t₀ : (0:ℝ) ≤ t₀)]
    have h3 : (c - 1) * X1 ≤ (c - 1) * t₀ := mul_le_mul_of_nonneg_left hX1le (by linarith)
    nlinarith
  have hT0 : (t₀ : ℝ) ≤ T := by exact_mod_cast hT
  have hc1 : (c - 1) * (t₀ : ℝ) ≤ (c - 1) * T := mul_le_mul_of_nonneg_left hT0 (by linarith)
  have hP : (1 + s) * P1 ≤ (1 + s) * ∑ τ ∈ Finset.Icc 1 T, p τ :=
    mul_le_mul_of_nonneg_left hPge (by linarith)
  linarith
