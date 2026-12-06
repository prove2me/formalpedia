-- Prove2me | solution 1 for NontruthfulPA.envy_free_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:24:36.650814+00:00
-- url     : https://prove2.me/submissions/da1c0ce4-1d18-4e24-a955-c126198ef7a1

import Mathlib
import Definitions.hex_fa.hex_68.Def_NontruthfulPA_Model

open NontruthfulPA

/-- With `k ≤ n`, the α-VCG payment at rank `r` is the same sum taken up to `n`. -/
lemma payV_eq_sum_Ico_n {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α)
    (c : ℕ → ℝ) (r : ℕ) :
    payV k α c r = ∑ t ∈ Finset.Ico r n, (α t - α (t + 1)) * c (t + 1) := by
  unfold payV
  apply Finset.sum_subset (Finset.Ico_subset_Ico_right hkn)
  intro t ht hnot
  simp only [Finset.mem_Ico, not_and, not_lt] at ht hnot
  rw [hα.2.2 t (hnot ht.1), hα.2.2 (t + 1) (by have := hnot ht.1; omega)]
  ring

/-- Difference of α-VCG payments between ranks `i ≤ j ≤ n`. -/
lemma payV_sub {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α) (c : ℕ → ℝ)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    payV k α c i - payV k α c j = ∑ t ∈ Finset.Ico i j, (α t - α (t + 1)) * c (t + 1) := by
  rw [payV_eq_sum_Ico_n hkn hα, payV_eq_sum_Ico_n hkn hα,
    ← Finset.sum_Ico_consecutive _ hij hjn]
  ring

theorem solution {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : Antitone v)
    (hb0 : ∀ i, 0 ≤ b i) (hb : Antitone b) :
    IsEnvyFree (payV k α) β v b (Equiv.refl (Fin n)) ↔
      ((∀ i j : Fin n, i < j →
          (α i - α (i + 1)) * padBids b (i + 1) ≤
            (β i - β j) * v i -
              ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (α t - α (t + 1)) * padBids b (t + 1)) ∧
        (∀ i j : Fin n, j < i →
          (β j - β i) * v i -
              ∑ t ∈ Finset.Ico ((j : ℕ) + 1) i, (α t - α (t + 1)) * padBids b (t + 1)
            ≤ (α j - α (j + 1)) * padBids b (j + 1))) := by
  have hrank : rankBids (Equiv.refl (Fin n)) b = padBids b := rfl
  have key : ∀ i j : Fin n, i < j →
      payV k α (padBids b) i - payV k α (padBids b) j =
        (α i - α (i + 1)) * padBids b (i + 1) +
          ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (α t - α (t + 1)) * padBids b (t + 1) := by
    intro i j hij
    rw [payV_sub hkn hα _ (Fin.lt_def.mp hij).le j.isLt.le,
      Finset.sum_eq_sum_Ico_succ_bot (Fin.lt_def.mp hij)]
  unfold IsEnvyFree
  simp only [hrank, Equiv.refl_apply]
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hji => ?_⟩
    · have := h i j; have := key i j hij; linarith
    · have := h i j; have := key j i hji; linarith
  · rintro ⟨h24, h25⟩ i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := h24 i j hij; have := key i j hij; linarith
    · exact le_refl _
    · have := h25 i j hji; have := key j i hji; linarith
