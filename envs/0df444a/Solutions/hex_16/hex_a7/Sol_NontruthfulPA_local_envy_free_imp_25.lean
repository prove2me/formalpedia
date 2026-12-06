-- Prove2me | solution 1 for NontruthfulPA.local_envy_free_imp_25
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:20:22.801337+00:00
-- url     : https://prove2.me/submissions/1b50810d-d344-4d62-8449-12bd04eca5bc

import Mathlib
import Definitions.hex_fa.hex_68.Def_NontruthfulPA_Model

open NontruthfulPA

lemma posVec_nonneg {k : ℕ} {β : ℕ → ℝ} (hβ : IsPosVec k β) (i : ℕ) : 0 ≤ β i := by
  rcases lt_or_ge i k with h | h
  · exact (hβ.1 i h).le
  · exact (hβ.2.2 i h).ge

lemma posVec_anti {k : ℕ} {β : ℕ → ℝ} (hβ : IsPosVec k β) {i j : ℕ} (hij : i ≤ j) :
    β j ≤ β i := by
  rcases lt_or_ge j k with h | h
  · exact hβ.2.1 i j hij h
  · rw [hβ.2.2 j h]; exact posVec_nonneg hβ i

theorem solution {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : Antitone v)
    (hb0 : ∀ i, 0 ≤ b i) (hb : Antitone b)
    (h27 : ∀ (i : ℕ) (h : i + 1 < n),
      (β i - β (i + 1)) * v ⟨i + 1, h⟩ ≤ (α i - α (i + 1)) * padBids b (i + 1)) :
    ∀ i j : Fin n, j < i →
      (β j - β i) * v i -
          ∑ t ∈ Finset.Ico ((j : ℕ) + 1) i, (α t - α (t + 1)) * padBids b (t + 1)
        ≤ (α j - α (j + 1)) * padBids b (j + 1) := by
  intro i j hji
  have key : ∀ d : ℕ, (j : ℕ) + d ≤ i →
      (β j - β (j + d)) * v i ≤
        ∑ t ∈ Finset.Ico (j : ℕ) (j + d), (α t - α (t + 1)) * padBids b (t + 1) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hlt : (j : ℕ) + d + 1 < n := lt_of_le_of_lt hd i.isLt
      have h1 := h27 (j + d) hlt
      have hvle : v i ≤ v ⟨j + d + 1, hlt⟩ := hv (Fin.mk_le_mk.mpr hd)
      have hβd : 0 ≤ β (j + d) - β (j + d + 1) := sub_nonneg.mpr (posVec_anti hβ (by omega))
      have h2 : (β (j + d) - β (j + d + 1)) * v i ≤
          (β (j + d) - β (j + d + 1)) * v ⟨j + d + 1, hlt⟩ := mul_le_mul_of_nonneg_left hvle hβd
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      have := ih (by omega)
      nlinarith
  have hk := key ((i : ℕ) - j) (by omega)
  have hij : (j : ℕ) + ((i : ℕ) - j) = i := by omega
  rw [hij, Finset.sum_eq_sum_Ico_succ_bot (Fin.lt_def.mp hji)] at hk
  linarith
