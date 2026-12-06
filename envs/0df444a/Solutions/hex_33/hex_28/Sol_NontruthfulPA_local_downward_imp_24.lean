-- Prove2me | solution 1 for NontruthfulPA.local_downward_imp_24
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:20:32.263738+00:00
-- url     : https://prove2.me/submissions/67033c17-8625-4063-b177-72eeb0d27756

import Mathlib
import Definitions.hex_fa.hex_68.Def_NontruthfulPA_Model

open NontruthfulPA

theorem solution {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : Antitone v)
    (hb0 : ∀ i, 0 ≤ b i) (hb : Antitone b)
    (hloc : ∀ (t : ℕ) (h : t + 1 < n),
      (α t - α (t + 1)) * padBids b (t + 1) ≤ (β t - β (t + 1)) * v ⟨t, Nat.lt_of_succ_lt h⟩) :
    ∀ i j : Fin n, i < j →
      (α i - α (i + 1)) * padBids b (i + 1) ≤
        (β i - β j) * v i -
          ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (α t - α (t + 1)) * padBids b (t + 1) := by
  intro i j hij
  obtain ⟨hpos, hmono, hzero⟩ := hβ
  have hβd : ∀ t, β (t + 1) ≤ β t := by
    intro t
    by_cases h1 : t + 1 < k
    · exact hmono t (t + 1) (Nat.le_succ t) h1
    · rw [hzero (t + 1) (by omega)]
      by_cases h2 : t < k
      · exact (hpos t h2).le
      · rw [hzero t (by omega)]
  have hij' : (i : ℕ) < j := hij
  have hsum : ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (α t - α (t + 1)) * padBids b (t + 1) ≤
      ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (β t - β (t + 1)) * v i := by
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_Ico] at ht
    have ht1 : t + 1 < n := by have := j.isLt; omega
    refine (hloc t ht1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hβd t))
    exact hv (show i ≤ (⟨t, by omega⟩ : Fin n) from Fin.le_iff_val_le_val.mpr (by simp; omega))
  have htel : ∀ m : ℕ, ∑ t ∈ Finset.Ico ((i : ℕ) + 1) ((i : ℕ) + 1 + m), (β t - β (t + 1)) =
      β ((i : ℕ) + 1) - β ((i : ℕ) + 1 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
      ring
  have hj : (j : ℕ) = (i : ℕ) + 1 + ((j : ℕ) - ((i : ℕ) + 1)) := by omega
  have htel' : ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (β t - β (t + 1)) * v i =
      (β ((i : ℕ) + 1) - β j) * v i := by
    rw [← Finset.sum_mul, hj, htel]
  have h0 := hloc i (by have := j.isLt; omega)
  have hvi : v ⟨(i : ℕ), _⟩ = v i := rfl
  rw [hvi] at h0
  linarith
