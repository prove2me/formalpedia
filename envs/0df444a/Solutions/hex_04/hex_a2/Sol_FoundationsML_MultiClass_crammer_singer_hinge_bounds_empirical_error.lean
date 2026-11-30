-- Prove2me | solution 1 for FoundationsML.MultiClass.crammer_singer_hinge_bounds_empirical_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:40:16.621817+00:00
-- url     : https://prove2.me/submissions/55eb11ff-3a17-4330-b5f8-e0c03fb1abe3

import Mathlib

open Finset in
theorem solution {n k m : ℕ} (M : Fin k → Fin n → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → Fin k)
    (H : (Fin n → ℝ) → Fin k)
    (hH : ∀ v r, ∑ j, M r j * v j ≤ ∑ j, M (H v) j * v j) :
    let score : Fin k → (Fin n → ℝ) → ℝ := fun r v => ∑ j, M r j * v j
    let loss : Fin m → ℝ := fun i =>
      (univ.sup' ⟨y i, mem_univ _⟩ fun r => score r (x i) + 1 - (if y i = r then 1 else 0)) -
        score (y i) (x i)
    (∀ i, 0 ≤ loss i) ∧
    (∀ i, (if H (x i) ≠ y i then (1 : ℝ) else 0) ≤ loss i) ∧
    ((1 / (m : ℝ)) * ∑ i, (if H (x i) ≠ y i then (1 : ℝ) else 0) ≤ (1 / (m : ℝ)) * ∑ i, loss i) ∧
    ((∀ i, loss i = 0) ↔
      ∀ i r, score (y i) (x i) + (if y i = r then 1 else 0) - score r (x i) ≥ 1) := by
  intro score loss
  have hnn : ∀ i, 0 ≤ loss i := by
    intro i
    simp only [loss]
    have := le_sup' (s := univ) (fun r => score r (x i) + 1 - (if y i = r then 1 else 0))
      (mem_univ (y i))
    simp only [if_true] at this
    linarith
  have hind : ∀ i, (if H (x i) ≠ y i then (1 : ℝ) else 0) ≤ loss i := by
    intro i
    split_ifs with h
    · simp only [loss]
      have h1 := le_sup' (s := univ) (fun r => score r (x i) + 1 - (if y i = r then 1 else 0))
        (mem_univ (H (x i)))
      have hne : ¬ y i = H (x i) := fun e => h e.symm
      simp only [hne, if_false] at h1
      have h2 : score (y i) (x i) ≤ score (H (x i)) (x i) := hH (x i) (y i)
      linarith
    · exact hnn i
  refine ⟨hnn, hind, ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun i _ => hind i
  · constructor
    · intro h0 i r
      have h1 := le_sup' (s := univ) (fun r => score r (x i) + 1 - (if y i = r then 1 else 0))
        (mem_univ r)
      have := h0 i
      simp only [loss] at this
      linarith
    · intro hc i
      apply le_antisymm _ (hnn i)
      simp only [loss]
      have : (univ.sup' ⟨y i, mem_univ _⟩ fun r => score r (x i) + 1 - (if y i = r then 1 else 0))
          ≤ score (y i) (x i) := by
        apply sup'_le
        intro r _
        have := hc i r
        linarith
      linarith
