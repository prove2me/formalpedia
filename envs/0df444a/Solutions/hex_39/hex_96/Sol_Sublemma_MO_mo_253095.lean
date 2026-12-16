-- Prove2me | solution 1 for Sublemma.MO.mo_253095
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:52:37.454934+00:00
-- url     : https://prove2.me/submissions/06110715-5ab4-4f1d-8dcb-80b4d26ad3dd

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution : ∀ n ∈ ({2, 4, 8} : Finset ℕ),
    ∃ (s : Fin n → Fin n → Fin n) (σ : Fin n → Fin n → ℤ),
      (∀ i j, σ i j = 1 ∨ σ i j = -1) ∧
      ∀ (x : Fin n → ℝ) (i k : Fin n),
        ∑ j, ((σ i j : ℝ) * x (s i j)) * ((σ k j : ℝ) * x (s k j)) =
          if i = k then ∑ j, x j ^ 2 else 0 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨![![0, 1], ![1, 0]],
      ![![1, -1], ![1, 1]],
      by intro i j; fin_cases i <;> fin_cases j <;> simp,
      by
        intro x i k
        fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring⟩
  · exact ⟨![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]],
      ![![1, -1, -1, -1], ![1, 1, -1, 1], ![1, 1, 1, -1], ![1, -1, 1, 1]],
      by intro i j; fin_cases i <;> fin_cases j <;> simp,
      by
        intro x i k
        fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring⟩
  · exact ⟨![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 3, 2, 5, 4, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5], ![3, 2, 1, 0, 7, 6, 5, 4], ![4, 5, 6, 7, 0, 1, 2, 3], ![5, 4, 7, 6, 1, 0, 3, 2], ![6, 7, 4, 5, 2, 3, 0, 1], ![7, 6, 5, 4, 3, 2, 1, 0]],
      ![![1, -1, -1, -1, -1, -1, -1, -1], ![1, 1, -1, 1, -1, 1, 1, -1], ![1, 1, 1, -1, -1, -1, 1, 1], ![1, -1, 1, 1, -1, 1, -1, 1], ![1, 1, 1, 1, 1, -1, -1, -1], ![1, -1, 1, -1, 1, 1, 1, -1], ![1, -1, -1, 1, 1, -1, 1, 1], ![1, 1, -1, -1, 1, 1, -1, 1]],
      by intro i j; fin_cases i <;> fin_cases j <;> simp,
      by
        intro x i k
        fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring⟩
