-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_4_15_scalar_and_stabilization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:18:09.63683+00:00
-- url     : https://prove2.me/submissions/d5b8fc9c-3c43-4dee-afea-68de887d5957

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

theorem solution :
    (∀ ρ : ℂ, ρ * (starRingEnd ℂ) ρ = 1 → ρ ≠ -1 →
      1 + ρ ≠ 0 ∧ (1 + ρ) / (starRingEnd ℂ) (1 + ρ) = ρ) ∧
    (Complex.I / (starRingEnd ℂ) Complex.I = -1) ∧
    (∀ r : ℂ, (!![0, 1; r, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = !![1, 0; 0, r]) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] (Φ : Finset α → Finset α) (R : ℕ → Finset α),
      Monotone Φ → (∀ i, R (i + 1) = Φ (R i)) → R 0 ⊆ R 1 →
      Monotone R ∧ ∃ i₀, ∀ i, i₀ ≤ i → R i = R i₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ hρ hne
    have h1 : 1 + ρ ≠ 0 := by
      intro h; exact hne (by linear_combination h)
    have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hρ
    have hc : (starRingEnd ℂ) ρ = ρ⁻¹ := by
      field_simp; linear_combination hρ
    refine ⟨h1, ?_⟩
    rw [map_add, map_one, hc]
    have h2 : 1 + ρ⁻¹ ≠ 0 := by
      intro h; apply h1; field_simp at h; linear_combination h
    rw [div_eq_iff h2]
    field_simp
    ring
  · rw [Complex.conj_I, div_neg, div_self Complex.I_ne_zero]
  · intro r; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro α _ _ Φ R hΦ hR h01
    have step : ∀ i, R i ⊆ R (i + 1) := by
      intro i
      induction i with
      | zero => exact h01
      | succ i ih => rw [hR (i + 1), hR i]; exact hΦ (by rw [← hR i]; exact ih)
    have mono : Monotone R := monotone_nat_of_le_succ step
    refine ⟨mono, ?_⟩
    obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition (⟨R, mono⟩ : ℕ →o Finset α)
    exact ⟨n, fun i hi => (hn i hi).symm⟩
