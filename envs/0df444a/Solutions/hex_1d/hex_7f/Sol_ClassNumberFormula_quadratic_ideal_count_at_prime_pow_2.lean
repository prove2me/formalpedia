-- Prove2me | solution 2 for ClassNumberFormula.quadratic_ideal_count_at_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:49:06.595426+00:00
-- url     : https://prove2.me/submissions/22d78911-4b16-4d2d-846b-741a8aebad1c

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_20.hex_a9.Thm_ClassNumberFormula_kroneckerSymbol_eq_zero_or_one_or_neg_one
import Theorems.hex_d5.hex_63.Thm_ClassNumberFormula_quadratic_ideal_count_at_prime_pow_of_chi_eq_one
import Theorems.hex_3f.hex_5a.Thm_ClassNumberFormula_quadratic_ideal_count_at_prime_pow_of_chi_eq_neg_one
import Theorems.hex_8e.hex_64.Thm_ClassNumberFormula_quadratic_ideal_count_at_prime_pow_of_chi_eq_zero

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

open NumberField Finset

private lemma sum_chi_of_eq_one {n : ℕ} {χ : DirichletCharacter ℂ n} {p : ℕ}
    (h : χ p = 1) (k : ℕ) :
    ∑ j ∈ range (k + 1), χ (p ^ j) = (k + 1 : ℂ) := by
  have hpow : ∀ j ∈ range (k + 1), χ (p ^ j) = (1 : ℂ) := by
    intro j _
    rw [map_pow χ, h, one_pow]
  calc
    ∑ j ∈ range (k + 1), χ (p ^ j) = ∑ _j ∈ range (k + 1), (1 : ℂ) := sum_congr rfl hpow
    _ = (k + 1 : ℂ) := by simp [sum_const]

private lemma sum_neg_one_pow (k : ℕ) :
    ∑ j ∈ range (k + 1), ((-1 : ℂ) ^ j) = if Even k then (1 : ℂ) else 0 := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [sum_range_succ, ih]
      by_cases hk : Even k
      · have hodd : Odd (k + 1) := hk.add_one
        have hne : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hodd
        simp [hk, hne, Odd.neg_one_pow hodd]
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        have heven : Even (k + 1) := by
          obtain ⟨m, hm⟩ := hodd
          refine ⟨m + 1, ?_⟩
          omega
        simp [hk, heven, Odd.neg_one_pow hodd]

private lemma sum_chi_of_eq_neg_one {n : ℕ} {χ : DirichletCharacter ℂ n} {p : ℕ}
    (h : χ p = -1) (k : ℕ) :
    ∑ j ∈ range (k + 1), χ (p ^ j) = if Even k then (1 : ℂ) else 0 := by
  have hpow : ∀ j ∈ range (k + 1), χ (p ^ j) = (-1 : ℂ) ^ j := by
    intro j _
    rw [map_pow χ, h]
  rw [sum_congr rfl hpow]
  exact sum_neg_one_pow k

private lemma sum_chi_of_eq_zero {n : ℕ} {χ : DirichletCharacter ℂ n} {p : ℕ}
    (h : χ p = 0) (k : ℕ) :
    ∑ j ∈ range (k + 1), χ (p ^ j) = 1 := by
  refine (sum_eq_single_of_mem 0 (by simp) ?_).trans ?_
  · intro j hj hj0
    have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    rw [map_pow χ, h, zero_pow (Nat.ne_zero_of_lt hjpos)]
  · simp [MulChar.map_one]

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) =
      ∑ j ∈ range (k + 1), χ (p ^ j) := by
  have hvals := ClassNumberFormula.kroneckerSymbol_eq_zero_or_one_or_neg_one (discr K) p
  have hχp : χ p = 0 ∨ χ p = 1 ∨ χ p = -1 := by
    rw [hχ p]
    rcases hvals with h | h | h <;> simp [h]
  rcases hχp with h0 | h1 | hm1
  · rw [ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_chi_eq_zero K hK χ hχ p hp k h0,
      sum_chi_of_eq_zero h0 k]
  · rw [ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_chi_eq_one K hK χ hχ p hp k h1,
      sum_chi_of_eq_one h1 k]
  · rw [ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_chi_eq_neg_one K hK χ hχ p hp k hm1,
      sum_chi_of_eq_neg_one hm1 k]
