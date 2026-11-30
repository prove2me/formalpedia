-- Prove2me | solution 2 for ClassNumberFormula.ideal_count_from_local_mul
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:25:44.346172+00:00
-- url     : https://prove2.me/submissions/83e54520-c966-43eb-9e84-02b3bb6ed9c3

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_b9.hex_b3.Thm_ClassNumberFormula_eq_sum_chi_of_multiplicative_local
import Theorems.hex_d8.hex_e0.Thm_ClassNumberFormula_sum_chi_multiplicative
import Theorems.hex_04.hex_ba.Thm_ClassNumberFormula_sum_chi_at_prime_pow

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField Finset

private lemma sum_chi_pow_natCast {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ) (k : ℕ) :
    (∑ j ∈ range (k + 1), χ (p ^ j)) = ∑ j ∈ range (k + 1), χ ↑(p ^ j) := by
  refine sum_congr rfl ?_
  intro j _
  -- `p^j` as `ℕ` vs `(p : ZMod N)^j` — same after `natCast_pow`.
  simp [Nat.cast_pow]

theorem solution (K : Type*) [Field K] [NumberField K]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    {n : ℕ} (hn : n ≠ 0)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n →
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} : ℂ) =
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ) *
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ))
    (hloc : ∀ (p : ℕ), p.Prime → ∀ k : ℕ,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) =
        ∑ j ∈ range (k + 1), χ (p ^ j)) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) =
      ∑ d ∈ n.divisors, χ d := by
  let a : ℕ → ℂ := fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)
  have h := ClassNumberFormula.eq_sum_chi_of_multiplicative_local
    (fun m => χ m) a
    (fun {m n} hm hn hmn => hmul hm hn hmn)
    (fun {m n} hm hn hmn => ClassNumberFormula.sum_chi_multiplicative χ hm hn hmn)
    (fun p hp k => (hloc p hp k).trans (sum_chi_pow_natCast χ p k))
    (fun p hp k => (ClassNumberFormula.sum_chi_at_prime_pow χ p hp k).trans (sum_chi_pow_natCast χ p k))
    hn
  simpa [a] using h
