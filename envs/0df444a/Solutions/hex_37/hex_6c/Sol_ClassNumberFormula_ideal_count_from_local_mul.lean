-- Prove2me | solution 1 for ClassNumberFormula.ideal_count_from_local_mul
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:22:26.330844+00:00
-- url     : https://prove2.me/submissions/1184327a-7cc1-4650-8e8a-081e5a61b605

import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Divisors
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open NumberField ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- Ideal-norm counting as an arithmetic function (forced to vanish at `0`). -/
noncomputable def idealNormCount (K : Type*) [Field K] [NumberField K] :
    ArithmeticFunction ℂ :=
  toArithmeticFunction fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)

private lemma idealNormCount_apply {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (hn : n ≠ 0) :
    idealNormCount K n =
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) := by
  simp [idealNormCount, toArithmeticFunction, hn]

private lemma idealNormCount_one (K : Type*) [Field K] [NumberField K] :
    idealNormCount K 1 = 1 := by
  rw [idealNormCount_apply one_ne_zero]
  have hcard : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨⊤, Ideal.absNorm_eq_one_iff.mpr rfl⟩, ?_⟩
    intro ⟨I, hI⟩
    exact Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI)
  exact_mod_cast hcard

private lemma idealNormCount_isMultiplicative (K : Type*) [Field K] [NumberField K]
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n →
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} : ℂ) =
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ) *
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) :
    (idealNormCount K).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨idealNormCount_one K, ?_⟩
  intro m k hm hk hmk
  rw [idealNormCount_apply (mul_ne_zero hm hk), idealNormCount_apply hm,
    idealNormCount_apply hk]
  exact hmul hm hk hmk

private lemma zetaMul_eq_sum_divisors {N : ℕ} (χ : DirichletCharacter ℂ N) {t : ℕ}
    (ht : t ≠ 0) :
    χ.zetaMul t = ∑ d ∈ t.divisors, χ d := by
  -- Unfold `ζ * toArithmeticFunction χ` and cancel the zero-guard on nonzero divisors
  unfold DirichletCharacter.zetaMul
  rw [coe_zeta_mul_apply (R := ℂ) (f := toArithmeticFunction (χ ·))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  simp [toArithmeticFunction, hd0]

private lemma zetaMul_prime_pow_eq_sum {N : ℕ} (χ : DirichletCharacter ℂ N)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    χ.zetaMul (p ^ k) = ∑ j ∈ Finset.range (k + 1), χ (p ^ j) := by
  have hp0 : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [zetaMul_eq_sum_divisors χ hp0, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- `χ` is evaluated via `ℕ → ZMod N`, so `χ (p^j) = χ ((p : ℕ)^j)`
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
        ∑ j ∈ Finset.range (k + 1), χ (p ^ j)) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) =
      ∑ d ∈ n.divisors, χ d := by
  let a : ArithmeticFunction ℂ := idealNormCount K
  have ha_mul : a.IsMultiplicative := idealNormCount_isMultiplicative K hmul
  have hζχ_mul : χ.zetaMul.IsMultiplicative := χ.isMultiplicative_zetaMul
  have hpow : ∀ p i : ℕ, Nat.Prime p → a (p ^ i) = χ.zetaMul (p ^ i) := by
    intro p i hp
    have hp0 : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
    calc
      a (p ^ i) = (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ i} : ℂ) :=
        idealNormCount_apply hp0
      _ = ∑ j ∈ Finset.range (i + 1), χ (p ^ j) := hloc p hp i
      _ = χ.zetaMul (p ^ i) := (zetaMul_prime_pow_eq_sum χ hp i).symm
  have heq : a = χ.zetaMul :=
    (IsMultiplicative.eq_iff_eq_on_prime_powers a ha_mul χ.zetaMul hζχ_mul).mpr hpow
  calc
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) = a n :=
      (idealNormCount_apply hn).symm
    _ = χ.zetaMul n := by rw [heq]
    _ = ∑ d ∈ n.divisors, χ d := zetaMul_eq_sum_divisors χ hn
