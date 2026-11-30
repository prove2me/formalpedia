-- Prove2me | solution 1 for ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_chi_eq_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:27:03.401425+00:00
-- url     : https://prove2.me/submissions/598b8a33-e9b1-497e-9432-3865a51949f3

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_50.hex_85.Thm_ClassNumberFormula_chi_eq_neg_one_implies_inert
import Theorems.hex_21.hex_bd.Thm_ClassNumberFormula_ideal_count_norm_prime_pow_of_inert

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hχp : χ p = -1) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) =
      (if Even k then (1 : ℂ) else 0) := by
  obtain ⟨𝔓, hP, hN, hfact⟩ :=
    ClassNumberFormula.chi_eq_neg_one_implies_inert K hK χ hχ p hp hχp
  exact ClassNumberFormula.ideal_count_norm_prime_pow_of_inert K p hp k 𝔓 hP hN hfact
