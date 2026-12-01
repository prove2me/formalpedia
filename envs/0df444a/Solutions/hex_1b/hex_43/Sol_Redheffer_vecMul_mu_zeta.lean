-- Prove2me | solution 1 for Redheffer.vecMul_mu_zeta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:30.835291+00:00
-- url     : https://prove2.me/submissions/8314e34c-7c2f-4f55-9ffa-9e235d17d858

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Theorems.hex_e2.hex_56.Thm_Redheffer_suma_mu_divisores
import Theorems.hex_ba.hex_eb.Thm_Redheffer_fin_sum_eq_divisors_sum

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution (N : ℕ) :
    Matrix.vecMul (murow N) (zeta (N + 1)) = fun k => if k = 0 then (1 : ℤ) else 0 := by
  funext k
  simp only [Matrix.vecMul, dotProduct, murow, zeta]
  rw [show (∑ x : Fin (N + 1), (μ ((x : ℕ) + 1) : ℤ)
        * (if (x : ℕ) + 1 ∣ (k : ℕ) + 1 then (1 : ℤ) else 0))
      = ∑ x : Fin (N + 1), (if (x : ℕ) + 1 ∣ (k : ℕ) + 1 then (μ ((x : ℕ) + 1) : ℤ) else 0)
      from by apply Finset.sum_congr rfl; intro x _
              by_cases h : (x : ℕ) + 1 ∣ (k : ℕ) + 1 <;> simp [h]]
  rw [fin_sum_eq_divisors_sum (N + 1) ((k : ℕ) + 1) (by omega) (by omega)]
  rw [suma_mu_divisores]
  by_cases hk : k = 0 <;> simp [hk]
end Redheffer
