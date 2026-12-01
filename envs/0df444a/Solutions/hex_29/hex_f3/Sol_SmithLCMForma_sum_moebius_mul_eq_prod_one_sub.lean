-- Prove2me | solution 1 for SmithLCMForma.sum_moebius_mul_eq_prod_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:18.587017+00:00
-- url     : https://prove2.me/submissions/bf40414f-049b-42ec-8ddd-3e1b539ccaf1

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic
import Definitions.hex_e5.hex_a3.Def_SmithLCMForma
import Theorems.hex_71.hex_24.Thm_SmithLCMForma_dvd_radical_of_squarefree

set_option autoImplicit true
open ArithmeticFunction Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius
open SmithLCMForma
variable {R : Type*} [CommRing R]
namespace SmithLCMForma
theorem _root_.solution (f : ArithmeticFunction R)
    (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : R) * f d = ∏ p ∈ n.primeFactors, (1 - f p) := by
  have hrad : radical n ≠ 0 := (Nat.radical_pos n).ne'
  -- (1) la suma sobre n es la suma sobre su radical: lo que sobra tiene mu = 0
  have paso : ∑ d ∈ n.divisors, (μ d : R) * f d
      = ∑ d ∈ (radical n).divisors, (μ d : R) * f d := by
    refine (Finset.sum_subset ?_ ?_).symm
    · exact Nat.divisors_subset_of_dvd hn radical_dvd_self
    · intro d hd hno
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      have : ¬ Squarefree d := by
        intro hsq
        exact hno (Nat.mem_divisors.mpr ⟨dvd_radical_of_squarefree hn hdn hsq, hrad⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree this]
      simp
  -- (2) sobre el radical, que SI es libre de cuadrados, vale el lema de Mathlib
  rw [paso, ← hf.prodPrimeFactors_one_sub_of_squarefree f squarefree_radical,
      Nat.primeFactors_radical]
end SmithLCMForma
