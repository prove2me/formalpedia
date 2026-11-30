-- Prove2me | solution 1 for FactorialHypergraph.sum_log_eq_sum_vonMangoldt_mul_floor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:39:24.77496+00:00
-- url     : https://prove2.me/submissions/1f8e7cbd-fd3d-4b7d-8fe0-e237381964e5

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Theorems.hex_ab.hex_06.Thm_FactorialHypergraph_sum_Icc_divisors_swap

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.log n
      = ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  have h := sum_Icc_divisors_swap N (fun d _ => (ArithmeticFunction.vonMangoldt d : ℝ))
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at h
  rw [show (∑ n ∈ Finset.Icc 1 N, Real.log n)
      = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d from
    Finset.sum_congr rfl fun n _ => ArithmeticFunction.vonMangoldt_sum.symm, h]
  exact Finset.sum_congr rfl fun d _ => mul_comm _ _
end FactorialHypergraph
