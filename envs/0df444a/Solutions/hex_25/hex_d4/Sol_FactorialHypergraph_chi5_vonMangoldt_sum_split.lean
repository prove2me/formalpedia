-- Prove2me | solution 1 for FactorialHypergraph.chi5_vonMangoldt_sum_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:07:46.943513+00:00
-- url     : https://prove2.me/submissions/e8db1540-b48a-4979-b9e8-394d14c387cf

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_a1.hex_6d.Thm_FactorialHypergraph_primesLE_subset_Icc
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    U N = primeChiLogSum N + ∑ n ∈ (Finset.Icc 1 N) \ primesLE N, chi5 n * vonMangoldt n / n := by
  classical
  have heq : primeChiLogSum N = ∑ p ∈ primesLE N, chi5 p * vonMangoldt p / p :=
    Finset.sum_congr rfl fun p hp => by rw [vonMangoldt_apply_prime (mem_primesLE.mp hp).2]
  rw [U, heq, Finset.sum_sdiff_eq_sub (primesLE_subset_Icc N)]
  ring
end FactorialHypergraph
