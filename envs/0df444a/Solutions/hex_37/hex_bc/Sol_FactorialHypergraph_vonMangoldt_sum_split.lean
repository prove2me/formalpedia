-- Prove2me | solution 1 for FactorialHypergraph.vonMangoldt_sum_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:04:05.100521+00:00
-- url     : https://prove2.me/submissions/afdc6d0c-999c-449f-83da-af2d98964f2d

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_a1.hex_6d.Thm_FactorialHypergraph_primesLE_subset_Icc
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, vonMangoldt n / n
      = primeLogSum N + ∑ n ∈ (Finset.Icc 1 N) \ primesLE N, vonMangoldt n / n := by
  classical
  have heq : primeLogSum N = ∑ p ∈ primesLE N, vonMangoldt p / p :=
    Finset.sum_congr rfl fun p hp => by rw [vonMangoldt_apply_prime (mem_primesLE.mp hp).2]
  rw [heq, Finset.sum_sdiff_eq_sub (primesLE_subset_Icc N)]
  ring
end FactorialHypergraph
