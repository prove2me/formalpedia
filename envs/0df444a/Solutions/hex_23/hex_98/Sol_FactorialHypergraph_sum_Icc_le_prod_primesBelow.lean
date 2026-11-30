-- Prove2me | solution 1 for FactorialHypergraph.sum_Icc_le_prod_primesBelow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:16:00.473865+00:00
-- url     : https://prove2.me/submissions/35bda3c6-2922-4f10-bd89-a7cbcb730da6

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Theorems.hex_d7.hex_1b.Thm_FactorialHypergraph_sum_smooth_le_prod

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) (N E : ℕ)
    (hE : N < 2 ^ (E + 1)) :
    ∑ m ∈ Finset.Icc 1 N, f m
      ≤ ∏ p ∈ Nat.primesBelow (N + 1), ∑ e ∈ Finset.range (E + 1), f (p ^ e) := by
  classical
  have hprime : ∀ p ∈ Nat.primesBelow (N + 1), p.Prime :=
    fun p hp => (Nat.mem_primesBelow.mp hp).2
  have hfilter :
      (Finset.Icc 1 N).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ Nat.primesBelow (N + 1))
        = Finset.Icc 1 N := by
    refine Finset.filter_true_of_mem ?_
    intro m hm q hq
    simp only [Finset.mem_Icc] at hm
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqm : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
    exact Nat.mem_primesBelow.mpr ⟨by omega, hqp⟩
  have := sum_smooth_le_prod f hf0 hf1 hmul N E hE (Nat.primesBelow (N + 1)) hprime
  rwa [hfilter] at this
end FactorialHypergraph
