-- Prove2me | solution 1 for FactorialHypergraph.sum_inv_sq_primes_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:24:32.479486+00:00
-- url     : https://prove2.me/submissions/b387651d-6679-47af-9326-a84e78b8bfe7

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Theorems.hex_1f.hex_53.Thm_FactorialHypergraph_sum_inv_sq_Icc_le

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ p ∈ Nat.primesBelow (N + 1), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (sum_inv_sq_Icc_le N)
  · intro p hp
    rw [Nat.mem_primesBelow] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.two_le, by omega⟩
  · intro i _ _; positivity
end FactorialHypergraph
