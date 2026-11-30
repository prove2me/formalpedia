-- Prove2me | solution 1 for FactorialHypergraph.log_eq_sum_factorization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:31:37.393304+00:00
-- url     : https://prove2.me/submissions/91ad8dc5-4ee3-4b77-8219-e7254373c102

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hSp : ∀ p ∈ S, p.Prime) (hS : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, ((n.factorization p : ℕ) : ℝ) * Real.log p := by
  classical
  have hnat : n = ∏ p ∈ S, p ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn]
    exact Finsupp.prod_of_support_subset _ (by simpa [Nat.support_factorization] using hS) _
      (fun p _ => pow_zero p)
  have hreal : (n : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (n.factorization p) := by
    exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) hnat
  rw [hreal, Real.log_prod]
  · exact Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
  · intro p hp
    have hp2 : (2 : ℕ) ≤ p := (hSp p hp).two_le
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hp2
    positivity
end FactorialHypergraph
