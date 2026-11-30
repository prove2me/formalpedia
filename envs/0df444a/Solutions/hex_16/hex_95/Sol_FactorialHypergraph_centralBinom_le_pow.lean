-- Prove2me | solution 1 for FactorialHypergraph.centralBinom_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:56:29.117125+00:00
-- url     : https://prove2.me/submissions/afe36bd5-2d1a-41b4-b6bc-f47f67962664

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) (hn : 0 < n) :
    n.centralBinom ≤ (2 * n) ^ piCard (2 * n) := by
  classical
  set S := (Finset.range (2 * n + 1)).filter
    (fun p => (n.centralBinom).factorization p ≠ 0) with hS
  have hsub : S ⊆ Finset.range (2 * n + 1) := by rw [hS]; exact Finset.filter_subset _ _
  have h1 : (∏ p ∈ S, p ^ (n.centralBinom).factorization p) = n.centralBinom := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom n)
    refine Finset.prod_subset hsub ?_
    intro p hp hpS
    simp only [hS, Finset.mem_filter, not_and, not_not] at hpS
    rw [hpS hp, pow_zero]
  have h2 : ∀ p ∈ S, p ^ (n.centralBinom).factorization p ≤ 2 * n := by
    intro p _
    have := Nat.pow_factorization_choose_le (p := p) (n := 2 * n) (k := n) (by omega)
    simpa [Nat.centralBinom] using this
  have h3 : S ⊆ (Finset.range (2 * n + 1)).filter Nat.Prime := by
    intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨hp.1, ?_⟩
    by_contra hnp
    exact hp.2 (Nat.factorization_eq_zero_of_not_prime _ hnp)
  calc n.centralBinom = ∏ p ∈ S, p ^ (n.centralBinom).factorization p := h1.symm
    _ ≤ ∏ _p ∈ S, (2 * n) := Finset.prod_le_prod' h2
    _ = (2 * n) ^ S.card := by rw [Finset.prod_const]
    _ ≤ (2 * n) ^ piCard (2 * n) :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card h3)
end FactorialHypergraph
