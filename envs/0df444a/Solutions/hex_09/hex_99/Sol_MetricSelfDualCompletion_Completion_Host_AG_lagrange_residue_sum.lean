-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.lagrange_residue_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:39:32.429126+00:00
-- url     : https://prove2.me/submissions/ea4a7b66-9d45-4c53-a788-e17ff3100e26

import Mathlib
theorem solution {K : Type} [Field K] [DecidableEq K] (s : Finset K) (p : Polynomial K)
    (hp : p.natDegree + 2 ≤ s.card) :
    ∑ β ∈ s, p.eval β * ∏ γ ∈ s.erase β, (β - γ)⁻¹ = 0 := by
  have hdeg : p.degree < s.card := by
    calc p.degree ≤ p.natDegree := Polynomial.degree_le_natDegree
      _ < s.card := by exact_mod_cast (by omega : p.natDegree < s.card)
  have h := Lagrange.coeff_eq_sum (s := s) (v := id) (Set.injOn_id _) hdeg
  have h0 : p.coeff (s.card - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h0] at h
  rw [h]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_inv_distrib, div_eq_mul_inv]
  rfl
