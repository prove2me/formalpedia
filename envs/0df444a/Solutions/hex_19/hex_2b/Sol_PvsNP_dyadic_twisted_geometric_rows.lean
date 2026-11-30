-- Prove2me | solution 1 for PvsNP.dyadic_twisted_geometric_rows
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:42:52.353142+00:00
-- url     : https://prove2.me/submissions/bcbfdf51-56ae-49b1-a815-bc2cf9d6dee6

import Mathlib

set_option autoImplicit false

namespace NativeSymbolGeometricProof

/-- Consecutive powers at a dyadic cutoff can be expressed as a
product with only one factor per binary place. -/
theorem dyadic_geometric_product {R : Type} [CommSemiring R] (x : R) (width : ℕ) :
    (∑ e ∈ Finset.range (2^width), x^e) =
      ∏ i ∈ Finset.range width, (1+x^(2^i)) := by
  induction width with
  | zero => simp
  | succ width ih =>
      rw [show (2 : ℕ)^(width+1) = 2^width + 2^width by rw [pow_succ]; omega,
        Finset.sum_range_add, Finset.prod_range_succ]
      have second :
          (∑ i ∈ Finset.range (2^width), x^(2^width+i)) =
            x^(2^width) * ∑ i ∈ Finset.range (2^width), x^i := by
        simp_rw [pow_add, Finset.mul_sum]
      rw [second, ih]
      ring

/-- Evaluating a dense row whose coefficients are sums of twists of
geometric sequences needs only one geometric sum per payload and twist.
In the native construction the twists are Frobenius powers. -/
theorem twisted_geometric_rows {R J K : Type} [CommSemiring R]
    (features : Finset J) (twists : Finset K) (twist : K → R →+* R)
    (payload ratio : J → R) (u : R) (count : ℕ) :
    (∑ i ∈ Finset.range count,
      (∑ k ∈ twists, twist k (∑ j ∈ features, payload j * (ratio j)^i)) * u^i) =
      ∑ j ∈ features, ∑ k ∈ twists, twist k (payload j) *
        ∑ i ∈ Finset.range count, (twist k (ratio j) * u)^i := by
  calc
    _ = ∑ i ∈ Finset.range count, ∑ k ∈ twists, ∑ j ∈ features,
        twist k (payload j) * (twist k (ratio j) * u)^i := by
      simp_rw [map_sum, map_mul, map_pow, Finset.sum_mul, mul_pow, mul_assoc]
    _ = ∑ k ∈ twists, ∑ i ∈ Finset.range count, ∑ j ∈ features,
        twist k (payload j) * (twist k (ratio j) * u)^i := Finset.sum_comm
    _ = ∑ k ∈ twists, ∑ j ∈ features, ∑ i ∈ Finset.range count,
        twist k (payload j) * (twist k (ratio j) * u)^i := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]

/-- A dyadic dense row from twisted geometric coefficient sequences has
an evaluation formula with a logarithmic number of factors per term. -/
theorem dyadic_twisted_geometric_rows {R J K : Type} [CommSemiring R]
    (features : Finset J) (twists : Finset K) (twist : K → R →+* R)
    (payload ratio : J → R) (u : R) (width : ℕ) :
    (∑ i ∈ Finset.range (2^width),
      (∑ k ∈ twists, twist k (∑ j ∈ features, payload j * (ratio j)^i)) * u^i) =
      ∑ j ∈ features, ∑ k ∈ twists, twist k (payload j) *
        ∏ i ∈ Finset.range width, (1+(twist k (ratio j) * u)^(2^i)) := by
  rw [twisted_geometric_rows]
  simp_rw [dyadic_geometric_product]

end NativeSymbolGeometricProof

theorem solution {R J K : Type} [CommSemiring R]
    (features : Finset J) (twists : Finset K) (twist : K → R →+* R)
    (payload ratio : J → R) (u : R) (width : ℕ) :
    (∑ i ∈ Finset.range (2^width),
      (∑ k ∈ twists, twist k (∑ j ∈ features, payload j * (ratio j)^i)) * u^i) =
      ∑ j ∈ features, ∑ k ∈ twists, twist k (payload j) *
        ∏ i ∈ Finset.range width, (1+(twist k (ratio j) * u)^(2^i)) := by
  exact NativeSymbolGeometricProof.dyadic_twisted_geometric_rows features twists twist payload ratio u width

#print axioms solution
