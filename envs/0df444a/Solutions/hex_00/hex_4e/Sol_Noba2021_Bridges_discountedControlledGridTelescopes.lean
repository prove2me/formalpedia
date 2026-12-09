-- Prove2me | solution 1 for Noba2021.Bridges.discountedControlledGridTelescopes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:27:36.202826+00:00
-- url     : https://prove2.me/submissions/41164085-2dd5-482a-b81e-2524a0b1f9da

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
set_option autoImplicit false

theorem solution (N : ℕ) (δ D : ℝ) (hδ : 0≤δ) (hD : 0≤D)
    (b W L R C G V : ℕ → ℝ) (hb : ∀ i<N, b (i+1)∈Icc 0 1)
    (hStep : ∀ i<N, W (i+1)+L i-R i=b (i+1)*(V i+C i))
    (hApprox : ∀ i<N, |b (i+1)*V i-W i-δ*G i|≤δ*D) :
    |W N-W 0 + (∑ i ∈ Finset.range N, L i) -
      (∑ i ∈ Finset.range N, R i) -
      δ*(∑ i ∈ Finset.range N, G i) -
      (∑ i ∈ Finset.range N, b (i+1)*C i)|≤(N:ℝ)*δ*D := by
  let e (i : ℕ) := b (i+1)*V i-W i-δ*G i
  have he (i : ℕ) (hi : i∈Finset.range N) :
      e i = W (i+1)-W i + L i-R i-δ*G i-b (i+1)*C i := by
    have H := hStep i (Finset.mem_range.mp hi)
    dsimp [e]
    rw [mul_add] at H
    linarith
  have hE : |∑ i ∈ Finset.range N,e i|≤(N:ℝ)*δ*D :=
    (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i hi =>
      hApprox i (Finset.mem_range.mp hi))).trans_eq (by simp [mul_assoc]))
  have hs : (∑ i ∈ Finset.range N,e i) =
      W N-W 0 + (∑ i ∈ Finset.range N, L i) -
        (∑ i ∈ Finset.range N, R i) -
        δ*(∑ i ∈ Finset.range N, G i) -
        (∑ i ∈ Finset.range N, b (i+1)*C i) := by
    rw [Finset.sum_congr rfl he]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_range_sub,Finset.mul_sum]
  exact hs ▸ hE
