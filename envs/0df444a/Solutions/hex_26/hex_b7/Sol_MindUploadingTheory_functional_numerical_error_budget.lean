-- Prove2me | solution 1 for MindUploadingTheory.functional_numerical_error_budget
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T23:10:39.718182+00:00
-- url     : https://prove2.me/submissions/7bda6107-7b17-4f25-b2d1-0cb41beb5b02

import Mathlib


theorem solution
    {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Z]
    (N : ℕ) (h L C delta round e0 K : ℝ)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hC : 0 ≤ C) (hd : 0 ≤ delta)
    (hr : 0 ≤ round) (he0 : 0 ≤ e0) (hK : 0 ≤ K)
    (f fhat : ℕ → E → E) (x xhat noise : ℕ → E) (g : E → Z)
    (hLip : ∀ n, n < N → ∀ a b, ‖f n a - f n b‖ ≤ L*‖a-b‖)
    (hmodel : ∀ n, n < N → ‖f n (xhat n) - fhat n (xhat n)‖ ≤ delta)
    (hloc : ∀ n, n < N → ‖x (n+1) - x n - h • f n (x n)‖ ≤ C*h^2)
    (hupdate : ∀ n, n < N → xhat (n+1) = xhat n + h • fhat n (xhat n) + noise n)
    (hround : ∀ n, n < N → ‖noise n‖ ≤ round)
    (hinit : ‖x 0 - xhat 0‖ ≤ e0)
    (hg : ∀ a b, dist (g a) (g b) ≤ K*‖a-b‖) :
    dist (g (x N)) (g (xhat N)) ≤
      K * ((1+h*L)^N * e0 + (C*h^2+h*delta+round) *
        ∑ j ∈ Finset.range N, (1+h*L)^j) := by
  have key : ∀ n, n ≤ N → ‖x n - xhat n‖ ≤ (1+h*L)^n * e0 + (C*h^2+h*delta+round) *
        ∑ j ∈ Finset.range n, (1+h*L)^j := by
    intro n
    induction n with
    | zero => intro _; simpa using hinit
    | succ n ih =>
      intro hn
      have hn' : n < N := hn
      have ih := ih hn'.le
      have h1 := hloc n hn'
      have h2 := hLip n hn' (x n) (xhat n)
      have h3 := hmodel n hn'
      have h4 := hround n hn'
      have heq : x (n+1) - xhat (n+1) = (x (n+1) - x n - h • f n (x n)) + (x n - xhat n)
          + h • (f n (x n) - f n (xhat n)) + h • (f n (xhat n) - fhat n (xhat n)) - noise n := by
        rw [hupdate n hn', smul_sub, smul_sub]; abel
      have hb : ‖x (n+1) - xhat (n+1)‖ ≤ C*h^2 + ‖x n - xhat n‖ + h * (L * ‖x n - xhat n‖) + h*delta + round := by
        rw [heq]
        have n1 := norm_sub_le ((x (n+1) - x n - h • f n (x n)) + (x n - xhat n)
          + h • (f n (x n) - f n (xhat n)) + h • (f n (xhat n) - fhat n (xhat n))) (noise n)
        have n2 := norm_add_le ((x (n+1) - x n - h • f n (x n)) + (x n - xhat n)
          + h • (f n (x n) - f n (xhat n))) (h • (f n (xhat n) - fhat n (xhat n)))
        have n3 := norm_add_le ((x (n+1) - x n - h • f n (x n)) + (x n - xhat n))
          (h • (f n (x n) - f n (xhat n)))
        have n4 := norm_add_le (x (n+1) - x n - h • f n (x n)) (x n - xhat n)
        have n5 : ‖h • (f n (x n) - f n (xhat n))‖ ≤ h * (L * ‖x n - xhat n‖) := by
          rw [norm_smul, Real.norm_of_nonneg hh]
          exact mul_le_mul_of_nonneg_left h2 hh
        have n6 : ‖h • (f n (xhat n) - fhat n (xhat n))‖ ≤ h * delta := by
          rw [norm_smul, Real.norm_of_nonneg hh]
          exact mul_le_mul_of_nonneg_left h3 hh
        linarith
      have hsum : ∑ j ∈ Finset.range (n+1), (1+h*L)^j = 1 + (1+h*L) * ∑ j ∈ Finset.range n, (1+h*L)^j := by
        rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      have hp : 0 ≤ 1 + h*L := by positivity
      have hr0 : 0 ≤ C*h^2+h*delta+round := by positivity
      rw [hsum, pow_succ]
      have : (1+h*L) * ‖x n - xhat n‖ ≤ (1+h*L) * ((1+h*L)^n * e0 + (C*h^2+h*delta+round) *
        ∑ j ∈ Finset.range n, (1+h*L)^j) := mul_le_mul_of_nonneg_left ih hp
      nlinarith
  have hfin := key N le_rfl
  calc dist (g (x N)) (g (xhat N)) ≤ K * ‖x N - xhat N‖ := by
        have := hg (x N) (xhat N); simpa using this
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin hK

