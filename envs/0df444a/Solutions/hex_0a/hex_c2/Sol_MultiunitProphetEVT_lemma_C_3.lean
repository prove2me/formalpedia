-- Prove2me | solution 1 for MultiunitProphetEVT.lemma_C_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:13:34.746311+00:00
-- url     : https://prove2.me/submissions/8c30111f-bd9f-4570-8478-f5ae39df4550

import Mathlib

open Filter

theorem solution (a b : ℝ) (ha : 0 < a) (x : ℕ → ℝ) (hx : ∃ C : ℝ, ∀ n : ℕ, |x n| ≤ C)
    (hrec : Tendsto (fun n : ℕ => (n : ℝ) * (x n - x (n - 1)) + a * x (n - 1) - b) atTop
      (nhds 0)) :
    Tendsto x atTop (nhds (b / a)) := by
  obtain ⟨C, hC⟩ := hx
  set y : ℕ → ℝ := fun n => x n - b / a with hy
  set e : ℕ → ℝ := fun n => (n : ℝ) * (x n - x (n - 1)) + a * x (n - 1) - b with he
  -- the recursion in centred form
  have hstep : ∀ n : ℕ, 1 ≤ n → y n = (1 - a / n) * y (n - 1) + e n / n := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [hy, he]
    field_simp
    ring
  have hyC : ∀ n, |y n| ≤ C + |b / a| := by
    intro n
    calc |y n| = |x n - b / a| := rfl
      _ ≤ |x n| + |b / a| := abs_sub _ _
      _ ≤ C + |b / a| := by linarith [hC n]
  set H : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) with hH
  have hHs : ∀ n : ℕ, 1 ≤ n → H n = H (n - 1) + 1 / (n : ℝ) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [hH, Finset.sum_range_succ, Nat.add_sub_cancel]
    push_cast; ring
  rw [show b / a = b / a + 0 by ring]
  have hyt : Tendsto y atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set c := ε / 3 with hc
    have hcpos : 0 < c := by positivity
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hrec) (a * c) (by positivity)
    obtain ⟨N2, hN2⟩ := exists_nat_ge a
    set N := max N1 N2 + 1 with hN
    set p : ℕ → ℝ := fun n => max (|y n| - c) 0 with hp
    have hp_step : ∀ n : ℕ, N < n → p n ≤ Real.exp (-(a / n)) * p (n - 1) := by
      intro n hn
      have hn1 : N1 ≤ n := by omega
      have hn2 : (N2 : ℝ) ≤ n := by exact_mod_cast (show N2 ≤ n by omega)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hen : |e n| < a * c := by
        have := hN1 n hn1
        simpa [Real.dist_eq, he] using this
      have h1 : 0 ≤ 1 - a / n := by
        rw [sub_nonneg, div_le_one hnpos]; linarith
      have hyn : |y n| ≤ (1 - a / n) * |y (n - 1)| + a * c / n := by
        rw [hstep n (by omega)]
        calc |(1 - a / n) * y (n - 1) + e n / n|
            ≤ |(1 - a / n) * y (n - 1)| + |e n / n| := abs_add_le _ _
          _ = (1 - a / n) * |y (n - 1)| + |e n| / n := by
              rw [abs_mul, abs_of_nonneg h1, abs_div, abs_of_pos hnpos]
          _ ≤ (1 - a / n) * |y (n - 1)| + a * c / n := by
              gcongr
      have hu : |y n| - c ≤ (1 - a / n) * (|y (n - 1)| - c) := by
        have : (1 - a / n) * (|y (n - 1)| - c) = (1 - a / n) * |y (n - 1)| + a * c / n - c := by
          ring
        linarith
      have hexp : 1 - a / n ≤ Real.exp (-(a / n)) := by
        have := Real.add_one_le_exp (-(a / n)); linarith
      have hp0 : 0 ≤ p (n - 1) := le_max_right _ _
      simp only [hp]
      apply max_le
      · calc |y n| - c ≤ (1 - a / n) * (|y (n - 1)| - c) := hu
          _ ≤ (1 - a / n) * max (|y (n - 1)| - c) 0 := by
              gcongr; exact le_max_left _ _
          _ ≤ Real.exp (-(a / n)) * max (|y (n - 1)| - c) 0 := by
              gcongr
      · exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    set q : ℕ → ℝ := fun n => p n * Real.exp (a * H n) with hq
    have hq_step : ∀ n : ℕ, N < n → q n ≤ q (n - 1) := by
      intro n hn
      simp only [hq]
      rw [hHs n (by omega), mul_add, Real.exp_add]
      have := hp_step n hn
      have e1 : Real.exp (a * (1 / (n : ℝ))) * Real.exp (-(a / n)) = 1 := by
        rw [← Real.exp_add]; simp [div_eq_mul_inv]
      calc p n * (Real.exp (a * H (n - 1)) * Real.exp (a * (1 / (n : ℝ))))
          ≤ Real.exp (-(a / n)) * p (n - 1) *
              (Real.exp (a * H (n - 1)) * Real.exp (a * (1 / (n : ℝ)))) := by
            gcongr
        _ = p (n - 1) * Real.exp (a * H (n - 1)) *
              (Real.exp (a * (1 / (n : ℝ))) * Real.exp (-(a / n))) := by ring
        _ = p (n - 1) * Real.exp (a * H (n - 1)) := by rw [e1, mul_one]
    have hq_le : ∀ n : ℕ, N ≤ n → q n ≤ q N := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_refl _
      | succ m hm ih => exact (hq_step (m + 1) (by omega)).trans (by simpa using ih)
    have hpq : ∀ n : ℕ, N ≤ n → p n ≤ q N * Real.exp (-(a * H n)) := by
      intro n hn
      have := hq_le n hn
      simp only [hq] at this
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact this
    -- exp(-a H n) → 0
    have hlim : Tendsto (fun n => q N * Real.exp (-(a * H n))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => a * H n) atTop atTop :=
        Tendsto.const_mul_atTop ha Real.tendsto_sum_range_one_div_nat_succ_atTop
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      simpa using h2.const_mul (q N)
    obtain ⟨N3, hN3⟩ := (Metric.tendsto_atTop.mp hlim) c hcpos
    refine ⟨max N N3, fun n hn => ?_⟩
    have h1 := hpq n (by omega)
    have h2 := hN3 n (by omega)
    rw [Real.dist_eq, sub_zero] at h2
    have h3 : p n < c := lt_of_le_of_lt h1 (lt_of_le_of_lt (le_abs_self _) h2)
    have h4 : |y n| - c < c := lt_of_le_of_lt (le_max_left _ _) h3
    rw [Real.dist_eq, sub_zero]
    linarith
  have := hyt.const_add (b / a)
  refine this.congr (fun n => ?_)
  simp [hy]
