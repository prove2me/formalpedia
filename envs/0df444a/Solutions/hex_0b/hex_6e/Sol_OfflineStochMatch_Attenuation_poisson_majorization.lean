-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.poisson_majorization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:10:45.195756+00:00
-- url     : https://prove2.me/submissions/807acace-674f-4ad0-8c17-b3a0cf050ebe

import Mathlib

namespace OfflineStochMatch.Attenuation.K5Aux

open MeasureTheory intervalIntegral

/-- Poisson pmf `Q_k(x) = e^{-xλ}(xλ)^k/k!`. -/
noncomputable def Q (lam : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(x * lam)) * (x * lam) ^ k / (k.factorial : ℝ)

/-- Poisson cdf `R_m(x) = Σ_{k ≤ m} Q_k(x)`. -/
noncomputable def R (lam : ℝ) (m : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range (m + 1), Q lam k x

theorem Q_zero_deriv (lam x : ℝ) : HasDerivAt (Q lam 0) (-lam * Q lam 0 x) x := by
  unfold Q
  have := ((hasDerivAt_id x).mul_const lam).neg.exp
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  exact this.congr_deriv (by simp; ring)

theorem Q_succ_deriv (lam x : ℝ) (k : ℕ) :
    HasDerivAt (Q lam (k + 1)) (lam * (Q lam k x - Q lam (k + 1) x)) x := by
  unfold Q
  have h1 : HasDerivAt (fun x => Real.exp (-(x * lam))) (Real.exp (-(x * lam)) * (-lam)) x := by
    have := ((hasDerivAt_id x).mul_const lam).neg.exp
    simpa using this
  have h2 : HasDerivAt (fun x => (x * lam) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (x * lam) ^ k * lam) x := by
    have := (hasDerivAt_pow (k + 1) (x * lam)).comp x ((hasDerivAt_id x).mul_const lam)
    exact this.congr_deriv (by simp)
  have := (h1.mul h2).div_const ((k + 1).factorial : ℝ)
  refine this.congr_deriv ?_
  rw [Nat.factorial_succ]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem R_deriv (lam x : ℝ) (m : ℕ) : HasDerivAt (R lam m) (-lam * Q lam m x) x := by
  induction m with
  | zero =>
    unfold R; simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    exact Q_zero_deriv lam x
  | succ m ih =>
    have heq : R lam (m + 1) = fun x => R lam m x + Q lam (m + 1) x := by
      funext y; unfold R; rw [Finset.sum_range_succ]
    rw [heq]
    exact (ih.add (Q_succ_deriv lam x m)).congr_deriv (by ring)

theorem Q_cont (lam : ℝ) (k : ℕ) : Continuous (Q lam k) := by unfold Q; fun_prop
theorem R_cont (lam : ℝ) (m : ℕ) : Continuous (R lam m) := by unfold R Q; fun_prop

theorem Q_zero_at (lam : ℝ) (k : ℕ) : Q lam k 0 = if k = 0 then 1 else 0 := by
  unfold Q; rcases k with _ | k <;> simp

theorem R_at_zero (lam : ℝ) (m : ℕ) : R lam m 0 = 1 := by
  unfold R
  rw [Finset.sum_eq_single 0]
  · simp [Q_zero_at]
  · intro b _ hb; simp [Q_zero_at, hb]
  · simp

theorem H_deriv (lam : ℝ) (hlam : lam ≠ 0) (x : ℝ) (m : ℕ) :
    HasDerivAt (fun x => -(1 / lam) * ∑ k ∈ Finset.range (m + 1), R lam k x) (R lam m x) x := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have := (R_deriv lam x 0).const_mul (-(1 / lam))
    refine this.congr_deriv ?_
    unfold R; simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    field_simp
  | succ m ih =>
    have heq : (fun x => -(1 / lam) * ∑ k ∈ Finset.range (m + 1 + 1), R lam k x) =
        fun x => -(1 / lam) * ∑ k ∈ Finset.range (m + 1), R lam k x + -(1 / lam) * R lam (m + 1) x := by
      funext y; rw [Finset.sum_range_succ]; ring
    rw [heq]
    have := ih.add ((R_deriv lam x (m + 1)).const_mul (-(1 / lam)))
    refine this.congr_deriv ?_
    have : R lam (m + 1) x = R lam m x + Q lam (m + 1) x := by unfold R; rw [Finset.sum_range_succ]
    rw [this]; field_simp

/-- `∫₀¹ R_m = (m + 1 - Σ_{k ≤ m} R_k(1)) / λ`. -/
theorem integral_R (lam : ℝ) (hlam : lam ≠ 0) (m : ℕ) :
    ∫ x in (0 : ℝ)..1, R lam m x =
      ((m + 1 : ℝ) - ∑ k ∈ Finset.range (m + 1), R lam k 1) / lam := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H_deriv lam hlam x m)
    ((R_cont lam m).intervalIntegrable _ _)]
  simp only [R_at_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

/-- Partial exponential sums `E_k(λ) = Σ_{j ≤ k} λ^j/j!`. -/
noncomputable def Ex (lam : ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), lam ^ j / (j.factorial : ℝ)

theorem R_one (lam : ℝ) (k : ℕ) : R lam k 1 = Real.exp (-lam) * Ex lam k := by
  unfold R Q Ex; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; simp; ring

theorem U_identity (lam : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), Ex lam k =
      lam ^ (m + 1) / (m.factorial : ℝ) + ((m : ℝ) + 1 - lam) * Ex lam m := by
  induction m with
  | zero => simp [Ex]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hE : Ex lam (m + 1) = Ex lam m + lam ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      unfold Ex; rw [Finset.sum_range_succ]
    rw [hE, Nat.factorial_succ]
    have hf : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Closed form of `∫₀¹ P_{m+1}` with `λ = m`. -/
theorem integral_P (m : ℕ) (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..1, R (m : ℝ) m x =
      ((m : ℝ) + 1 - Real.exp (-(m : ℝ)) * ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ) + Ex m m)) / m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [integral_R _ hm0 m]
  congr 2
  simp only [R_one]
  rw [← Finset.mul_sum, U_identity]
  ring

theorem Ex_le_exp (lam : ℝ) (h : 0 ≤ lam) (k : ℕ) : Ex lam k ≤ Real.exp lam :=
  Real.sum_le_exp_of_nonneg h (k + 1)

/-- `π(m) = e^{-m} m^m / m!`. -/
noncomputable def piM (m : ℕ) : ℝ := Real.exp (-(m : ℝ)) * (m : ℝ) ^ m / (m.factorial : ℝ)

theorem integral_P_ge (m : ℕ) (hm : 1 ≤ m) : 1 - piM m ≤ ∫ x in (0 : ℝ)..1, R (m : ℝ) m x := by
  rw [integral_P m hm]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hE := Ex_le_exp (m : ℝ) hm0.le m
  have h1 : Real.exp (-(m : ℝ)) * Ex m m ≤ 1 := by
    calc _ ≤ Real.exp (-(m : ℝ)) * Real.exp m := by
          exact mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ hm0]
  unfold piM
  have : Real.exp (-(m : ℝ)) * ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ)) =
      (Real.exp (-(m : ℝ)) * (m : ℝ) ^ m / (m.factorial : ℝ)) * m := by ring
  nlinarith [this]

theorem piM_succ_le (m : ℕ) (hm : 1 ≤ m) : piM (m + 1) ≤ piM m := by
  unfold piM
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- (1 + 1/m)^m ≤ e
  have hb : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 / (m : ℝ))
    have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / m)) m
    rw [← Real.exp_nat_mul] at this
    have e1 : (m : ℝ) * (1 / m) = 1 := by field_simp
    rw [e1] at this; exact this
  have hpow : ((m : ℝ) + 1) ^ m = (m : ℝ) ^ m * (1 + 1 / (m : ℝ)) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  rw [Nat.factorial_succ]
  push_cast
  have hexp : Real.exp (-((m : ℝ) + 1)) = Real.exp (-(m : ℝ)) * Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp, pow_succ, hpow]
  have hf : (0 : ℝ) < m.factorial := by positivity
  have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-(m : ℝ))
  have hmp : (0 : ℝ) < (m : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ (by positivity) hf]
  have key : Real.exp (-1) * (1 + 1 / (m : ℝ)) ^ m ≤ 1 := by
    nlinarith [Real.exp_pos (-1)]
  have : Real.exp (-(m : ℝ)) * Real.exp (-1) * ((m : ℝ) ^ m * (1 + 1 / (m : ℝ)) ^ m * ((m : ℝ) + 1)) *
      (m.factorial : ℝ) = (Real.exp (-(m : ℝ)) * (m : ℝ) ^ m * ((m : ℝ) + 1) * (m.factorial : ℝ)) *
      (Real.exp (-1) * (1 + 1 / (m : ℝ)) ^ m) := by ring
  rw [this]
  have hpos : 0 ≤ Real.exp (-(m : ℝ)) * (m : ℝ) ^ m * ((m : ℝ) + 1) * (m.factorial : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key hpos]

theorem piM_le_14 (m : ℕ) (hm : 14 ≤ m) : piM m ≤ piM 14 := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (piM_succ_le m (by omega)).trans ih

theorem exp_neg_nat_bounds (n : ℕ) :
    (0.36787944116 : ℝ) ^ n ≤ Real.exp (-(n : ℝ)) ∧ Real.exp (-(n : ℝ)) ≤ (0.3678794412 : ℝ) ^ n := by
  have h : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h]
  have l := Real.exp_neg_one_gt_d9
  have u := Real.exp_neg_one_lt_d9
  exact ⟨pow_le_pow_left₀ (by norm_num) l.le n, pow_le_pow_left₀ (Real.exp_pos _).le u.le n⟩

theorem I2_le : ∫ x in (0 : ℝ)..1, R ((2 : ℕ) : ℝ) 2 x ≤ (3 - (0.36787944116 : ℝ) ^ 2 * 9) / 2 := by
  rw [integral_P 2 (by norm_num)]
  obtain ⟨hl, -⟩ := exp_neg_nat_bounds 2
  have hEx : Ex ((2 : ℕ) : ℝ) 2 = 5 := by
    simp [Ex, Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hEx]
  push_cast at hl ⊢
  norm_num [Nat.factorial]
  nlinarith

theorem Im_ge (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) + 1 - (0.3678794412 : ℝ) ^ m * ((m : ℝ) ^ (m + 1) / (m.factorial : ℝ) + Ex m m)) / m
      ≤ ∫ x in (0 : ℝ)..1, R (m : ℝ) m x := by
  rw [integral_P m hm]
  obtain ⟨-, hu⟩ := exp_neg_nat_bounds m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  apply div_le_div_of_nonneg_right _ hm0.le
  have hC : 0 ≤ (m : ℝ) ^ (m + 1) / (m.factorial : ℝ) + Ex m m := by
    unfold Ex; positivity
  nlinarith [mul_le_mul_of_nonneg_right hu hC]

/-- Patience monotonicity at `Z = 1`: `∫₀¹ P_3 ≤ ∫₀¹ P_{m+1}` for `m ≥ 2`. -/
theorem int_one_ge (m : ℕ) (hm : 2 ≤ m) :
    ∫ x in (0 : ℝ)..1, R ((2 : ℕ) : ℝ) 2 x ≤ ∫ x in (0 : ℝ)..1, R (m : ℝ) m x := by
  rcases Nat.eq_or_lt_of_le hm with h2 | h2
  · subst h2; exact le_rfl
  refine I2_le.trans ?_
  rcases Nat.lt_or_ge m 14 with h | h
  · refine le_trans ?_ (Im_ge m (by omega))
    interval_cases m <;> simp [Ex, Finset.sum_range_succ, Nat.factorial] <;> norm_num
  · refine le_trans ?_ (integral_P_ge m (by omega))
    have h14 := piM_le_14 m h
    have hp : piM 14 ≤ (0.3678794412 : ℝ) ^ 14 * (14 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ) := by
      unfold piM
      obtain ⟨-, hu⟩ := exp_neg_nat_bounds 14
      push_cast at hu ⊢
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hu (by positivity)
    have : (0.3678794412 : ℝ) ^ 14 * (14 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ) ≤
        1 - (3 - (0.36787944116 : ℝ) ^ 2 * 9) / 2 := by
      norm_num [Nat.factorial]
    linarith

/-- If `D(0) = 0`, `D'` changes sign at most once (from `≥ 0` to `< 0`) on `[0,1]`, and
`∫₀¹ D ≥ 0`, then every cumulative integral `∫₀^Z D` is non-negative. -/
theorem cum_nonneg_of_single_crossing (D D' : ℝ → ℝ) (hd : ∀ x, HasDerivAt D (D' x) x)
    (hD0 : D 0 = 0)
    (hsc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → D' a < 0 → D' b < 0)
    (hI : 0 ≤ ∫ x in (0 : ℝ)..1, D x) (Z : ℝ) (hZ : Z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∫ x in (0 : ℝ)..Z, D x := by
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have claim : ∀ s ∈ Set.Icc (0 : ℝ) 1, D s < 0 → ∀ y ∈ Set.Icc s 1, D y < 0 := by
    intro s hs hDs y hy
    have hs0 : 0 < s := by
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h, hD0] at hDs; exact absurd hDs (lt_irrefl _)
      · exact h
    obtain ⟨a, ha, hDa⟩ := exists_hasDerivAt_eq_slope D D' hs0 hDc.continuousOn
      (fun x _ => hd x)
    have hDa' : D' a < 0 := by
      rw [hDa, hD0, sub_zero, sub_zero]; exact div_neg_of_neg_of_pos hDs hs0
    have hanti : AntitoneOn D (Set.Icc a 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a 1) hDc.continuousOn
      · intro x _; exact (hd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hd x).deriv]
        exact (hsc a x ha.1.le hx.1.le hx.2.le hDa').le
    have := hanti ⟨ha.2.le, hs.2⟩ ⟨ha.2.le.trans hy.1, hy.2⟩ hy.1
    linarith
  by_cases hZn : D Z < 0
  · have hneg : ∫ x in Z..1, D x ≤ 0 := by
      have : 0 ≤ ∫ x in Z..1, -D x :=
        intervalIntegral.integral_nonneg hZ.2
          (fun x hx => by linarith [claim Z hZ hZn x ⟨hx.1, hx.2⟩])
      have e : ∫ x in Z..1, -D x = -∫ x in Z..1, D x := intervalIntegral.integral_neg
      linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hDc.intervalIntegrable (μ := MeasureTheory.volume) 0 Z)
      (hDc.intervalIntegrable (μ := MeasureTheory.volume) Z 1)
    linarith
  · apply intervalIntegral.integral_nonneg hZ.1
    intro x hx
    by_contra hx'
    push Not at hx'
    exact hZn (claim x ⟨hx.1, hx.2.trans hZ.2⟩ hx' Z ⟨hx.2, hZ.2⟩)

theorem xexp_mono (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    a * Real.exp (-a) ≤ b * Real.exp (-b) := by
  have hb0 : 0 < b := ha.trans_le hab
  have h1 := Real.add_one_le_exp (a - b)
  have h2 : a ≤ b * (1 + (a - b)) := by nlinarith
  have h3 : a ≤ b * Real.exp (a - b) := h2.trans (mul_le_mul_of_nonneg_left (by linarith) hb0.le)
  have : b * Real.exp (a - b) * Real.exp (-a) = b * Real.exp (-b) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  calc a * Real.exp (-a) ≤ b * Real.exp (a - b) * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := this

/-- Derivative of `R_m(·) - R_2(·)` changes sign at most once on `[0,1]`. -/
theorem sc_P (m : ℕ) (hm : 2 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : -(m : ℝ) * Q m m a - -((2 : ℕ) : ℝ) * Q ((2 : ℕ) : ℝ) 2 a < 0) :
    -(m : ℝ) * Q m m b - -((2 : ℕ) : ℝ) * Q ((2 : ℕ) : ℝ) 2 b < 0 := by
  -- write  m Q_m(x) = C x² e^{-2x} φ(x)^{m-2},  2 Q_2(x) = 4 x² e^{-2x}
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  set C : ℝ := ((k + 2 : ℕ) : ℝ) ^ (k + 2 + 1) / ((k + 2).factorial : ℝ) with hC
  have form : ∀ x : ℝ, -((k + 2 : ℕ) : ℝ) * Q ((k + 2 : ℕ) : ℝ) (k + 2) x -
      -((2 : ℕ) : ℝ) * Q ((2 : ℕ) : ℝ) 2 x
      = x ^ 2 * Real.exp (-(2 * x)) * (4 - C * (x * Real.exp (-x)) ^ k) := by
    intro x
    unfold Q
    rw [hC]
    push_cast
    have e1 : Real.exp (-(x * ((k : ℝ) + 2))) = Real.exp (-(2 * x)) * Real.exp (-x) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(x * 2)) = Real.exp (-(2 * x)) := by ring_nf
    rw [e1, e2]
    simp only [Nat.factorial_two, mul_pow]
    push_cast
    ring
  rw [form] at h ⊢
  have ha0 : 0 < a := by
    rcases eq_or_lt_of_le ha with h0 | h0
    · subst h0; simp at h
    · exact h0
  have hb0 : 0 < b := ha0.trans_le hab
  have hpa : 0 < a ^ 2 * Real.exp (-(2 * a)) := by positivity
  have hpb : 0 < b ^ 2 * Real.exp (-(2 * b)) := by positivity
  have h4a : 4 - C * (a * Real.exp (-a)) ^ k < 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_nonneg hpa.le hc]
  have hmono : (a * Real.exp (-a)) ^ k ≤ (b * Real.exp (-b)) ^ k :=
    pow_le_pow_left₀ (by positivity) (xexp_mono a b ha0 hab hb) k
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have h4b : 4 - C * (b * Real.exp (-b)) ^ k < 0 := by nlinarith [mul_le_mul_of_nonneg_left hmono hC0]
  exact mul_neg_of_pos_of_neg hpb h4b

theorem poisson_maj_R (m : ℕ) (hm : 2 ≤ m) (Z : ℝ) (hZ : Z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..Z, R ((2 : ℕ) : ℝ) 2 x ≤ ∫ x in (0 : ℝ)..Z, R (m : ℝ) m x := by
  have key := cum_nonneg_of_single_crossing (fun x => R (m : ℝ) m x - R ((2 : ℕ) : ℝ) 2 x)
    (fun x => -(m : ℝ) * Q m m x - -((2 : ℕ) : ℝ) * Q ((2 : ℕ) : ℝ) 2 x)
    (fun x => (R_deriv _ x m).sub (R_deriv _ x 2))
    (by simp [R_at_zero])
    (fun a b ha hab hb h => sc_P m hm a b ha hab hb h)
    (by
      rw [intervalIntegral.integral_sub ((R_cont _ _).intervalIntegrable _ _)
        ((R_cont _ _).intervalIntegrable _ _)]
      linarith [int_one_ge m hm])
    Z hZ
  rw [intervalIntegral.integral_sub ((R_cont _ _).intervalIntegrable _ _)
    ((R_cont _ _).intervalIntegrable _ _)] at key
  linarith

end OfflineStochMatch.Attenuation.K5Aux

open OfflineStochMatch.Attenuation.K5Aux in
theorem solution (n : ℕ) (hn : 3 ≤ n) (Z : ℝ) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) :
    ∫ x in (0 : ℝ)..Z, ∑ k ∈ Finset.range 3,
          Real.exp (-(x * 2)) * (x * 2) ^ k / (k.factorial : ℝ)
      ≤ ∫ x in (0 : ℝ)..Z, ∑ k ∈ Finset.range n,
          Real.exp (-(x * ((n : ℝ) - 1))) * (x * ((n : ℝ) - 1)) ^ k / (k.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have key := poisson_maj_R m hm Z ⟨hZ0, hZ1⟩
  have e1 : (fun x => R ((2 : ℕ) : ℝ) 2 x) = fun x => ∑ k ∈ Finset.range 3,
      Real.exp (-(x * 2)) * (x * 2) ^ k / (k.factorial : ℝ) := by
    funext x; unfold R Q; push_cast; rfl
  have e2 : (fun x => R (m : ℝ) m x) = fun x => ∑ k ∈ Finset.range (m + 1),
      Real.exp (-(x * (((m + 1 : ℕ) : ℝ) - 1))) * (x * (((m + 1 : ℕ) : ℝ) - 1)) ^ k /
        (k.factorial : ℝ) := by
    funext x; unfold R Q; push_cast; ring_nf
  simp only [e1, e2] at key
  exact key
