-- Prove2me | solution 1 for LightningNetwork.RateBounds.eq_23_24_lower_bound_min
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:52.179653+00:00
-- url     : https://prove2.me/submissions/f0031764-9828-4dae-a694-2f86015fa6d0

import Mathlib
import Definitions.hex_35.hex_4e.Def_LightningNetwork_RateBounds_cschLowerBound

open LightningNetwork.RateBounds

private lemma cosh_term_step {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 2 ≤ k) :
    3 * ((2 * x) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) ≤
      x ^ 2 * ((2 * x) ^ k / (Nat.factorial k : ℝ)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ = x ^ 2 * ((2 * x) ^ k / (Nat.factorial k : ℝ)) *
        (12 / (((k : ℝ) + 1 + 1) * (k + 1))) := by
      rw [pow_add, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by nlinarith))

private lemma csch_sq_lower {x : ℝ} (hx : 0 < x) :
    1 / x ^ 2 - 1 / 3 ≤ 1 / Real.sinh x ^ 2 := by
  let a (n : ℕ) := (2 * x) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)
  have hs : HasSum a (Real.cosh (2 * x)) := Real.hasSum_cosh _
  have hstep (n : ℕ) : 3 * a (n + 2) ≤ x ^ 2 * a (n + 1) := by
    unfold a
    rw [show 2 * (n + 2) = 2 * (n + 1) + 2 by omega]
    exact cosh_term_step hx (by omega)
  have h := hasSum_le hstep (((hasSum_nat_add_iff' 2).mpr hs).mul_left 3)
    (((hasSum_nat_add_iff' 1).mpr hs).mul_left (x ^ 2))
  norm_num [Finset.sum_range_succ, a, Nat.factorial, Real.cosh_two_mul, Real.cosh_sq'] at h
  have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  field_simp
  linarith only [h]

theorem solution (B C κ : ℝ) (hB : 0 < B) (hC : 0 < C) (hκ : 0 < κ) :
    (∀ m : ℝ, 0 < m →
        cschLowerBound κ B C m
          < 2 * m + B / 2 * (1 / Real.sinh (κ * m / 2) ^ 2)
            - C / 2 * (1 / Real.sinh (κ / 2) ^ 2)) ∧
      (∀ m : ℝ, 0 < m →
        cschLowerBound κ B C ((2 * B / κ ^ 2) ^ (1 / 3 : ℝ)) ≤ cschLowerBound κ B C m) ∧
      cschLowerBound κ B C ((2 * B / κ ^ 2) ^ (1 / 3 : ℝ))
        = 3 * (2 * B / κ ^ 2) ^ (1 / 3 : ℝ) - B / 6 - 2 * C / κ ^ 2 := by
  constructor
  · intro m hm
    have hx : 0 < κ / 2 := by positivity
    have hu : 1 / Real.sinh (κ / 2) ^ 2 < 1 / (κ / 2) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_left₀ (Real.self_lt_sinh_iff.mpr hx) hx.le (by decide))
    unfold cschLowerBound
    rw [show B * (2 / (κ ^ 2 * m ^ 2) - 1 / 6) =
        B / 2 * (1 / (κ * m / 2) ^ 2 - 1 / 3) by field_simp; ring,
      show 2 * C / κ ^ 2 = C / 2 * (1 / (κ / 2) ^ 2) by field_simp]
    refine lt_of_le_of_lt ?_ (sub_lt_sub_left (mul_lt_mul_of_pos_left hu (by positivity)) _)
    exact sub_le_sub (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (csch_sq_lower (by positivity)) (by positivity))) le_rfl
  let t := (2 * B / κ ^ 2) ^ (1 / 3 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht3 : t ^ 3 = 2 * B / κ ^ 2 := by
    have hbase : 0 ≤ 2 * B / κ ^ 2 := by positivity
    simpa [t, one_div] using Real.rpow_inv_natCast_pow hbase (by decide : (3 : ℕ) ≠ 0)
  have hdiff (m : ℝ) (hm : 0 < m) :
      cschLowerBound κ B C m =
        3 * t - B / 6 - 2 * C / κ ^ 2 + (m - t) ^ 2 * (2 * m + t) / m ^ 2 := by
    calc
      _ = 2 * m + (2 * B / κ ^ 2) / m ^ 2 - B / 6 - 2 * C / κ ^ 2 := by
        unfold cschLowerBound
        field_simp
        ring
      _ = _ := by rw [← ht3]; field_simp; ring
  have hmin : cschLowerBound κ B C t = 3 * t - B / 6 - 2 * C / κ ^ 2 := by
    simpa using hdiff t ht
  refine ⟨?_, hmin⟩
  intro m hm
  change cschLowerBound κ B C t ≤ _
  rw [hmin, hdiff m hm]
  exact le_add_of_nonneg_right (by positivity)
