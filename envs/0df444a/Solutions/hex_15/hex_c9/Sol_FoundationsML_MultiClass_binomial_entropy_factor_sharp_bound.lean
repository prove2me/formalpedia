-- Prove2me | solution 1 for FoundationsML.MultiClass.binomial_entropy_factor_sharp_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:11.110129+00:00
-- url     : https://prove2.me/submissions/3c79f8ec-29a9-4609-a50c-cb441cbf737e

import Mathlib

open Real Filter Topology

namespace KPE4Aux

lemma hser (x : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ => x ^ (2 * k + 2) / ((2 * k + 1) * (k + 1)))
      ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) := by
  have h1 := Real.hasSum_log_sub_log_of_abs_lt_one hx
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one hx2
  have h3 := (h1.mul_left x).sub h2
  have hpos1 : 0 < 1 - x := by linarith [neg_abs_le x, le_abs_self x]
  have hpos2 : 0 < 1 + x := by linarith [neg_abs_le x, le_abs_self x]
  have hlog : Real.log (1 - x ^ 2) = Real.log (1 - x) + Real.log (1 + x) := by
    rw [← Real.log_mul hpos1.ne' hpos2.ne']; ring_nf
  have ef : (fun k : ℕ => x ^ (2 * k + 2) / ((2 * k + 1) * (k + 1))) =
      fun b : ℕ => x * (2 * (1 / (2 * (b : ℝ) + 1)) * x ^ (2 * b + 1)) - (x ^ 2) ^ (b + 1) / (b + 1) := by
    funext k
    have hk1 : (0 : ℝ) < 2 * k + 1 := by positivity
    have hk2 : (0 : ℝ) < k + 1 := by positivity
    rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring]
    field_simp
    ring
  have ea : (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) =
      x * (Real.log (1 + x) - Real.log (1 - x)) - -Real.log (1 - x ^ 2) := by
    rw [hlog]; ring
  rw [ef, ea]; exact h3

lemma hexp (x : ℝ) (hx : |x| < 1) :
    (1 - x) ^ (1 - x) * (1 + x) ^ (1 + x) =
      Real.exp ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) := by
  have hpos1 : 0 < 1 - x := by linarith [neg_abs_le x, le_abs_self x]
  have hpos2 : 0 < 1 + x := by linarith [neg_abs_le x, le_abs_self x]
  rw [Real.rpow_def_of_pos hpos1, Real.rpow_def_of_pos hpos2, ← Real.exp_add]
  ring_nf

/-- continuous extension of the entropy function to `t = 1` -/
noncomputable def F (t : ℝ) : ℝ := -Real.negMulLog (1 - t) + (1 + t) * Real.log (1 + t)

lemma F_eq (t : ℝ) : F t = (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) := by
  unfold F Real.negMulLog; ring

lemma F_cont : ContinuousAt F 1 := by
  unfold F
  have h1 : ContinuousAt (fun t : ℝ => -Real.negMulLog (1 - t)) 1 :=
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).neg.continuousAt
  have h2 : ContinuousAt (fun t : ℝ => (1 + t) * Real.log (1 + t)) 1 :=
    (continuousAt_const.add continuousAt_id).mul
      ((continuousAt_const.add continuousAt_id).log (by norm_num))
  exact h1.add h2

lemma F_one : F 1 = Real.log 4 := by
  unfold F
  rw [show (1 : ℝ) - 1 = 0 by ring, Real.negMulLog_zero, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.log_pow]
  norm_num

lemma ratio_sum (y : ℝ) (hy : |y| < 1) (hy0 : y ≠ 0) :
    HasSum (fun k : ℕ => (y ^ 2) ^ k / ((2 * k + 1) * (k + 1))) (F y / y ^ 2) := by
  have h := (hser y hy).div_const (y ^ 2)
  rw [← F_eq] at h
  have e : (fun i : ℕ => y ^ (2 * i + 2) / ((2 * (i : ℝ) + 1) * (i + 1)) / y ^ 2) =
      fun k : ℕ => (y ^ 2) ^ k / ((2 * k + 1) * (k + 1)) := by
    funext k
    have : y ^ (2 * k + 2) = (y ^ 2) ^ k * y ^ 2 := by rw [← pow_mul, ← pow_add]
    rw [this]
    have : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
    field_simp
  rw [e] at h
  exact h

end KPE4Aux

open KPE4Aux

theorem solution :
    (∀ x : ℝ, |x| < 1 → (1 - x) ^ (1 - x) * (1 + x) ^ (1 + x) ≤ (4 : ℝ) ^ (x ^ 2)) ∧
    Tendsto (fun x : ℝ => (1 - x) ^ (1 - x) * (1 + x) ^ (1 + x)) (𝓝[<] 1) (𝓝 4) := by
  constructor
  · intro x hx
    rw [hexp x hx, ← F_eq, Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.2
    by_cases hx0 : x = 0
    · subst hx0; simp [F_eq]
    have hx2 : 0 < x ^ 2 := by positivity
    -- `F x / x² ≤ F t / t²` for `|x| < t < 1`
    have hmono : ∀ t : ℝ, |x| < t → t < 1 → F x / x ^ 2 ≤ F t / t ^ 2 := by
      intro t hxt ht1
      have ht0 : 0 < t := lt_of_le_of_lt (abs_nonneg x) hxt
      have hta : |t| < 1 := by rw [abs_of_pos ht0]; exact ht1
      have hsq : x ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hxt.le 2
      refine hasSum_le (fun k => ?_) (ratio_sum x hx hx0) (ratio_sum t hta ht0.ne')
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (sq_nonneg x) hsq k
    have hlim : Tendsto (fun t => F t / t ^ 2) (𝓝[<] 1) (𝓝 (Real.log 4)) := by
      have : ContinuousAt (fun t => F t / t ^ 2) 1 :=
        F_cont.div (continuousAt_id.pow 2) (by norm_num)
      have h := this.tendsto
      simp only [one_pow, div_one, F_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), F x / x ^ 2 ≤ F t / t ^ 2 := by
      filter_upwards [Ioo_mem_nhdsLT (show |x| < 1 from hx)] with t ht
      exact hmono t ht.1 ht.2
    have := ge_of_tendsto hlim hev
    rw [div_le_iff₀ hx2] at this
    linarith
  · have hc : ContinuousAt (fun t => Real.exp (F t)) 1 := Real.continuous_exp.continuousAt.comp F_cont
    have h := hc.tendsto
    rw [F_one, Real.exp_log (by norm_num)] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hta : |t| < 1 := by rw [abs_of_pos ht.1]; exact ht.2
    rw [hexp t hta, F_eq]
