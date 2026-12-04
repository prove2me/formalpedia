-- Prove2me | solution 1 for LL_S143LogIntegralSub.integral_log_one_add_div
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:50:24.731607+00:00
-- url     : https://prove2.me/submissions/426e69aa-0fdc-4834-a422-ef45b55a9203

import Mathlib
import Definitions.hex_9f.hex_da.Def_LL_S143LogIntegralSub_T

open Real MeasureTheory

namespace LL_S143LogIntegralSub_Aux

noncomputable def F (x : ℝ) : ℝ := ∑' h : ℕ, (-1 : ℝ) ^ h * x ^ (h + 1) / ((h : ℝ) + 1) ^ 2

lemma hasSum_inv_sq : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using h

lemma hasSum_alt : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 12) := by
  have hA := hasSum_inv_sq
  have eo : (fun k : ℕ => 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) =
      fun k : ℕ => 1 / 4 * (1 / ((k : ℝ) + 1) ^ 2) := by
    funext k; push_cast; field_simp; ring
  have hodd : HasSum (fun k : ℕ => 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) (π ^ 2 / 24) := by
    rw [eo]
    have := hA.mul_left (1 / 4)
    rwa [show 1 / 4 * (π ^ 2 / 6) = π ^ 2 / 24 by ring] at this
  have hsE : Summable (fun k : ℕ => 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2) :=
    hA.summable.comp_injective (f := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (i := fun k : ℕ => 2 * k) (mul_right_injective₀ (two_ne_zero' ℕ))
  have hE := hsE.hasSum
  have hsum := HasSum.even_add_odd (f := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) hE hodd
  have hEv : ∑' k : ℕ, 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2 = π ^ 2 / 6 - π ^ 2 / 24 := by
    have := hsum.unique hA; linarith
  rw [hEv] at hE
  have e1 : (fun k : ℕ => (-1 : ℝ) ^ (2 * k) * 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2) =
      fun k : ℕ => 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2 := by
    funext k; rw [pow_mul]; norm_num
  have e2 : (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) * 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) =
      fun k : ℕ => -(1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    funext k; rw [pow_succ, pow_mul]; norm_num; ring
  have h1 : HasSum (fun k : ℕ => (-1 : ℝ) ^ (2 * k) * 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2)
      (π ^ 2 / 6 - π ^ 2 / 24) := by rw [e1]; exact hE
  have h2 : HasSum (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) * 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2)
      (-(π ^ 2 / 24)) := by rw [e2]; exact hodd.neg
  have := HasSum.even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n * 1 / ((n : ℝ) + 1) ^ 2) h1 h2
  rwa [show π ^ 2 / 6 - π ^ 2 / 24 + -(π ^ 2 / 24) = π ^ 2 / 12 by ring] at this

lemma hasSum_log (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ n / ((n : ℝ) + 1)) (log (1 + x) / x) := by
  have habs : |(-x)| < 1 := by rw [abs_neg, abs_of_pos hx0]; exact hx1
  have h := ((hasSum_pow_div_log_of_abs_lt_one habs).neg).div_const x
  rw [sub_neg_eq_add, neg_neg] at h
  have hx : x ≠ 0 := hx0.ne'
  have e : (fun n : ℕ => (-1 : ℝ) ^ n * x ^ n / ((n : ℝ) + 1)) =
      fun n : ℕ => -((-x) ^ (n + 1) / ((n : ℝ) + 1)) / x := by
    funext n
    rw [neg_pow x, pow_succ (-1 : ℝ), pow_succ x]
    field_simp
  rw [e]; exact h

lemma hasDerivAt_F (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt F (log (1 + x) / x) x := by
  set r : ℝ := (1 + x) / 2 with hr
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr0 : 0 < r := by rw [hr]; linarith
  have key := hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => r ^ n)
    (g := fun (n : ℕ) (y : ℝ) => (-1 : ℝ) ^ n * y ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
    (g' := fun (n : ℕ) (y : ℝ) => (-1 : ℝ) ^ n * y ^ n / ((n : ℝ) + 1))
    (t := Set.Ioo (-r) r) (y₀ := 0) (y := x)
    (summable_geometric_of_lt_one hr0.le hr1) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      have := ((hasDerivAt_pow (n + 1) y).const_mul ((-1 : ℝ) ^ n)).div_const (((n : ℝ) + 1) ^ 2)
      refine this.congr_deriv ?_
      rw [Nat.add_sub_cancel]; push_cast; field_simp)
    (fun n y hy => by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
      have hy' : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      calc |y| ^ n / ((n : ℝ) + 1) ≤ |y| ^ n := div_le_self (by positivity) hn
        _ ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg y) hy' n)
    (by simp [hr0]) (by simp)
    (by constructor <;> linarith)
  rw [(hasSum_log x hx0 hx1).tsum_eq] at key
  exact key

lemma continuousOn_F : ContinuousOn F (Set.Icc 0 1) := by
  apply continuousOn_tsum (u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
  · intro i; fun_prop
  · exact hasSum_inv_sq.summable
  · intro n x hx
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2), abs_of_nonneg hx.1]
    gcongr
    exact pow_le_one₀ hx.1 hx.2

lemma F_one : F 1 = π ^ 2 / 12 := by
  unfold F
  simpa using hasSum_alt.tsum_eq

end LL_S143LogIntegralSub_Aux

open LL_S143LogIntegralSub_Aux in
theorem solution (z : ℝ) (hz : 1 ≤ z) :
    (∫ t in Set.Ioc (1 / z) 1, log (1 + t) / t) =
      π ^ 2 / 12 - LL_S143LogIntegralSub.T z / 2 := by
  have hz0 : 0 < z := by linarith
  have ha0 : 0 < 1 / z := by positivity
  have ha1 : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  rw [← intervalIntegral.integral_of_le ha1]
  have hT : LL_S143LogIntegralSub.T z = 2 * F (1 / z) := by
    unfold LL_S143LogIntegralSub.T F
    rw [← tsum_mul_left]
    congr 1; funext h
    rw [div_pow, one_pow]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha1
    (continuousOn_F.mono (Set.Icc_subset_Icc ha0.le le_rfl))
    (fun x hx => hasDerivAt_F x (ha0.trans hx.1) hx.2), F_one, hT]
  · ring
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ha1]
    intro t ht
    have ht0 : 0 < t := ha0.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div _ continuousAt_id ht0.ne'
    exact (continuousAt_const.add continuousAt_id).log (by simp; linarith)
