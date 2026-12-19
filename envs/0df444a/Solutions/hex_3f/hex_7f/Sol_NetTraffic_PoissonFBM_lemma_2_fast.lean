-- Prove2me | solution 1 for NetTraffic.PoissonFBM.lemma_2_fast
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:38:54.81124+00:00
-- url     : https://prove2.me/submissions/d5e90e73-6008-47e8-851c-59d3019ddd66

import Mathlib
import Definitions.hex_29.hex_1f.Def_NetTraffic_PoissonFBM_Setting

open MeasureTheory Filter Topology NetTraffic.PoissonStable NetTraffic.PoissonFBM

private lemma dyadic_bound {F : Measure ℝ} {α : ℝ} (h : HeavyTail F α) :
    ∃ q : ℝ, 2 < q ∧ ∀ᶠ T in atTop, ∀ n : ℕ,
      q ^ n * Fbar F (2 ^ n * T) ≤ Fbar F T := by
  have htwo : (2 : ℝ) < 2 ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) h.one_lt
  obtain ⟨q, hq, hq'⟩ := exists_between htwo
  have hq0 : 0 < q := by linarith
  have hstep : ∀ᶠ x in atTop, q * Fbar F (2 * x) ≤ Fbar F x := by
    have hlim := h.slowlyVarying.2 2 (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ), h.slowlyVarying.1,
      hlim.eventually (gt_mem_nhds ((one_lt_div hq0).mpr hq'))] with x hx hp hrat
    have hr := (div_lt_iff₀ hp).mp hrat
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le] at hr
    have hr' := (lt_div_iff₀ hq0).mp (show (2 : ℝ) ^ α * x ^ α * Fbar F (2 * x) <
        (2 ^ α * (x ^ α * Fbar F x)) / q by rw [div_mul_eq_mul_div] at hr; exact hr)
    apply le_of_lt
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2 : ℝ) ^ α * x ^ α by positivity)
    linarith only [hr']
  obtain ⟨a, ha⟩ := eventually_atTop.1 hstep
  refine ⟨q, hq, ?_⟩
  filter_upwards [eventually_ge_atTop a, eventually_gt_atTop (0 : ℝ)] with T hT ht
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := ha (2 ^ n * T) (hT.trans (le_mul_of_one_le_left ht.le
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
    rw [pow_succ, pow_succ', mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hx (pow_nonneg hq0.le n)).trans ih

theorem solution
    (Fon : Measure ℝ) [IsProbabilityMeasure Fon] (α : ℝ) (hF : NetTraffic.PoissonStable.HeavyTail Fon α)
    (lam : ℝ → ℝ) (hlam : ∀ T, 0 < lam T) (hmono : Monotone lam)
    (hC2 : Condition2 Fon lam) :
    Tendsto (fun T => lam T * T ^ 2 * NetTraffic.PoissonStable.Fbar Fon T /
      NetTraffic.PoissonStable.b Fon (lam T * T)) atTop atTop := by
  obtain ⟨q, hq, hd⟩ := dyadic_bound hF
  have hbase : 1 < q / 2 := by linarith
  unfold Condition2 at hC2
  apply tendsto_atTop.2
  intro K
  let C := max K 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 * C) hbase
  filter_upwards [eventually_gt_atTop (0 : ℝ), hd, hC2.eventually_gt_atTop (2 * 2 ^ N)]
    with T ht hdT hb
  let r := b Fon (lam T * T) / T
  change 2 * 2 ^ N < r at hb
  have h1 : 1 ≤ r / 2 := by linarith [one_le_pow₀ (n := N) (by norm_num : (1 : ℝ) ≤ 2)]
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near h1 (show (1 : ℝ) < 2 by norm_num)
  have hNn : N ≤ n := by
    by_contra! hlt
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show n + 1 ≤ N from hlt)
    linarith
  have hmid := hN.trans_le (pow_le_pow_right₀ hbase.le hNn)
  rw [div_pow] at hmid
  have hlarge : C * r < q ^ n := by
    rw [pow_succ] at hn'
    linarith only [mul_lt_mul_of_pos_left hn' hC, (lt_div_iff₀ (by positivity)).mp hmid]
  have hx : 2 ^ n * T < b Fon (lam T * T) := by
    apply (lt_div_iff₀ ht).mp
    change 2 ^ n < r
    linarith
  have htail : 1 < lam T * T * Fbar Fon (2 ^ n * T) := by
    by_contra! hle
    exact hx.not_ge (csInf_le (show BddBelow {x : ℝ | 0 < x ∧ lam T * T * Fbar Fon x ≤ 1}
      from ⟨0, fun _ h => h.1.le⟩) ⟨by positivity, hle⟩)
  have hl := hlam T
  have hmass : C * r ≤ lam T * T * Fbar Fon T := by
    have hq0 : 0 < q := by linarith
    have ha := mul_lt_mul_of_pos_left htail (pow_pos hq0 n)
    have hb' := mul_le_mul_of_nonneg_left (hdT n) (show 0 ≤ lam T * T by positivity)
    linarith only [ha, hb', hlarge]
  refine (le_max_left K 1).trans ((le_div_iff₀ (lt_trans (by positivity) hx)).mpr ?_)
  unfold r at hmass
  rw [← mul_div_assoc] at hmass
  linarith only [(div_le_iff₀ ht).mp hmass]
