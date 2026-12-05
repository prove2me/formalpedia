-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.continuous_left_mesh_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:15:56.355472+00:00
-- url     : https://prove2.me/submissions/f93d9529-5eaa-49fc-9795-a638e048b796

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open MeasureTheory Set Filter Topology
open scoped BigOperators Interval
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1),
      (t/((n:ℝ)+1))*f (t*((k:ℝ)/((n:ℝ)+1)))) atTop
      (𝓝 (∫ u in (0:ℝ)..t, f u)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let e := ε/(t+1)
  have he : 0 < e := div_pos hε (by linarith)
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) e he
  have hd : Tendsto (fun n : ℕ => t/((n:ℝ)+1)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0)).const_mul t
    simpa only [mul_zero,mul_one_div] using h
  filter_upwards [hd.eventually_lt_const hδ] with n hn
  let d := t/((n:ℝ)+1)
  let a := fun k : ℕ => t*((k:ℝ)/((n:ℝ)+1))
  have hden : 0 < (n:ℝ)+1 := by positivity
  have hd0 : 0 ≤ d := div_nonneg ht hden.le
  have hd' (k : ℕ) : a (k+1)-a k = d := by
    dsimp only [a,d]
    push_cast
    ring
  have ha (k : ℕ) : a k ≤ a (k+1) := by linarith [hd' k]
  have hmem (k : ℕ) (hk : k ≤ n+1) : a k ∈ Icc 0 t := by
    refine ⟨mul_nonneg ht (div_nonneg (Nat.cast_nonneg _) hden.le), ?_⟩
    conv_rhs => rw [← mul_one t]
    apply mul_le_mul_of_nonneg_left _ ht
    apply (div_le_iff₀ hden).mpr
    simpa only [one_mul,Nat.cast_add,Nat.cast_one] using
      (Nat.cast_le.mpr hk : (k:ℝ) ≤ ((n+1 : ℕ):ℝ))
  have hInt (k : ℕ) (hk : k < n+1) : IntervalIntegrable f volume (a k) (a (k+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (ha k)]
    exact hf.mono (Icc_subset_Icc (hmem k hk.le).1 (hmem (k+1) hk).2)
  have hSum := intervalIntegral.sum_integral_adjacent_intervals hInt
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a (n+1) = t := by
    simp only [a,Nat.cast_add,Nat.cast_one,div_self hden.ne',mul_one]
  rw [ha0,haN] at hSum
  let H := fun k : ℕ => ∫ u in a k..a (k+1), f (a k)-f u
  have hH (k : ℕ) (hk : k < n+1) :
      H k = d*f (a k) - ∫ u in a k..a (k+1), f u := by
    dsimp only [H]
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hInt k hk),
      intervalIntegral.integral_const, hd',smul_eq_mul]
  have hErr (k : ℕ) (hk : k < n+1) : ‖H k‖ ≤ e*d := by
    have hb : ‖H k‖ ≤ e*|a (k+1)-a k| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [uIoc_of_le (ha k)] at hu
      have hu' : u ∈ Icc 0 t :=
        ⟨(hmem k hk.le).1.trans hu.1.le, hu.2.trans (hmem (k+1) hk).2⟩
      have hdU : dist (a k) u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
        have hdu := hd' k
        change d < δ at hn
        linarith [hu.2]
      simpa only [Real.dist_eq,Real.norm_eq_abs] using
        (huc (a k) (hmem k hk.le) u hu' hdU).le
    simpa only [hd',abs_of_nonneg hd0] using hb
  have hRewrite : (∑ k ∈ Finset.range (n+1), d*f (a k)) -
      (∫ u in (0:ℝ)..t, f u) = ∑ k ∈ Finset.range (n+1), H k := by
    rw [← hSum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact (hH k (Finset.mem_range.mp hk)).symm
  rw [dist_eq_norm,hRewrite]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖H k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n+1), e*d :=
      Finset.sum_le_sum fun k hk => hErr k (Finset.mem_range.mp hk)
    _ = t*e := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      dsimp only [d]
      push_cast
      field_simp
      <;> ring
    _ < ε := by
      have heq : (t+1)*e = ε := by dsimp [e]; field_simp
      linarith
