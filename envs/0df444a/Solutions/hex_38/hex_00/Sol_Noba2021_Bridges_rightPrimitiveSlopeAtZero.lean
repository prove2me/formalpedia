-- Prove2me | solution 1 for Noba2021.Bridges.rightPrimitiveSlopeAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:12:38.61346+00:00
-- url     : https://prove2.me/submissions/311f8b16-d604-4751-bec5-9e83914656c3

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (w d : ℝ → ℝ) (a β : ℝ) (ha : 0<a)
    (hI : ∀ x∈Ioo 0 a, IntervalIntegrable d volume 0 x)
    (hP : ∀ x∈Ioo 0 a, w x-w 0=∫ z in (0:ℝ)..x,d z)
    (hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 β)) :
    Tendsto (fun x : ℝ => (w x-w 0)/x) (𝓝[>] (0:ℝ)) (𝓝 β) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : {z : ℝ | |d z-β|<ε/2} ∈ 𝓝[>] 0 := by
    have H := (Metric.tendsto_nhds.mp hd) (ε/2) (by linarith)
    exact H.mono (fun z hz => by simpa only [Real.dist_eq] using hz)
  obtain ⟨S,hS,hGood⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hS
  have hlim : ∀ᶠ x : ℝ in 𝓝[>] 0, x < min a δ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min ha hδ))
  filter_upwards [hlim,self_mem_nhdsWithin] with x hx hx₀
  have hxp : 0<x := hx₀
  have hxa : x∈Ioo (0:ℝ) a := ⟨hxp,hx.trans_le (min_le_left ..)⟩
  have hE := intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=ε/2) (a:=0) (b:=x) (f:=fun s => d s-β) (fun s hs => by
      rw [uIoc_of_le hxp.le] at hs
      have hball : s∈Metric.ball 0 δ := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1.le]
        exact hs.2.trans_lt (hx.trans_le (min_le_right ..))
      have H := hGood ⟨hh hball,hs.1⟩
      exact (by simpa only [Real.norm_eq_abs] using H.le))
  rw [intervalIntegral.integral_sub (hI x hxa) intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,← hP x hxa,sub_zero,Real.norm_eq_abs,abs_of_pos hxp] at hE
  rw [Real.dist_eq,show (w x-w 0)/x-β=(w x-w 0-x*β)/x by field_simp [hxp.ne'],
    abs_div,abs_of_pos hxp]
  exact ((div_le_iff₀ hxp).mpr (by simpa only [mul_comm] using hE)).trans_lt (by linarith)
