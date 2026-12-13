-- Prove2me | solution 1 for ElliottHalberstam.LFunction_eq_stripSeries
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:19:48.310366+00:00
-- url     : https://prove2.me/submissions/e5ab77cb-6aa5-4d0f-adbd-95deefcc1119

import Mathlib
import Definitions.hex_64.hex_4b.Def_EH_LFunctionStrip
import Theorems.hex_d4.hex_e8.Thm_ElliottHalberstam_norm_sum_periodic_Ico_add_le
import Theorems.hex_fc.hex_d7.Thm_ElliottHalberstam_sum_term_eq_strip

section
open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

/-- A `q`-periodic sequence of mean zero and absolute value at most `1` has all partial sums at
most `q`. -/
theorem norm_sum_periodic_Ico_le (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0)
    (h1 : ∀ i, ‖f i‖ ≤ 1) (a b : ℕ) : ‖∑ n ∈ Ico a b, f (n : ZMod q)‖ ≤ q := by
  by_cases hab : a ≤ b
  · have h := norm_sum_periodic_Ico_add_le f h0 h1 a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  · rw [Ico_eq_empty (by omega), sum_empty, norm_zero]
    exact Nat.cast_nonneg q

end Periodic

section Main

variable {q : ℕ} [NeZero q]

end Main

end ElliottHalberstam
end

section
open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

theorem norm_periodicSum_le (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    (n : ℕ) : ‖periodicSum Φ n‖ ≤ q :=
  norm_sum_periodic_Ico_le Φ h0 h1 1 (n + 1)

theorem norm_cpowDiff_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖cpowDiff n s‖ ≤ ‖s‖ * (n : ℝ) ^ (-(1 + δ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hder : ∀ u ∈ Set.Icc (n : ℝ) (n + 1),
      HasDerivWithinAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1))
        (Set.Icc (n : ℝ) (n + 1)) u := by
    intro u hu
    have hu0 : 0 < u := hn0.trans_le hu.1
    have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
      (Or.inl (by simpa using hu0))).comp_ofReal
    exact (by simpa using h :
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1)) u).hasDerivWithinAt
  have hbd : ∀ u ∈ Set.Icc (n : ℝ) (n + 1),
      ‖-s * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-(1 + δ)) := by
    intro u hu
    have hu1 : 1 ≤ u := hn1.trans hu.1
    have hu0 : 0 < u := by linarith
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc u ^ (-s - 1).re ≤ u ^ (-(1 + δ)) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by
            simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith)
      _ ≤ (n : ℝ) ^ (-(1 + δ)) :=
          Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith) hn0 hu0 hu.1
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) hder hbd
    (convex_Icc _ _) (x := (n : ℝ)) (y := (n : ℝ) + 1) ⟨le_rfl, by linarith⟩
    ⟨by linarith, le_rfl⟩
  have h1 : ‖(n : ℝ) + 1 - (n : ℝ)‖ = 1 := by simp
  rw [h1, mul_one] at key
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  have e2 : (((n : ℝ)) : ℂ) = (n : ℂ) := Complex.ofReal_natCast n
  rw [e1, e2] at key
  rw [cpowDiff, norm_sub_rev]
  exact key

theorem norm_stripTerm_le (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) (n : ℕ) :
    ‖periodicSum Φ (n + 1) * cpowDiff (n + 1) s‖
      ≤ q * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (norm_periodicSum_le Φ h0 h1 _) (norm_cpowDiff_le hδ hs (by omega))
    (norm_nonneg _) (Nat.cast_nonneg q)

theorem summable_succ_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))

theorem summable_stripTerm (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ periodicSum Φ (n + 1) * cpowDiff (n + 1) s) :=
  Summable.of_norm_bounded ((summable_succ_rpow hs).mul_left (q * ‖s‖))
    (fun n ↦ norm_stripTerm_le Φ h0 h1 hs le_rfl n)

theorem differentiableOn_stripSeries (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0)
    (h1 : ∀ i, ‖Φ i‖ ≤ 1) : DifferentiableOn ℂ (stripSeries Φ) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  set U : Set ℂ := {w : ℂ | s.re / 2 < w.re} ∩ Metric.ball 0 (‖s‖ + 1) with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U := ⟨by show s.re / 2 < s.re; linarith, by simp⟩
  have hd : DifferentiableOn ℂ (stripSeries Φ) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ ↦ q * (‖s‖ + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(1 + s.re / 2)))
      ((summable_succ_rpow (by linarith)).mul_left _) (fun n ↦ ?_) hUo (fun n w hw ↦ ?_)
    · have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn' : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      intro w _
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold cpowDiff
      exact (((differentiableAt_id.neg).const_cpow (Or.inl hn)).sub
        ((differentiableAt_id.neg).const_cpow (Or.inl hn'))).const_mul _
    · refine (norm_stripTerm_le Φ h0 h1 (by linarith) hw.1.le n).trans ?_
      have hw2 : ‖w‖ ≤ ‖s‖ + 1 := by
        have := hw.2; rw [Metric.mem_ball, dist_zero_right] at this; exact this.le
      gcongr
  exact (hd.differentiableAt (hUo.mem_nhds hsU)).differentiableWithinAt

theorem LSeries_eq_stripSeries (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeries (fun n ↦ Φ (n : ZMod q)) s = stripSeries Φ s := by
  have hs0 : 0 < s.re := by linarith
  have hL : Tendsto (fun N : ℕ ↦ ∑ n ∈ range (N + 1), LSeries.term (fun n ↦ Φ (n : ZMod q)) s n)
      atTop (𝓝 (LSeries (fun n ↦ Φ (n : ZMod q)) s)) :=
    ((ZMod.LSeriesSummable_of_one_lt_re Φ hs).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hG : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, periodicSum Φ (k + 1) * cpowDiff (k + 1) s)
      atTop (𝓝 (stripSeries Φ s)) :=
    (summable_stripTerm Φ h0 h1 hs0).hasSum.tendsto_sum_nat
  have hT : Tendsto (fun N : ℕ ↦ periodicSum Φ N * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hr : Tendsto (fun N : ℕ ↦ (q : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hs0).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      simpa using h.const_mul (q : ℝ)
    refine squeeze_zero_norm (fun N ↦ ?_) hr
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (norm_periodicSum_le Φ h0 h1 N) (by positivity)
  have hsum := hT.add hG
  rw [zero_add] at hsum
  refine tendsto_nhds_unique hL ?_
  convert hsum using 1
  funext N
  exact sum_term_eq_strip Φ s N

end ElliottHalberstam
end

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : ZMod.LFunction Φ s = stripSeries Φ s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (ZMod.LFunction Φ) {s : ℂ | 0 < s.re} :=
    (ZMod.differentiable_LFunction_of_sum_zero h0).differentiableOn.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (stripSeries Φ) {s : ℂ | 0 < s.re} :=
    (differentiableOn_stripSeries Φ h0 h1).analyticOnNhd hU
  have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hev : ZMod.LFunction Φ =ᶠ[𝓝 (2 : ℂ)] stripSeries Φ := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with z hz
    rw [ZMod.LFunction_eq_LSeries Φ hz, LSeries_eq_stripSeries Φ h0 h1 hz]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg
    (_root_.convex_halfSpace_re_gt 0).isPreconnected h2 hev hs
