-- Prove2me | solution 1 for Chemotaxis.Paper1.PaperLemma42PositiveKTermEstimate_of_elliptic_estimates
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:28.588627+00:00
-- url     : https://prove2.me/submissions/85906686-f335-4836-b5d8-4207f01c8f3d

import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
namespace PositivePaperLemma42ExactConditions
theorem kappaTilde_le_one
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ 1 := by
  exact le_trans h.hrange
      (le_trans (min_le_right _ _) (min_le_right _ _))
theorem kappaTilde_le_one_plus_alpha_mul_kappa
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ (p.α + 1) * κ := by
  have hle : κtilde ≤ (1 + p.α) * κ :=
    le_trans h.hrange (min_le_left _ _)
  convert hle using 1
  ring
theorem kappaTilde_le_m_gamma_mul_kappa
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ (p.m + p.γ) * κ := by
  have hle := h.kappaTilde_le_one_plus_alpha_mul_kappa
  rw [h.hα_eq] at hle
  convert hle using 1
  ring
theorem kappaTilde_le_m_kappa_add_half
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    κtilde ≤ p.m * κ + 1 / 2 := by
  exact le_trans h.hrange
    (le_trans (min_le_right _ _) (min_le_left _ _))
theorem den_pos
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    0 < paperSpeedDenominator c κtilde := by
  simpa [paperSpeedDenominator] using
    lowerBarrierRaw_speed_denominator_pos h.hκ0 h.hκ1 h.hgap
      h.kappaTilde_le_one h.hc
end PositivePaperLemma42ExactConditions
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
theorem paperSubsolutionK_nonneg_of_positive_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    0 ≤ paperSubsolutionK M κ κtilde p.m p.γ :=
  paperSubsolutionK_nonneg
    (le_trans zero_le_one h.hM) h.hκ0.le (le_trans h.hκ0.le h.hgap.le)
    (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)
theorem paperDMin_pos_of_positive_conditions
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M) :
    0 < paperDMin p.χ M κ κtilde p.m p.γ c := by
  unfold paperDMin
  have hnum_pos :
      0 < 1 + |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ := by
    have hmul_nonneg :
        0 ≤ |p.χ| * paperSubsolutionK M κ κtilde p.m p.γ :=
      mul_nonneg (abs_nonneg p.χ)
        (paperSubsolutionK_nonneg_of_positive_conditions h)
    linarith
  exact div_pos hnum_pos h.den_pos
theorem D_pos_of_positive_paperDMin_lt
    {p : CMParams} {c κ κtilde M D : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D) :
    0 < D :=
  lt_trans (paperDMin_pos_of_positive_conditions h) hD
theorem lowerBarrierRaw_pos_on_positive_paper_region
    {p : CMParams} {c κ κtilde M D x : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D)) :
    0 < lowerBarrierRaw κ κtilde D x := by
  exact lowerBarrierRaw_pos_of_xminus_lt
    (sub_pos.mpr h.hgap) (D_pos_of_positive_paperDMin_lt h hD) hx
theorem lowerBarrierRaw_nonneg_on_positive_paper_region
    {p : CMParams} {c κ κtilde M D x : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D)) :
    0 ≤ lowerBarrierRaw κ κtilde D x :=
  (lowerBarrierRaw_pos_on_positive_paper_region h hD hx).le
theorem lowerBarrierRaw_deriv_abs_le_on_positive_paper_region
    {p : CMParams} {c κ κtilde M D x : ℝ}
    (h : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D)) :
    |deriv (lowerBarrierRaw κ κtilde D) x| ≤
      (κ + κtilde) * Real.exp (-κ * x) := by
  have hDpos : 0 < D := D_pos_of_positive_paperDMin_lt h hD
  have hκtilde_nonneg : 0 ≤ κtilde := (lt_trans h.hκ0 h.hgap).le
  have hraw_nonneg :
      0 ≤ lowerBarrierRaw κ κtilde D x :=
    lowerBarrierRaw_nonneg_on_positive_paper_region h hD hx
  have hDexp_le :
      D * Real.exp (-κtilde * x) ≤ Real.exp (-κ * x) := by
    unfold lowerBarrierRaw at hraw_nonneg
    linarith
  rw [lowerBarrierRaw_deriv]
  have htri :
      |(-κ * Real.exp (-κ * x)) +
          (D * κtilde * Real.exp (-κtilde * x))| ≤
        κ * Real.exp (-κ * x) +
          D * κtilde * Real.exp (-κtilde * x) := by
    calc
      |(-κ * Real.exp (-κ * x)) +
          (D * κtilde * Real.exp (-κtilde * x))|
          ≤ |(-κ * Real.exp (-κ * x))| +
              |D * κtilde * Real.exp (-κtilde * x)| := abs_add_le _ _
      _ = κ * Real.exp (-κ * x) +
              D * κtilde * Real.exp (-κtilde * x) := by
          rw [abs_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr h.hκ0.le) (Real.exp_pos _).le)]
          rw [abs_of_nonneg
            (mul_nonneg (mul_nonneg hDpos.le hκtilde_nonneg)
              (Real.exp_pos _).le)]
          ring
  have hsecond :
      D * κtilde * Real.exp (-κtilde * x) ≤
        κtilde * Real.exp (-κ * x) := by
    have hmul := mul_le_mul_of_nonneg_left hDexp_le hκtilde_nonneg
    nlinarith
  calc
    |(-κ * Real.exp (-κ * x)) +
        (D * κtilde * Real.exp (-κtilde * x))|
        ≤ κ * Real.exp (-κ * x) +
            D * κtilde * Real.exp (-κtilde * x) := htri
    _ ≤ κ * Real.exp (-κ * x) + κtilde * Real.exp (-κ * x) :=
        by
          have hle := add_le_add_left hsecond (κ * Real.exp (-κ * x))
          simpa [add_comm, add_left_comm, add_assoc] using hle
    _ = (κ + κtilde) * Real.exp (-κ * x) := by ring
 theorem paperPositiveK_combine
    {A C κ κtilde β m x : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hle : κtilde ≤ m * κ + β) :
    A * (C * Real.exp (-β * x)) * (Real.exp (-κ * x)) ^ m +
        (C * Real.exp (-β * x)) * (Real.exp (-κ * x)) ^ m ≤
      (A + 1) * C * Real.exp (-κtilde * x) := by
  have hEpos : 0 < Real.exp (-κ * x) := Real.exp_pos _
  have hEpow :
      (Real.exp (-κ * x)) ^ m = Real.exp (-(m * κ) * x) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hexp :
      C * Real.exp (-β * x) * (Real.exp (-κ * x)) ^ m =
        C * Real.exp (-(m * κ + β) * x) := by
    calc
      C * Real.exp (-β * x) * (Real.exp (-κ * x)) ^ m =
          C * (Real.exp (-β * x) * Real.exp (-(m * κ) * x)) := by
          rw [hEpow]
          ring
      _ = C * Real.exp (-(m * κ + β) * x) := by
          rw [← Real.exp_add]
          congr 1
          ring_nf
  have hcoef : 0 ≤ (A + 1) * C := by
    exact mul_nonneg (by linarith) hC
  have hexp_le :
      Real.exp (-(m * κ + β) * x) ≤ Real.exp (-κtilde * x) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    A * (C * Real.exp (-β * x)) * (Real.exp (-κ * x)) ^ m +
        (C * Real.exp (-β * x)) * (Real.exp (-κ * x)) ^ m
        = (A + 1) *
            (C * Real.exp (-β * x) * (Real.exp (-κ * x)) ^ m) := by
          ring
    _ = (A + 1) * (C * Real.exp (-(m * κ + β) * x)) := by rw [hexp]
    _ = (A + 1) * C * Real.exp (-(m * κ + β) * x) := by ring
    _ ≤ (A + 1) * C * Real.exp (-κtilde * x) :=
        mul_le_mul_of_nonneg_left hexp_le hcoef
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
open Chemotaxis

theorem solution
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D)
    (hV : PaperLemma42EllipticVEstimate p κ M)
    (hVx : PaperLemma42EllipticVxEstimate p κ M) :
    PaperLemma42PositiveKTermEstimate p c κ κtilde M D := by
  intro u hu x hx
  have hgap_pos : 0 < κtilde - κ := sub_pos.mpr hcond.hgap
  have hx_nonneg : 0 ≤ x := by
    exact le_trans
      (lowerBarrierXMinus_nonneg_of_one_le_D hgap_pos hD_ge_one) hx.le
  have hD_pos : 0 < D := D_pos_of_positive_paperDMin_lt hcond hD
  have hW_pos :
      0 < lowerBarrierRaw κ κtilde D x :=
    lowerBarrierRaw_pos_of_xminus_lt hgap_pos hD_pos hx
  have hW_nonneg : 0 ≤ lowerBarrierRaw κ κtilde D x := hW_pos.le
  have hE_pos : 0 < Real.exp (-κ * x) := Real.exp_pos _
  have hW_le_exp :
      lowerBarrierRaw κ κtilde D x ≤ Real.exp (-κ * x) :=
    lowerBarrierRaw_le_exp hD_pos.le
  have hderiv_le :
      |deriv (lowerBarrierRaw κ κtilde D) x| ≤
        (κ + κtilde) * Real.exp (-κ * x) :=
    lowerBarrierRaw_deriv_abs_le_on_positive_paper_region hcond hD hx
  have hV_le := hV u hu x hx_nonneg
  have hVx_le := hVx u hu x hx_nonneg
  have hB_nonneg :
      0 ≤ paperEllipticVxBound M κ p.γ x :=
    le_trans (frozenElliptic_nonneg p hu.nonneg x) hV_le
  have hm_nonneg : 0 ≤ p.m := le_trans zero_le_one p.hm
  have hm1_nonneg : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hκsum_nonneg : 0 ≤ κ + κtilde := by
    have hκtilde_pos : 0 < κtilde := lt_trans hcond.hκ0 hcond.hgap
    nlinarith [hcond.hκ0, hκtilde_pos]
  have hWm1_le :
      (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) ≤
        (Real.exp (-κ * x)) ^ (p.m - 1) :=
    Real.rpow_le_rpow hW_nonneg hW_le_exp hm1_nonneg
  have hterm1 :
      p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            |deriv (frozenElliptic p u) x| *
            |deriv (lowerBarrierRaw κ κtilde D) x| ≤
        p.m * (κ + κtilde) *
          paperEllipticVxBound M κ p.γ x *
          (Real.exp (-κ * x)) ^ p.m := by
    have hEmul :
        (Real.exp (-κ * x)) ^ (p.m - 1) * Real.exp (-κ * x) =
          (Real.exp (-κ * x)) ^ p.m := by
      calc
        (Real.exp (-κ * x)) ^ (p.m - 1) * Real.exp (-κ * x)
            = (Real.exp (-κ * x)) ^ (p.m - 1) *
                (Real.exp (-κ * x)) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Real.exp (-κ * x)) ^ ((p.m - 1) + 1) := by
            rw [← Real.rpow_add hE_pos]
        _ = (Real.exp (-κ * x)) ^ p.m := by
            congr 1
            ring
    calc
      p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            |deriv (frozenElliptic p u) x| *
            |deriv (lowerBarrierRaw κ κtilde D) x|
          ≤ p.m * (Real.exp (-κ * x)) ^ (p.m - 1) *
              paperEllipticVxBound M κ p.γ x *
              ((κ + κtilde) * Real.exp (-κ * x)) := by
            gcongr
      _ = p.m * (κ + κtilde) *
          paperEllipticVxBound M κ p.γ x *
          (Real.exp (-κ * x)) ^ p.m := by
            calc
              p.m * (Real.exp (-κ * x)) ^ (p.m - 1) *
                    paperEllipticVxBound M κ p.γ x *
                    ((κ + κtilde) * Real.exp (-κ * x)) =
                  p.m * (κ + κtilde) *
                    paperEllipticVxBound M κ p.γ x *
                    ((Real.exp (-κ * x)) ^ (p.m - 1) *
                      Real.exp (-κ * x)) := by
                    ring
              _ = p.m * (κ + κtilde) *
                    paperEllipticVxBound M κ p.γ x *
                    (Real.exp (-κ * x)) ^ p.m := by
                    rw [hEmul]
  have hWm_le :
      (lowerBarrierRaw κ κtilde D x) ^ p.m ≤
        (Real.exp (-κ * x)) ^ p.m :=
    Real.rpow_le_rpow hW_nonneg hW_le_exp hm_nonneg
  have hWpow :
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) =
        (lowerBarrierRaw κ κtilde D x) ^ p.m := by
    calc
      lowerBarrierRaw κ κtilde D x *
          (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) =
        (lowerBarrierRaw κ κtilde D x) ^ (1 : ℝ) *
          (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) := by
          rw [Real.rpow_one]
      _ = (lowerBarrierRaw κ κtilde D x) ^ ((1 : ℝ) + (p.m - 1)) := by
          rw [← Real.rpow_add hW_pos]
      _ = (lowerBarrierRaw κ κtilde D x) ^ p.m := by
          congr 1
          ring
  have hterm2 :
      lowerBarrierRaw κ κtilde D x *
            (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            frozenElliptic p u x ≤
        paperEllipticVxBound M κ p.γ x *
          (Real.exp (-κ * x)) ^ p.m := by
    have hV_nonneg : 0 ≤ frozenElliptic p u x :=
      frozenElliptic_nonneg p hu.nonneg x
    rw [hWpow]
    calc
      (lowerBarrierRaw κ κtilde D x) ^ p.m * frozenElliptic p u x
          ≤ (Real.exp (-κ * x)) ^ p.m *
              paperEllipticVxBound M κ p.γ x := by
            gcongr
      _ = paperEllipticVxBound M κ p.γ x *
              (Real.exp (-κ * x)) ^ p.m := by ring
  set A := p.m * (κ + κtilde) with hAdef
  have hA_nonneg : 0 ≤ A := by
    rw [hAdef]
    exact mul_nonneg hm_nonneg hκsum_nonneg
  have hpre :
      p.m * (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            |deriv (frozenElliptic p u) x| *
            |deriv (lowerBarrierRaw κ κtilde D) x| +
          lowerBarrierRaw κ κtilde D x *
            (lowerBarrierRaw κ κtilde D x) ^ (p.m - 1) *
            frozenElliptic p u x ≤
        A * paperEllipticVxBound M κ p.γ x *
            (Real.exp (-κ * x)) ^ p.m +
          paperEllipticVxBound M κ p.γ x *
            (Real.exp (-κ * x)) ^ p.m := by
    rw [hAdef]
    exact add_le_add hterm1 hterm2
  by_cases hcrit : p.γ * κ = 1
  · set C := M ^ p.γ + 3 / 4 with hCdef
    have hC_nonneg : 0 ≤ C := by
      rw [hCdef]
      exact add_nonneg
        (Real.rpow_nonneg (le_trans zero_le_one hcond.hM) p.γ) (by norm_num)
    have hKcrit :
        paperSubsolutionK M κ κtilde p.m p.γ = (A + 1) * C := by
      rw [paperSubsolutionK_eq_critical hcrit, hAdef, hCdef]
      ring
    rw [paperEllipticVxBound, if_pos hcrit] at hpre
    refine le_trans hpre ?_
    rw [hKcrit]
    exact paperPositiveK_combine hA_nonneg hC_nonneg hx_nonneg
      hcond.kappaTilde_le_m_kappa_add_half
  · by_cases hsub : p.γ * κ < 1
    · set C := 1 / (1 - p.γ ^ 2 * κ ^ 2) with hCdef
      have hγκ_pos : 0 < p.γ * κ :=
        mul_pos (by linarith [p.hγ]) hcond.hκ0
      have hden_pos : 0 < 1 - p.γ ^ 2 * κ ^ 2 := by nlinarith
      have hC_nonneg : 0 ≤ C := by
        rw [hCdef]
        exact (one_div_pos.mpr hden_pos).le
      have hKsub :
          paperSubsolutionK M κ κtilde p.m p.γ = (A + 1) * C := by
        rw [paperSubsolutionK_eq_subcritical hsub, hAdef, hCdef]
        ring
      rw [paperEllipticVxBound, if_neg hcrit, if_pos hsub] at hpre
      refine le_trans hpre ?_
      rw [hKsub]
      have hle : κtilde ≤ p.m * κ + p.γ * κ := by
        have hmain := hcond.kappaTilde_le_m_gamma_mul_kappa
        nlinarith
      exact paperPositiveK_combine hA_nonneg hC_nonneg hx_nonneg
        hle
    · have hsuper : 1 < p.γ * κ :=
        lt_of_le_of_ne (le_of_not_gt hsub) (Ne.symm hcrit)
      set C :=
        (M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ) /
          (κ ^ 2 * p.γ ^ 2 - 1) with hCdef
      have hden_pos : 0 < κ ^ 2 * p.γ ^ 2 - 1 := by
        have hγκ_nonneg : 0 ≤ p.γ * κ :=
          mul_nonneg (le_trans zero_le_one p.hγ) hcond.hκ0.le
        have hs : 1 < (p.γ * κ) ^ 2 :=
          (one_lt_sq_iff₀ hγκ_nonneg).mpr hsuper
        have hsq : (p.γ * κ) ^ 2 = κ ^ 2 * p.γ ^ 2 := by ring
        rw [← hsq]
        exact sub_pos.mpr hs
      have hC_nonneg : 0 ≤ C := by
        rw [hCdef]
        have hnum_nonneg :
            0 ≤ M ^ p.γ * (κ ^ 2 * p.γ ^ 2 - 1) + p.γ * κ := by
          exact add_nonneg
            (mul_nonneg
              (Real.rpow_nonneg (le_trans zero_le_one hcond.hM) p.γ)
              hden_pos.le)
            (mul_nonneg (le_trans zero_le_one p.hγ) hcond.hκ0.le)
        exact div_nonneg hnum_nonneg hden_pos.le
      have hKsuper :
          paperSubsolutionK M κ κtilde p.m p.γ = (A + 1) * C := by
        rw [paperSubsolutionK_eq_supercritical hsuper, hAdef, hCdef]
        ring_nf
      rw [paperEllipticVxBound, if_neg hcrit, if_neg hsub] at hpre
      refine le_trans hpre ?_
      rw [hKsuper]
      have hle : κtilde ≤ p.m * κ + 1 := by
        have hhalf := hcond.kappaTilde_le_m_kappa_add_half
        linarith
      simpa [one_mul] using
        paperPositiveK_combine hA_nonneg hC_nonneg hx_nonneg hle
