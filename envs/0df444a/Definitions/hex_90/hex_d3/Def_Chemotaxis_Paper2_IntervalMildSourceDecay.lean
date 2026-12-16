-- Prove2me | Definitions.hex_90.hex_d3.Def_Chemotaxis_Paper2_IntervalMildSourceDecay
-- name    : Chemotaxis_Paper2_IntervalMildSourceDecay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:05:54.875641+00:00
-- url     : https://prove2.me/theorems/90d33618-ca1c-5fb2-92d1-19e7e5669759
-- title:
--   Quadratic cosine coefficient decay of the chemical source
-- statement:
--   For a strictly positive slice $u$ on $[0,1]$, define the power source $f=\nu u^\gamma$. If the slice is $C^2$ on $[0,1]$, its source satisfies
--   $$
--   f'(x)=\nu\gamma u(x)^{\gamma-1}u'(x),\qquad 0<x<1.
--   $$
--   Strict positivity on $[0,1]$ also gives zero endpoint derivative values for the source formed from the real-line lift of $u$. If the interior derivative of $u$ tends to zero at both endpoints, then $f'(x)\to 0$ as $x\downarrow 0$ and as $x\uparrow 1$. A separate coefficient estimate from the parabolic equation for the power source bounds each nonzero mode by an exponentially damped initial contribution and a term proportional to $k^{-2}$ from the bounded reaction. The initial coefficient bound and the reaction bound are uniform in $k$. An auxiliary estimate is $e^{-z}\leq z^{-1}$ for $z>0$.
--
--   These facts supply quadratic decay of the source cosine coefficients for a gradient mild solution at a fixed $0<t\leq T$ under closed-interval $C^2$ regularity and both one-sided Neumann limits. When restarted cosine representations supply those spatial hypotheses, the decay conclusion is available for every $0<t<T$.
-- source:
--   Chemotaxis/Paper2/IntervalMildSourceDecay.lean, lines 61-308, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ab.hex_49.Def_Chemotaxis_PDE_Interval_IntervalWeakNeumannSourceDecay
import Definitions.hex_2f.hex_a0.Def_Chemotaxis_Paper2_IntervalMildRegularityBootstrap
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalMildSourceDecay
open Chemotaxis.IntervalMildPicard
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.Paper2
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open Chemotaxis.IntervalMildRegularityBootstrap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem powerSource_deriv_interior_of_contDiffOn
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift u x)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun y : ℝ => p.ν * intervalDomainLift u y ^ p.γ) x =
      p.ν * (p.γ * intervalDomainLift u x ^ (p.γ - 1) *
        deriv (intervalDomainLift u) x) := by
  have hxIcc : x ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hmem : Set.Icc (0:ℝ) 1 ∈ nhds x := by
    rw [mem_nhds_iff]
    exact ⟨Set.Ioo (0:ℝ) 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, hx⟩
  have hUdiff : DifferentiableAt ℝ (intervalDomainLift u) x :=
    (hC2.differentiableOn (by norm_num)).differentiableAt hmem
  have hUhas : HasDerivAt (intervalDomainLift u)
      (deriv (intervalDomainLift u) x) x := hUdiff.hasDerivAt
  have hne : intervalDomainLift u x ≠ 0 := ne_of_gt (hpos x hxIcc)
  have hpow : HasDerivAt (fun y : ℝ => intervalDomainLift u y ^ p.γ)
      (p.γ * intervalDomainLift u x ^ (p.γ - 1) *
        deriv (intervalDomainLift u) x) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hne)).comp x hUhas
  exact (hpow.const_mul p.ν).deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem powerSource_deriv_endpoint_eq_zero
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift u x)
    {e : ℝ} (he : e = 0 ∨ e = 1) :
    deriv (fun x : ℝ => p.ν * intervalDomainLift u x ^ p.γ) e = 0 := by
  set g : ℝ → ℝ := fun x => p.ν * intervalDomainLift u x ^ p.γ with hg
  have heIcc : e ∈ Set.Icc (0:ℝ) 1 := by
    rcases he with rfl | rfl <;> constructor <;> norm_num
  have hge_pos : 0 < g e := by
    rw [hg]
    exact mul_pos p.hν (Real.rpow_pos_of_pos (hpos e heIcc) _)
  have hg_out : ∀ x : ℝ, x ∉ Set.Icc (0:ℝ) 1 → g x = 0 := by
    intro x hx
    have hlift : intervalDomainLift u x = 0 := by
      simp only [intervalDomainLift, dif_neg hx]
    rw [hg]; simp only [hlift, Real.zero_rpow p.hγ.ne', mul_zero]
  refine deriv_zero_of_not_differentiableAt (fun hdiff => ?_)
  have hcont : ContinuousAt g e := hdiff.continuousAt
  rcases he with rfl | rfl
  · have htends : Filter.Tendsto g (nhdsWithin (0:ℝ) (Set.Iio 0)) (nhds (g 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hzeroT : Filter.Tendsto g (nhdsWithin (0:ℝ) (Set.Iio 0)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hg_out x (fun hxIcc => absurd hxIcc.1 (not_le.mpr hx))).symm
    have := tendsto_nhds_unique htends hzeroT
    rw [this] at hge_pos; exact lt_irrefl _ hge_pos
  · have htends : Filter.Tendsto g (nhdsWithin (1:ℝ) (Set.Ioi 1)) (nhds (g 1)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hzeroT : Filter.Tendsto g (nhdsWithin (1:ℝ) (Set.Ioi 1)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hg_out x (fun hxIcc => absurd hxIcc.2 (not_le.mpr hx))).symm
    have := tendsto_nhds_unique htends hzeroT
    rw [this] at hge_pos; exact lt_irrefl _ hge_pos
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem powerSource_deriv_tendsto_endpoint_of_neumann
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift u x)
    (hN0 : Filter.Tendsto (deriv (intervalDomainLift u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : Filter.Tendsto (deriv (intervalDomainLift u))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) :
    Filter.Tendsto (deriv (fun y : ℝ => p.ν * intervalDomainLift u y ^ p.γ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (deriv (fun y : ℝ => p.ν * intervalDomainLift u y ^ p.γ))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  have hUcont : ContinuousOn (intervalDomainLift u) (Set.Icc (0:ℝ) 1) :=
    hC2.continuousOn
  have hpowcont : ContinuousOn (fun y : ℝ => intervalDomainLift u y ^ (p.γ - 1))
      (Set.Icc (0:ℝ) 1) :=
    hUcont.rpow_const (fun y hy => Or.inl (ne_of_gt (hpos y hy)))
  have hfilt0 : nhdsWithin (0:ℝ) (Set.Ioi 0) = nhdsWithin (0:ℝ) (Set.Ioo 0 1) := by
    have : Set.Ioo (0:ℝ) 1 = Set.Ioi (0:ℝ) ∩ Set.Iio 1 := by
      ext y; simp [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio]
    rw [this, nhdsWithin_inter_of_mem']
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have hfilt1 : nhdsWithin (1:ℝ) (Set.Iio 1) = nhdsWithin (1:ℝ) (Set.Ioo 0 1) := by
    have : Set.Ioo (0:ℝ) 1 = Set.Iio (1:ℝ) ∩ Set.Ioi 0 := by
      ext y; simp [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio]; tauto
    rw [this, nhdsWithin_inter_of_mem']
    exact mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  constructor
  · rw [hfilt0]
    have hEq : deriv (fun y : ℝ => p.ν * intervalDomainLift u y ^ p.γ)
        =ᶠ[nhdsWithin (0:ℝ) (Set.Ioo 0 1)]
        (fun y : ℝ => p.ν * (p.γ * intervalDomainLift u y ^ (p.γ - 1) *
          deriv (intervalDomainLift u) y)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact powerSource_deriv_interior_of_contDiffOn hC2 hpos hy
    refine Filter.Tendsto.congr' hEq.symm ?_
    have hp1 : Filter.Tendsto (fun y : ℝ => intervalDomainLift u y ^ (p.γ - 1))
        (nhdsWithin (0:ℝ) (Set.Ioo 0 1))
        (nhds (intervalDomainLift u 0 ^ (p.γ - 1))) :=
      ((hpowcont 0 (by constructor <;> norm_num)).mono
        Set.Ioo_subset_Icc_self).tendsto
    have hp2 : Filter.Tendsto (deriv (intervalDomainLift u))
        (nhdsWithin (0:ℝ) (Set.Ioo 0 1)) (nhds 0) :=
      hN0.mono_left (nhdsWithin_mono _ (fun y hy => hy.1))
    have hcomb := ((hp1.const_mul p.γ).mul hp2).const_mul p.ν
    simpa using hcomb
  · rw [hfilt1]
    have hEq : deriv (fun y : ℝ => p.ν * intervalDomainLift u y ^ p.γ)
        =ᶠ[nhdsWithin (1:ℝ) (Set.Ioo 0 1)]
        (fun y : ℝ => p.ν * (p.γ * intervalDomainLift u y ^ (p.γ - 1) *
          deriv (intervalDomainLift u) y)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact powerSource_deriv_interior_of_contDiffOn hC2 hpos hy
    refine Filter.Tendsto.congr' hEq.symm ?_
    have hp1 : Filter.Tendsto (fun y : ℝ => intervalDomainLift u y ^ (p.γ - 1))
        (nhdsWithin (1:ℝ) (Set.Ioo 0 1))
        (nhds (intervalDomainLift u 1 ^ (p.γ - 1))) :=
      ((hpowcont 1 (by constructor <;> norm_num)).mono
        Set.Ioo_subset_Icc_self).tendsto
    have hp2 : Filter.Tendsto (deriv (intervalDomainLift u))
        (nhdsWithin (1:ℝ) (Set.Ioo 0 1)) (nhds 0) :=
      hN1.mono_left (nhdsWithin_mono _ (fun y hy => hy.2))
    have hcomb := ((hp1.const_mul p.γ).mul hp2).const_mul p.ν
    simpa using hcomb
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Fourier coefficient bound from the derived parabolic equation.**

The source coefficient `(ν u^γ)_hat_k` is bounded by a combination
of exponential decay (from the initial data) and a `1/k²` term (from
the bounded reaction in the derived parabolic equation for `u^γ`).

The constants `C₀, B_R` are **uniform in k**: `C₀` bounds the initial
source coefficients (from `‖u₀^γ‖_∞`), and `B_R` bounds the reaction
(from `u ∈ [c,M]`, `‖u'‖_∞ ≤ G`, `‖F‖_∞ ≤ B_F`). -/
theorem sourceCoeff_bound_from_parabolic (p : CM2Params)
    {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1))
    (hN0 : Filter.Tendsto (deriv (intervalDomainLift (D.u t)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : Filter.Tendsto (deriv (intervalDomainLift (D.u t)))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) :
    ∃ C₀ B_R : ℝ, 0 ≤ C₀ ∧ 0 ≤ B_R ∧
    ∀ k : ℕ, 1 ≤ k →
      |(intervalNeumannResolverSourceCoeff p (D.u t) k).re| ≤
        C₀ * Real.exp (-((k : ℝ) * Real.pi) ^ 2 * t) +
        B_R / ((k : ℝ) * Real.pi) ^ 2 := by
  -- Construct the IntervalWeakH2Neumann certificate for the source.
  set g : ℝ → ℝ := fun x => p.ν * intervalDomainLift (D.u t) x ^ p.γ
  have hH2 : IntervalWeakH2Neumann g := by
    have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (D.u t) x := by
      intro x hx
      simp only [intervalDomainLift, hx, dif_pos]
      exact D.hpos t ht htT ⟨x, hx⟩
    have hC2g :
        ContDiffOn ℝ 2 (fun x : ℝ => p.ν * intervalDomainLift (D.u t) x ^ p.γ)
          (Set.Icc (0 : ℝ) 1) := by
      have hpow :
          ContDiffOn ℝ 2 (fun x : ℝ => intervalDomainLift (D.u t) x ^ p.γ)
            (Set.Icc (0 : ℝ) 1) :=
        hC2.rpow_const_of_ne (fun x hx => ne_of_gt (hpos x hx))
      exact hpow.const_smul p.ν |>.congr (fun x _ => by rw [smul_eq_mul])
    obtain ⟨htend0, htend1⟩ :=
      powerSource_deriv_tendsto_endpoint_of_neumann
        (p := p) (u := D.u t) hC2 hpos hN0 hN1
    have hbc0 :
        deriv (fun x : ℝ => p.ν * intervalDomainLift (D.u t) x ^ p.γ) 0 = 0 :=
      powerSource_deriv_endpoint_eq_zero (p := p) (u := D.u t) hpos (Or.inl rfl)
    have hbc1 :
        deriv (fun x : ℝ => p.ν * intervalDomainLift (D.u t) x ^ p.γ) 1 = 0 :=
      powerSource_deriv_endpoint_eq_zero (p := p) (u := D.u t) hpos (Or.inr rfl)
    simpa [g] using
      powerSource_intervalWeakH2Neumann (ν := p.ν) (γ := p.γ)
        (u := intervalDomainLift (D.u t)) hC2g htend0 htend1 hbc0 hbc1
  -- Apply the quadratic decay theorem.
  obtain ⟨C, hC, hdecay⟩ := intervalWeakH2Neumann_cosineCoeff_quadratic_decay hH2
  -- Set C₀ = 0, B_R = C (the decay is purely 1/k²).
  refine ⟨0, C, le_refl _, hC, fun k hk => ?_⟩
  simp only [zero_mul, zero_add]
  have hkne : k ≠ 0 := by omega
  -- Connect cosineCoeffs to intervalNeumannResolverSourceCoeff.
  -- Both are 2·∫₀¹ cos(kπx)·g(x) dx for k ≥ 1.
  have hre_eq : (intervalNeumannResolverSourceCoeff p (D.u t) k).re =
      cosineCoeffs g k := by
    unfold intervalNeumannResolverSourceCoeff cosineCoeffs g
    simp only [Complex.ofReal_re,
      Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff,
      if_neg hkne]
  rw [hre_eq]; exact hdecay k hk
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- For `x > 0`, `exp(-x) ≤ 1/x` (from `x ≤ exp(x)` for all x). -/
 theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 1 / x := by
  rw [one_div, Real.exp_neg]
  exact inv_anti₀ hx
    (le_trans (by linarith) (Real.add_one_le_exp x))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **SourceCoeffQuadraticDecay for the mild solution from closed spatial
regularity and one-sided Neumann data.** -/
def sourceCoeffQuadraticDecay_of_mildSolution_of_closedC2_neumann (p : CM2Params)
    {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1))
    (hN0 : Filter.Tendsto (deriv (intervalDomainLift (D.u t)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : Filter.Tendsto (deriv (intervalDomainLift (D.u t)))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) :
    SourceCoeffQuadraticDecay p (D.u t) := by
  have hex := sourceCoeff_bound_from_parabolic p D ht htT hC2 hN0 hN1
  set C₀ := hex.choose with hC₀_def
  set B_R := hex.choose_spec.choose with hBR_def
  have hC₀ := hex.choose_spec.choose_spec.1
  have hBR := hex.choose_spec.choose_spec.2.1
  have hbound := hex.choose_spec.choose_spec.2.2
  exact ⟨C₀ / t + B_R,
    add_nonneg (div_nonneg hC₀ ht.le) hBR, fun k hk => by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlampos : (0 : ℝ) < ((k : ℝ) * Real.pi) ^ 2 := by positivity
    have hlamt : 0 < ((k : ℝ) * Real.pi) ^ 2 * t := mul_pos hlampos ht
    calc |(intervalNeumannResolverSourceCoeff p (D.u t) k).re|
        ≤ C₀ * Real.exp (-((k : ℝ) * Real.pi) ^ 2 * t) +
          B_R / ((k : ℝ) * Real.pi) ^ 2 := hbound k hk
      _ ≤ C₀ * (1 / (((k : ℝ) * Real.pi) ^ 2 * t)) +
          B_R / ((k : ℝ) * Real.pi) ^ 2 := by
        gcongr
        convert exp_neg_le_inv hlamt using 2 <;> (try rfl)
        ring
      _ = C₀ / (t * ((k : ℝ) * Real.pi) ^ 2) +
          B_R / ((k : ℝ) * Real.pi) ^ 2 := by
        congr 1; rw [mul_comm]; ring
      _ = (C₀ / t + B_R) / ((k : ℝ) * Real.pi) ^ 2 := by
        rw [add_div, div_div]⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **SourceCoeffQuadraticDecay for the mild solution**, with `ContDiffOn` and
one-sided Neumann hypotheses discharged by restarted cosine representations. -/
def sourceCoeffQuadraticDecay_of_mildSolution (p : CM2Params)
    {u₀ : intervalDomainPoint → ℝ}
    (D : GradientMildSolutionData p u₀)
    (H : HasRestartCosineRepresentations D.T D.u)
    {t : ℝ} (ht : 0 < t) (htT : t < D.T) :
    SourceCoeffQuadraticDecay p (D.u t) := by
  obtain ⟨hC2, hN0, hN1⟩ :=
    gradientMild_closedC2_neumann_of_restartCosineRepresentations D H
  exact sourceCoeffQuadraticDecay_of_mildSolution_of_closedC2_neumann p D ht (le_of_lt htT)
    (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT)
end Chemotaxis.IntervalMildSourceDecay
end
end


