-- Prove2me | Definitions.hex_24.hex_47.Def_Chemotaxis_Paper3_IntervalDomainEllipticRemainderCoeffs
-- name    : Chemotaxis_Paper3_IntervalDomainEllipticRemainderCoeffs
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:41:54.720407+00:00
-- url     : https://prove2.me/theorems/244750c2-2ebb-562d-8f86-8c9d6c520bf1
-- title:
--   Neumann cosine coefficients of the elliptic source remainder
-- statement:
--   For a density profile on $[0,1]$, let $\widetilde u$ be its extension used to evaluate the source, and set $w=\widetilde u-u_*$. The linear source profile is $L=\nu\gamma u_*^{\gamma-1}w$, and the remainder profile $R$ is defined by the exact pointwise identity
--
--   $$
--   \nu\widetilde u(x)^\gamma=\nu u_*^\gamma+L(x)+R(x).
--   $$
--
--   The linear and remainder source coefficients are the normalized cosine coefficients of $L$ and $R$, viewed as complex numbers. Their resolved coefficients are obtained by applying the same modewise Neumann resolvent with parameter $\mu$ and zero shift to each. Auxiliary facts give additivity for two interval-integrable profiles, scalar linearity for an interval-integrable profile, and invariance under pointwise agreement on $[0,1]$, in every mode $k\in\mathbb N$. The coefficient comparison uses the explicit Bessel constant $2$ for the bound $|f|\le B|g|$ on $[0,1]$, with $B\ge0$ and $g\in L^2([0,1])$. Values outside the interval are immaterial.
--
--   When $L$ and $R$ are both interval-integrable, the source and resolved coefficient identities separate the linear and nonlinear contributions of the elliptic source perturbation in the Neumann modal formulation.
-- source:
--   Chemotaxis/Paper3/IntervalDomainEllipticRemainderCoeffs.lean, lines 24-330, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_59.hex_80.Def_Chemotaxis_Paper2_IntervalCosineCoefficientSquareSum
import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
import Definitions.hex_f2.hex_46.Def_Chemotaxis_Paper3_IntervalDomainEllipticQuadraticRemainder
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
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
noncomputable section
/-- Additivity of the normalized cosine coefficient under the minimal
interval-integrability hypotheses. -/
theorem cosineCoeffs_add_of_intervalIntegrable
    {f g : ℝ → ℝ} (k : ℕ)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    cosineCoeffs (fun x => f x + g x) k =
      cosineCoeffs f k + cosineCoeffs g k := by
  rw [Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral,
    Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral,
    Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral]
  let w : ℝ → ℝ := fun x => Real.cos ((k : ℝ) * Real.pi * x)
  have hw : ContinuousOn w (Set.uIcc (0 : ℝ) 1) := by
    exact (Real.continuous_cos.comp (by fun_prop)).continuousOn
  have hfw : IntervalIntegrable (fun x => w x * f x) volume 0 1 :=
    hf.continuousOn_mul hw
  have hgw : IntervalIntegrable (fun x => w x * g x) volume 0 1 :=
    hg.continuousOn_mul hw
  have hsplit :
      (∫ x in (0 : ℝ)..1, w x * (f x + g x)) =
        (∫ x in (0 : ℝ)..1, w x * f x) +
          ∫ x in (0 : ℝ)..1, w x * g x := by
    rw [← intervalIntegral.integral_add hfw hgw]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    ring
  rw [hsplit]
  ring
/-- Scalar linearity of the normalized cosine coefficient under the minimal
interval-integrability hypothesis. -/
theorem cosineCoeffs_const_mul_of_intervalIntegrable
    {f : ℝ → ℝ} (c : ℝ) (k : ℕ)
    (hf : IntervalIntegrable f volume 0 1) :
    cosineCoeffs (fun x => c * f x) k = c * cosineCoeffs f k := by
  rw [Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral,
    Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral]
  let w : ℝ → ℝ := fun x => Real.cos ((k : ℝ) * Real.pi * x)
  have hw : ContinuousOn w (Set.uIcc (0 : ℝ) 1) := by
    exact (Real.continuous_cos.comp (by fun_prop)).continuousOn
  have hfw : IntervalIntegrable (fun x => w x * f x) volume 0 1 :=
    hf.continuousOn_mul hw
  have hsplit :
      (∫ x in (0 : ℝ)..1, w x * (c * f x)) =
        c * ∫ x in (0 : ℝ)..1, w x * f x := by
    calc
      (∫ x in (0 : ℝ)..1, w x * (c * f x)) =
          ∫ x in (0 : ℝ)..1, c * (w x * f x) := by
        refine intervalIntegral.integral_congr (fun x _ => ?_)
        ring
      _ = c * ∫ x in (0 : ℝ)..1, w x * f x := by
        rw [intervalIntegral.integral_const_mul]
  rw [hsplit]
  ring
/-- Cosine coefficients only depend on values on the physical unit interval. -/
theorem paper3_cosineCoeffs_congr_on_Icc
    {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x) (k : ℕ) :
    cosineCoeffs f k = cosineCoeffs g k := by
  simp only [cosineCoeffs,
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalNeumannCosineCoeff,
    Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineRawCoeff]
  have hint : ∀ m : ℕ,
      (∫ x in (0 : ℝ)..1,
        (Real.cos ((m : ℝ) * Real.pi * x) : ℂ) * (f x : ℂ)) =
      ∫ x in (0 : ℝ)..1,
        (Real.cos ((m : ℝ) * Real.pi * x) : ℂ) * (g x : ℂ) := by
    intro m
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rw [hfg x hxIcc]
  simp only [hint]
/-- A pointwise `|f| <= B |g|` bound on the unit interval transfers to the
normalized Neumann cosine coefficients with the explicit Bessel constant `2`.

The functions are allowed to be arbitrary off `[0,1]`; only their restricted
`L^2` classes and the pointwise bound on `[0,1]` matter. -/
theorem cosineCoeffs_l2_norm_le_of_pointwise_mul
    {f g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : MemLp g 2 (intervalMeasure 1))
    (hf_meas : AEStronglyMeasurable f (intervalMeasure 1))
    (hfg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B * |g x|) :
    Summable (fun n => (cosineCoeffs f n) ^ 2) ∧
      Real.sqrt (∑' n, (cosineCoeffs f n) ^ 2) ≤
        2 * B * Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
  have hdom_ae : ∀ᵐ x ∂ intervalMeasure 1, ‖f x‖ ≤ ‖B * g x‖ := by
    have hmem : ∀ᵐ x ∂ intervalMeasure 1, x ∈ Set.Icc (0 : ℝ) 1 := by
      exact ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem] with x hx
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB] using hfg x hx
  have hf : MemLp f 2 (intervalMeasure 1) :=
    (hg.const_mul B).mono hf_meas hdom_ae
  rcases Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hf with
    ⟨hsum, hcoeff⟩
  refine ⟨hsum, hcoeff.trans ?_⟩
  have hf_sq_int : IntervalIntegrable (fun x => (f x) ^ 2) volume 0 1 := by
    have hf_sq := hf.integrable_sq
    change IntegrableOn (fun x => (f x) ^ 2) (Set.Icc (0 : ℝ) 1) volume at hf_sq
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hf_sq.mono_set Set.Ioc_subset_Icc_self
  have hg_sq_int : IntervalIntegrable (fun x => (g x) ^ 2) volume 0 1 := by
    have hg_sq := hg.integrable_sq
    change IntegrableOn (fun x => (g x) ^ 2) (Set.Icc (0 : ℝ) 1) volume at hg_sq
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hg_sq.mono_set Set.Ioc_subset_Icc_self
  have hBg_sq_int : IntervalIntegrable
      (fun x => B ^ 2 * (g x) ^ 2) volume 0 1 :=
    hg_sq_int.const_mul (B ^ 2)
  have hsquares : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (f x) ^ 2 ≤ B ^ 2 * (g x) ^ 2 := by
    intro x hx
    have h := hfg x hx
    have hsquared := mul_self_le_mul_self (abs_nonneg (f x)) h
    calc
      (f x) ^ 2 = |f x| ^ 2 := by rw [sq_abs]
      _ ≤ (B * |g x|) ^ 2 := by simpa [pow_two] using hsquared
      _ = B ^ 2 * (g x) ^ 2 := by rw [mul_pow, sq_abs]
  have hintegral :
      (∫ x in (0 : ℝ)..1, (f x) ^ 2) ≤
        B ^ 2 * (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
    calc
      (∫ x in (0 : ℝ)..1, (f x) ^ 2) ≤
          ∫ x in (0 : ℝ)..1, B ^ 2 * (g x) ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num)
          hf_sq_int hBg_sq_int hsquares
      _ = B ^ 2 * (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
        rw [intervalIntegral.integral_const_mul]
  have hg_integral_nonneg :
      0 ≤ ∫ x in (0 : ℝ)..1, (g x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg (g x))
  have hsqrt := Real.sqrt_le_sqrt hintegral
  calc
    2 * Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2)
        ≤ 2 * Real.sqrt
            (B ^ 2 * (∫ x in (0 : ℝ)..1, (g x) ^ 2)) := by
          gcongr
    _ = 2 * B * Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq_eq_abs,
            abs_of_nonneg hB]
          ring
/-- Physical perturbation profile on the interval. -/
def paper3IntervalPerturbationProfile
    (uStar : ℝ) (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  intervalDomainLift u x - uStar
/-- Physical nonlinear remainder in the elliptic source. -/
def paper3IntervalEllipticRemainderProfile
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  paper3EllipticSourceRemainder p uStar (intervalDomainLift u x)
/-- Linear part of the elliptic source perturbation. -/
def paper3IntervalEllipticLinearProfile
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) : ℝ :=
  p.ν * paper3PowerDeriv p.γ uStar *
    paper3IntervalPerturbationProfile uStar u x
/-- Exact pointwise Taylor splitting of the eliminated elliptic source. -/
theorem paper3IntervalEllipticSource_pointwise_split
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (x : ℝ) :
    p.ν * intervalDomainLift u x ^ p.γ =
      p.ν * uStar ^ p.γ +
        paper3IntervalEllipticLinearProfile p uStar u x +
          paper3IntervalEllipticRemainderProfile p uStar u x := by
  simp only [paper3IntervalEllipticLinearProfile,
    paper3IntervalPerturbationProfile,
    paper3IntervalEllipticRemainderProfile,
    paper3EllipticSourceRemainder,
    paper3PowerLinearizationRemainder]
  ring
/-- Cosine coefficient of the exact nonlinear source remainder. -/
def paper3IntervalEllipticRemainderSourceCoeff
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ) : ℂ :=
  (cosineCoeffs
    (paper3IntervalEllipticRemainderProfile p uStar u) k : ℂ)
/-- Cosine coefficient of the exact linear source perturbation. -/
def paper3IntervalEllipticLinearSourceCoeff
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ) : ℂ :=
  (cosineCoeffs
    (paper3IntervalEllipticLinearProfile p uStar u) k : ℂ)
/-- Exact source-coefficient split used by the eliminated Duhamel equation. -/
theorem intervalNeumannResolverSourceCoeff_split
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ)
    (hlin : IntervalIntegrable
      (paper3IntervalEllipticLinearProfile p uStar u) volume 0 1)
    (hrem : IntervalIntegrable
      (paper3IntervalEllipticRemainderProfile p uStar u) volume 0 1) :
    intervalNeumannResolverSourceCoeff p u k =
      intervalNeumannResolverSourceCoeff p (fun _ => uStar) k +
        paper3IntervalEllipticLinearSourceCoeff p uStar u k +
          paper3IntervalEllipticRemainderSourceCoeff p uStar u k := by
  let c : ℝ → ℝ := fun _ => p.ν * uStar ^ p.γ
  have hc : IntervalIntegrable c volume 0 1 := intervalIntegrable_const
  have hcl : IntervalIntegrable
      (fun x => c x + paper3IntervalEllipticLinearProfile p uStar u x)
      volume 0 1 := hc.add hlin
  have hadd1 := cosineCoeffs_add_of_intervalIntegrable k hc hlin
  have hadd2 := cosineCoeffs_add_of_intervalIntegrable k hcl hrem
  have hsource : cosineCoeffs
      (fun x => p.ν * intervalDomainLift u x ^ p.γ) k =
      cosineCoeffs c k +
        cosineCoeffs (paper3IntervalEllipticLinearProfile p uStar u) k +
          cosineCoeffs
            (paper3IntervalEllipticRemainderProfile p uStar u) k := by
    calc
      cosineCoeffs (fun x => p.ν * intervalDomainLift u x ^ p.γ) k =
          cosineCoeffs
            (fun x =>
              (c x + paper3IntervalEllipticLinearProfile p uStar u x) +
                paper3IntervalEllipticRemainderProfile p uStar u x) k := by
            apply congrArg (fun f : ℝ → ℝ => cosineCoeffs f k)
            funext x
            exact (paper3IntervalEllipticSource_pointwise_split
              p uStar u x).trans (by rfl)
      _ = cosineCoeffs
            (fun x => c x + paper3IntervalEllipticLinearProfile p uStar u x) k +
          cosineCoeffs
            (paper3IntervalEllipticRemainderProfile p uStar u) k := hadd2
      _ = _ := by rw [hadd1]
  have hconstLift : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (fun _ : intervalDomainPoint => uStar) x = uStar := by
    intro x hx
    simp [intervalDomainLift, hx]
  have hconstCoeff :
      intervalNeumannResolverSourceCoeff p (fun _ => uStar) k =
        (cosineCoeffs c k : ℂ) := by
    change (cosineCoeffs
      (fun x => p.ν * intervalDomainLift
        (fun _ : intervalDomainPoint => uStar) x ^ p.γ) k : ℂ) =
      (cosineCoeffs c k : ℂ)
    exact_mod_cast paper3_cosineCoeffs_congr_on_Icc
      (fun x hx => by simp [c, hconstLift x hx]) k
  rw [hconstCoeff]
  have hsourceCoeff :
      intervalNeumannResolverSourceCoeff p u k =
        (cosineCoeffs
          (fun x => p.ν * intervalDomainLift u x ^ p.γ) k : ℂ) := by
    rfl
  rw [hsourceCoeff]
  simp only [paper3IntervalEllipticLinearSourceCoeff,
    paper3IntervalEllipticRemainderSourceCoeff]
  exact_mod_cast hsource
/-- The resolved coefficient of the nonlinear elliptic remainder. -/
def paper3IntervalEllipticRemainderResolvedCoeff
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ) : ℂ :=
  shiftedNeumannResolventCoeff 0 (p.μ : ℂ)
    (paper3IntervalEllipticRemainderSourceCoeff p uStar u) k
/-- The resolved coefficient of the linear elliptic perturbation. -/
def paper3IntervalEllipticLinearResolvedCoeff
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ) : ℂ :=
  shiftedNeumannResolventCoeff 0 (p.μ : ℂ)
    (paper3IntervalEllipticLinearSourceCoeff p uStar u) k
/-- Exact resolved-coefficient split, inherited from diagonal linearity of the
Neumann elliptic resolvent. -/
theorem intervalNeumannResolverCoeff_split
    (p : CM2Params) (uStar : ℝ)
    (u : intervalDomainPoint → ℝ) (k : ℕ)
    (hlin : IntervalIntegrable
      (paper3IntervalEllipticLinearProfile p uStar u) volume 0 1)
    (hrem : IntervalIntegrable
      (paper3IntervalEllipticRemainderProfile p uStar u) volume 0 1) :
    intervalNeumannResolverCoeff p u k =
      intervalNeumannResolverCoeff p (fun _ => uStar) k +
        paper3IntervalEllipticLinearResolvedCoeff p uStar u k +
          paper3IntervalEllipticRemainderResolvedCoeff p uStar u k := by
  have hsource := intervalNeumannResolverSourceCoeff_split
    p uStar u k hlin hrem
  unfold intervalNeumannResolverCoeff
    paper3IntervalEllipticLinearResolvedCoeff
    paper3IntervalEllipticRemainderResolvedCoeff
    shiftedNeumannResolventCoeff
  rw [hsource]
  ring
end
end Chemotaxis.Paper3
end


