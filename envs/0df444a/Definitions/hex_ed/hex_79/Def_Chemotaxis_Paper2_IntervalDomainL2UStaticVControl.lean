-- Prove2me | Definitions.hex_ed.hex_79.Def_Chemotaxis_Paper2_IntervalDomainL2UStaticVControl
-- name    : Chemotaxis_Paper2_IntervalDomainL2UStaticVControl
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:30:17.791463+00:00
-- url     : https://prove2.me/theorems/ed7946fa-c33a-56ac-a0dc-56afb5427dc8
-- title:
--   Summability of the Neumann elliptic resolvent cosine series under quadratic source decay
-- statement:
--   Let $\mu,\nu,\gamma>0$. For a real function $u$ on $[0,1]$ with zero extension $\widetilde u$ to $\mathbb R$, the normalized Neumann cosine coefficients of the source $\nu\widetilde u^\gamma$ are
--   $$
--   a_0=\int_0^1\nu\,\widetilde u(x)^\gamma\,dx,\qquad a_k=2\int_0^1\cos(k\pi x)\,\nu\,\widetilde u(x)^\gamma\,dx\quad(k\ge1),
--   $$
--   and the coefficients of the Neumann elliptic resolvent $Ru(x)=\sum_{k\ge0}r_k\cos(k\pi x)$ are
--   $$
--   r_k=\frac{a_k}{\mu+(k\pi)^2}\qquad(k\ge0).
--   $$
--   The bundle introduces no new objects. It states three auxiliary facts.
--
--   First, if $C\ge0$ and $|a_k|\le C/(k\pi)^2$ for every $k\ge1$, then the sequence $\bigl(|r_k|\bigr)_{k\ge0}$ is summable. Second, if $u$ admits such a quadratic decay bound with some constant $C\ge0$, then for every $x\in\mathbb R$ the series $\sum_{k\ge0}r_k\cos(k\pi x)$ is summable.
--
--   Third, the decay hypothesis is removed for solutions. Let $a,b,\beta\ge0$, $\alpha>0$ and $\chi_0\in\mathbb R$, and let $(u,v)$ be a classical solution on $[0,1]$ up to time $T>0$ of
--   $$
--   u_t=u_{xx}-\chi_0\Bigl(\frac{u\,v_x}{(1+v)^\beta}\Bigr)_x+u\,(a-b\,u^\alpha),\qquad 0=v_{xx}-\mu v+\nu u^\gamma
--   $$
--   in $0<x<1$, with homogeneous Neumann conditions for $u$ and $v$ at $x=0$ and $x=1$, interior $C^2$ regularity in space, and $u>0$ and $v\ge0$ on $[0,1]$ for $0<t<T$. Then for every $0<t<T$ and every $x\in\mathbb R$, the series $\sum_{k\ge0}r_k\cos(k\pi x)$ built from the slice $u(t,\cdot)$ is summable.
--
--   These facts provide pointwise summability of the cosine series that defines the elliptic resolvent of a solution slice, a hypothesis required by supremum-norm Lipschitz estimates for that resolvent.
-- source:
--   Chemotaxis/Paper2/IntervalDomainL2UStaticVControl.lean, lines 55-192, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f1.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyInequality
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- **Value-series `ℓ¹` majorant from source-coefficient quadratic decay.**

Given `|(source coeff).re| ≤ C/(kπ)²` for `k ≥ 1`, the resolver value coefficients
`|(v̂_k).re|` are absolutely summable: for `k ≥ 1`,

  `|(v̂_k).re| = |(source).re|/(μ+λ_k) ≤ (C/(kπ)²)/(kπ)² = (C/π⁴)·1/k⁴`,

summable by comparison with `∑ 1/k⁴` (in fact `∑ 1/k²`). -/
theorem resolverValue_majorant_summable_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ k : ℕ, 1 ≤ k →
      |(intervalNeumannResolverSourceCoeff p u k).re| ≤ C / ((k : ℝ) * Real.pi) ^ 2) :
    Summable fun k : ℕ => |(intervalNeumannResolverCoeff p u k).re| := by
  classical
  rw [← summable_nat_add_iff 1]
  -- Majorant `(C/π²)·1/(k+1)²`.
  have hmaj : Summable fun k : ℕ => (C / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
    have hp2 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
      have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      simpa using (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).2 this
    exact hp2.mul_left _
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) ?_ hmaj
  intro k
  set m : ℕ := k + 1 with hm
  have hm1 : 1 ≤ m := Nat.le_add_left 1 k
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
  have hmpi_pos : (0 : ℝ) < (m : ℝ) * Real.pi := mul_pos hmpos Real.pi_pos
  have hden_pos : 0 < p.μ + unitIntervalNeumannSpectrum.eigenvalue m :=
    intervalNeumannResolver_denom_pos p m
  have hlam : unitIntervalNeumannSpectrum.eigenvalue m = (m : ℝ) ^ 2 * Real.pi ^ 2 := rfl
  have hdenlow : ((m : ℝ) * Real.pi) ^ 2 ≤ p.μ + unitIntervalNeumannSpectrum.eigenvalue m := by
    rw [hlam]; nlinarith [p.hμ.le, sq_nonneg ((m:ℝ) * Real.pi)]
  rw [resolverCoeff_re_eq, abs_div, abs_of_pos hden_pos]
  have hnum := hdecay m hm1
  have hmpi_sq_pos : (0 : ℝ) < ((m : ℝ) * Real.pi) ^ 2 := by positivity
  -- `|src|/den ≤ (C/(mπ)²)/(mπ)²`.
  have hden_inv : 1 / (p.μ + unitIntervalNeumannSpectrum.eigenvalue m)
      ≤ 1 / ((m : ℝ) * Real.pi) ^ 2 :=
    one_div_le_one_div_of_le hmpi_sq_pos hdenlow
  have hfrac : |(intervalNeumannResolverSourceCoeff p u m).re| /
        (p.μ + unitIntervalNeumannSpectrum.eigenvalue m)
      ≤ (C / ((m : ℝ) * Real.pi) ^ 2) / ((m : ℝ) * Real.pi) ^ 2 := by
    rw [div_eq_mul_one_div, div_eq_mul_one_div (C / ((m : ℝ) * Real.pi) ^ 2)]
    apply mul_le_mul hnum hden_inv (by positivity) (by positivity)
  refine hfrac.trans ?_
  -- `(C/(mπ)²)/(mπ)² = C/((mπ)²·(mπ)²)`.  Bound by `(C/π²)·1/(k+1)² = C/(π²·(k+1)²)`.
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hmcast : (m : ℝ) = (k : ℝ) + 1 := by rw [hm]; push_cast; ring
  have hmπsq_ge_one : (1 : ℝ) ≤ ((m : ℝ) * Real.pi) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hge : (1 : ℝ) ≤ (m : ℝ) * Real.pi := by
      have := Real.pi_gt_three; nlinarith
    nlinarith [hge]
  -- LHS = C / ((mπ)² · (mπ)²);  RHS = (C/π²)·(1/(k+1)²) = C / (π²·(k+1)²).
  have hLHS : C / ((m : ℝ) * Real.pi) ^ 2 / ((m : ℝ) * Real.pi) ^ 2
      = C / (((m : ℝ) * Real.pi) ^ 2 * ((m : ℝ) * Real.pi) ^ 2) := by
    rw [div_div]
  have hRHS : C / Real.pi ^ 2 * (1 / ((k : ℝ) + 1) ^ 2)
      = C / (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    rw [div_mul_div_comm, mul_one]
  rw [hLHS, hRHS]
  -- Goal: C/((mπ)²·(mπ)²) ≤ C/(π²·(k+1)²); denominators: π²·(k+1)² ≤ (mπ)²·(mπ)².
  refine div_le_div_of_nonneg_left hC (by positivity) ?_
  rw [hmcast]
  have hbase : Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 = (((k : ℝ) + 1) * Real.pi) ^ 2 := by ring
  rw [hbase]
  have hge1 : (1 : ℝ) ≤ (((k : ℝ) + 1) * Real.pi) ^ 2 := by
    rw [← hmcast]; exact hmπsq_ge_one
  nlinarith [hge1, sq_nonneg (((k : ℝ) + 1) * Real.pi)]
/-- Cosine value-series summability at a point, from source quadratic decay. -/
theorem resolver_cosineSeries_summable_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u) (x : ℝ) :
    Summable fun k : ℕ =>
      (intervalNeumannResolverCoeff p u k).re * unitIntervalCosineMode k x := by
  have hval := resolverValue_majorant_summable_of_sourceDecay hdecay.C_nonneg hdecay.decay
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_ hval
  intro k
  rw [Real.norm_eq_abs, abs_mul, unitIntervalCosineMode]
  have hcos : |Real.cos ((k : ℝ) * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
  calc |(intervalNeumannResolverCoeff p u k).re| * |Real.cos ((k : ℝ) * Real.pi * x)|
      ≤ |(intervalNeumannResolverCoeff p u k).re| * 1 :=
        mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
    _ = |(intervalNeumannResolverCoeff p u k).re| := by ring
/-- Cosine value-series summability for a solution's `u(·,t)` (discharges
`hsum` of `intervalNeumannResolverR_sup_lipschitz`). -/
theorem solution_resolver_cosineSeries_summable
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : ℝ) :
    Summable fun k : ℕ =>
      (intervalNeumannResolverCoeff p (u t) k).re * unitIntervalCosineMode k x :=
  resolver_cosineSeries_summable_of_sourceDecay
    (sourceCoeffQuadraticDecay_of_solution hsol ht) x
end
end Chemotaxis.Paper2
end


