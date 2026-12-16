-- Prove2me | Definitions.hex_00.hex_d4.Def_Chemotaxis_Paper2_IntervalDomainResolverSupQuantitative
-- name    : Chemotaxis_Paper2_IntervalDomainResolverSupQuantitative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:10.084558+00:00
-- url     : https://prove2.me/theorems/00d4671e-74c0-5663-a0c4-8bdc6ac49070
-- title:
--   Neumann Resolvent of the Zero Source on the Unit Interval
-- statement:
--   Fix $\mu,\nu,\gamma>0$. For a profile $w$ on $[0,1]$ and $k\ge0$ let $\hat a_k(w)$ be the normalized Neumann cosine coefficients of the source $\nu\bar w^{\gamma}$, with $\bar w$ the extension of $w$ by $0$ to $\mathbb R$. They are $$\hat a_0(w)=\int_0^1\nu\bar w^{\gamma}\,dx,\qquad \hat a_k(w)=2\int_0^1\nu\bar w^{\gamma}\cos(k\pi x)\,dx\quad(k\ge1).$$ Set $\lambda_k=k^2\pi^2$ and define the resolved coefficients $\hat v_k(w)=\hat a_k(w)/(\mu+\lambda_k)$, the resolvent value and the resolvent gradient by $$R(w)(x)=\sum_{k\ge0}\hat v_k(w)\cos(k\pi x),\qquad \partial_xR(w)(x)=\sum_{k\ge0}\hat v_k(w)\bigl(-k\pi\sin(k\pi x)\bigr).$$ These series are the spectral form of the solution of $(-\partial_{xx}+\mu)R(w)=\nu w^{\gamma}$ with homogeneous Neumann conditions.
--
--   The bundle states six auxiliary facts about the zero profile $w\equiv0$. Since $\gamma>0$, the source $\nu\cdot0^{\gamma}$ vanishes identically. Consequently every source coefficient satisfies $\hat a_k(0)=0$ and every resolved coefficient satisfies $\hat v_k(0)=0$. The resolvent value satisfies $R(0)(x)=0$ and the resolvent gradient satisfies $\partial_xR(0)(x)=0$ for every $x\in[0,1]$. Moreover, for every real $x$ both series $$\sum_{k\ge0}\hat v_k(0)\cos(k\pi x)\quad\text{and}\quad\sum_{k\ge0}\hat v_k(0)\bigl(-k\pi\sin(k\pi x)\bigr)$$ are summable, since all of their terms vanish.
--
--   The facts are elementary properties of the zero input. They show that the spectral resolvent and its gradient map the zero profile to the zero function, with summable series at every real point. The bundle contains no quantitative bound.
-- source:
--   Chemotaxis/Paper2/IntervalDomainResolverSupQuantitative.lean, lines 54-104, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_18.Def_Chemotaxis_PDE_Interval_IntervalNeumannEllipticResolverR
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
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.PDE
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.PDE.ResolventEstimate Chemotaxis.CosineParsevalTransfer
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.Paper2
noncomputable section
/-- The zero coefficient field: the source cosine coefficients of the zero
function vanish (the source `ν·0^γ = 0` since `γ > 0`, so every raw cosine
coefficient is the integral of `0`). -/
theorem intervalNeumannResolverSourceCoeff_zero (p : CM2Params) (k : ℕ) :
    intervalNeumannResolverSourceCoeff p (fun _ => 0) k = 0 := by
  have hγ : p.γ ≠ 0 := ne_of_gt p.hγ
  -- the source function `ν · (lift 0)^γ` is identically `0` on ℝ.
  have hzero : (fun x : ℝ =>
      ((p.ν * intervalDomainLift (fun _ => (0:ℝ)) x ^ p.γ : ℝ) : ℂ)) = fun _ => 0 := by
    funext x
    have hl : intervalDomainLift (fun _ => (0:ℝ)) x = 0 := by
      unfold intervalDomainLift; by_cases hx : x ∈ Set.Icc (0:ℝ) 1 <;> simp [hx]
    rw [hl, Real.zero_rpow hγ]
    simp
  unfold intervalNeumannResolverSourceCoeff
  rw [hzero]
  simp [unitIntervalNeumannCosineCoeff, unitIntervalCosineRawCoeff]
/-- The resolved coefficient of the zero function vanishes. -/
theorem intervalNeumannResolverCoeff_zero (p : CM2Params) (k : ℕ) :
    intervalNeumannResolverCoeff p (fun _ => 0) k = 0 := by
  unfold intervalNeumannResolverCoeff shiftedNeumannResolventCoeff
  rw [intervalNeumannResolverSourceCoeff_zero]
  ring
/-- The resolver value series of the zero function vanishes. -/
theorem intervalNeumannResolverR_zero (p : CM2Params) (x : intervalDomainPoint) :
    intervalNeumannResolverR p (fun _ => 0) x = 0 := by
  unfold intervalNeumannResolverR
  simp [intervalNeumannResolverCoeff_zero]
/-- The resolver gradient series of the zero function vanishes. -/
theorem intervalNeumannResolverRGrad_zero (p : CM2Params) (x : intervalDomainPoint) :
    intervalNeumannResolverRGrad p (fun _ => 0) x = 0 := by
  unfold intervalNeumannResolverRGrad
  simp [intervalNeumannResolverCoeff_zero]
/-- Pointwise/sine summability of the zero function's resolver series (both are the
zero series, trivially summable). -/
theorem zero_resolver_cosineSeries_summable (p : CM2Params) (x : ℝ) :
    Summable fun k : ℕ =>
      (intervalNeumannResolverCoeff p (fun _ => 0) k).re * unitIntervalCosineMode k x := by
  simp only [intervalNeumannResolverCoeff_zero, Complex.zero_re, zero_mul]
  exact summable_zero
theorem zero_resolver_sineSeries_summable (p : CM2Params) (x : ℝ) :
    Summable fun k : ℕ =>
      (intervalNeumannResolverCoeff p (fun _ => 0) k).re *
        (-((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * x)) := by
  simp only [intervalNeumannResolverCoeff_zero, Complex.zero_re, zero_mul]
  exact summable_zero
end
end Chemotaxis.Paper2
end


