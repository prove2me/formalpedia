-- Prove2me | Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
-- name    : Chemotaxis_Paper2_IntervalDomainMMass
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:20.881039+00:00
-- url     : https://prove2.me/theorems/a3bfa379-551f-5f33-8246-7411028cbccb
-- title:
--   Continuity, boundedness and the logistic threshold constants for the mass of the general-exponent chemotaxis system on an interval
-- statement:
--   Let $p$ be a parameter record with logistic coefficients $a,b\ge0$ and exponent $\alpha>0$. Consider a positive classical solution $(u,v)$ on the horizon $T>0$ of the general cross diffusion system on $[0,1]$ with homogeneous Neumann conditions, that is, for $0<t<T$ and $0<x<1$
--   $$
--   u_t=u_{xx}-\chi_0\Bigl(\frac{u^{m}v_x}{(1+v)^{\beta}}\Bigr)_x+u\,(a-bu^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--   with $u>0$, $v\ge0$ and twice continuously differentiable slices on the closed interval. For a profile $f$ on $[0,1]$ write $\tilde f$ for its extension by zero to $\mathbb R$.
--
--   Two definitions are made. The carrying capacity threshold of the logistic term is
--   $$
--   K_p=\Bigl(\frac{a}{b}\Bigr)^{1/\alpha},
--   $$
--   with the convention that the quotient $a/b$ is $0$ when $b=0$. For a profile $u_0$ on $[0,1]$, the horizon independent mass bound is
--   $$
--   C_p(u_0)=\max\Bigl\{\Bigl|\int_0^1\tilde u_0(x)\,dx\Bigr|,\,K_p\Bigr\}.
--   $$
--
--   Two auxiliary facts are stated for a positive classical solution of this system and every $t\in(0,T)$. The extended slice $\tilde u(t,\cdot)$ is continuous on $[0,1]$. The set of values $\{|u(t,x)|:x\in[0,1]\}$ is bounded above.
--
--   The threshold $K_p$ is the positive equilibrium of the logistic equation $y'=y(a-by^{\alpha})$ when $a,b>0$, and the mass bound is the larger of the absolute initial mass and this equilibrium. The two regularity facts supply continuity and boundedness of the density slices on the compact interval.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMMass.lean, lines 24-421, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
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
import Mathlib.Analysis.Convex.Integral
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
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
theorem solution_lift_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
  ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
theorem solution_slice_abs_bddAbove
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    BddAbove (Set.range (fun x : intervalDomain.Point => |u t x|)) := by
  have hcont := solution_lift_continuousOn_Icc hsol ht
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := hM ⟨x.1, x.2, rfl⟩
  exact (congrArg abs (intervalDomainLift_coe_apply (u t) x).symm).le.trans hx
/-- The scalar carrying-capacity threshold used by the mass comparison. -/
def massThreshold (p : CM2Params) : ℝ :=
  (p.a / p.b) ^ (1 / p.α)
/-- The horizon-independent carrying-capacity bound used by the faithful
mass comparison. -/
def uniformMassBoundConstant
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) : ℝ :=
  max |intervalDomain.integral u₀| (massThreshold p)
end
end Chemotaxis.Paper2.IntervalDomainM
end


