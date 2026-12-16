-- Prove2me | Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
-- name    : Chemotaxis_Paper2_IntervalDomainEnergyStep
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:09.307348+00:00
-- url     : https://prove2.me/theorems/ef8a13c3-91d5-53c8-9a1b-9c0a1a5f242a
-- title:
--   Terms of the power-weighted energy balance on the unit interval
-- statement:
--   Let $I=[0,1]$. For a function $f:I\to\mathbb R$ write $\tilde f$ for its extension by zero outside $I$. The normal derivative $\partial_\nu f$ at a point $x\in I$ is the right-sided derivative of $\tilde f$ at $0$ if $x=0$, the left-sided derivative of $\tilde f$ at $1$ if $x=1$, and the ordinary derivative $\tilde f'(x)$ if $0<x<1$. The model parameters contain a reaction coefficient $a\ge0$, a damping coefficient $b\ge0$, a reaction exponent $\alpha>0$ and a cross-diffusion exponent $\beta\ge0$. Throughout $u,v:\mathbb R\times I\to\mathbb R$ are time-dependent profiles, $p$ is a real exponent, $t$ is a time and $x\in I$.
--
--   Only definitions are given in this bundle. The two endpoints of $I$ are the points $0$ and $1$ of $I$. For functions $\phi,f:I\to\mathbb R$ the endpoint term of one-dimensional integration by parts is
--   $$
--   \phi(1)\,\partial_\nu f(1)-\phi(0)\,\partial_\nu f(0),
--   $$
--   and the derivative pairing is
--   $$
--   \int_0^1 \tilde\phi'(x)\,\tilde f'(x)\,dx .
--   $$
--   The energy of $u$ at time $t$, the weighted time term and the test function obtained by multiplying the equation for $u$ by $|u|^{p-2}u$ are
--   $$
--   E_p(t)=\int_0^1|u(t,x)|^p\,dx,\qquad
--   W_p(t,x)=|u(t,x)|^{p-2}\,u(t,x)\,\partial_t u(t,x),\qquad
--   \phi_p(t,x)=|u(t,x)|^{p-2}\,u(t,x),
--   $$
--   where $\partial_t u(t,x)$ is the derivative of $s\mapsto u(s,x)$ at $s=t$. The diffusion integral before integration by parts is $\int_0^1\phi_p(t,x)\,\partial_x^2 u(t,x)\,dx$, where $\partial_x^2 u(t,x)$ is the second derivative of the extension of $u(t,\cdot)$. The diffusion dissipation is the derivative pairing of $\phi_p(t,\cdot)$ and $u(t,\cdot)$,
--   $$
--   \int_0^1 \widetilde{\phi_p(t,\cdot)}\,'(x)\,\widetilde{u(t,\cdot)}\,'(x)\,dx .
--   $$
--   The weighted gradient dissipation is
--   $$
--   \int_0^1 u(t,x)^{p-2}\,\bigl|\widetilde{u(t,\cdot)}\,'(x)\bigr|^2\,dx ,
--   $$
--   with real powers. The chemotactic contribution is $\int_0^1\phi_p(t,x)\,\operatorname{div}(u,v)(t,x)\,dx$ with
--   $$
--   \operatorname{div}(u,v)=\partial_x\!\left(\frac{\tilde u\,\tilde v'}{(1+\tilde v)^{\beta}}\right),
--   $$
--   evaluated for the slices $u(t,\cdot)$ and $v(t,\cdot)$. The logistic contribution is
--   $$
--   \int_0^1\phi_p(t,x)\,u(t,x)\bigl(a-b\,u(t,x)^{\alpha}\bigr)\,dx .
--   $$
--   No identity or inequality relating these quantities is stated in this bundle, and in particular no integration by parts, chain rule or sign information is asserted.
--
--   This bundle fixes the individual terms of the energy computation obtained by testing the equation for $u$ on the unit interval with $|u|^{p-2}u$. It separates the energy, the weighted time term, the diffusion integral before and after integration by parts, the weighted gradient term, the chemotactic term, the logistic term and the endpoint term, so that each can be treated separately in an energy balance.
-- source:
--   Chemotaxis/Paper2/IntervalDomainEnergyStep.lean, lines 58-221, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- Left endpoint of the concrete unit interval domain. -/
def intervalDomainLeftEndpoint : intervalDomain.Point :=
  ⟨0, by exact ⟨le_rfl, zero_le_one⟩⟩
/-- Right endpoint of the concrete unit interval domain. -/
def intervalDomainRightEndpoint : intervalDomain.Point :=
  ⟨1, by exact ⟨zero_le_one, le_rfl⟩⟩
/-- Boundary flux term in the one-dimensional integration-by-parts formula. -/
def intervalDomainNeumannBoundaryTerm
    (test f : intervalDomain.Point → ℝ) : ℝ :=
  test intervalDomainRightEndpoint *
      intervalDomain.normalDeriv f intervalDomainRightEndpoint -
    test intervalDomainLeftEndpoint *
      intervalDomain.normalDeriv f intervalDomainLeftEndpoint
/-- The product of lifted spatial derivatives on `[0,1]`. -/
def intervalDomainDerivativePairIntegral
    (test f : intervalDomain.Point → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    deriv (intervalDomainLift test) x * deriv (intervalDomainLift f) x
/-- The Lp energy functional on the concrete interval domain. -/
def intervalDomainLpEnergy
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral (fun x => |u t x| ^ pExp)
/-- The weighted time-derivative term appearing in the Lp chain rule. -/
def intervalDomainLpEnergyWeightedTimeTerm
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ)
    (t : ℝ) (x : intervalDomain.Point) : ℝ :=
  |u t x| ^ (pExp - 2) * u t x * intervalDomain.timeDeriv u t x
/-- Test function used after multiplying the `u` equation by
`|u|^(p-2) u`. -/
def intervalDomainLpDiffusionTest
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ)
    (t : ℝ) (x : intervalDomain.Point) : ℝ :=
  |u t x| ^ (pExp - 2) * u t x
/-- The diffusion integral before integration by parts. -/
def intervalDomainLpDiffusionIntegral
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral
    (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomain.laplacian (u t) x)
/-- The derivative-pair dissipation after interval integration by parts. -/
def intervalDomainLpDiffusionDissipation
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomainDerivativePairIntegral
    (intervalDomainLpDiffusionTest pExp u t) (u t)
/-- The weighted gradient term controlled by the cross-diffusion bootstrap
estimate.  Turning the derivative-pair dissipation into this expression is a
separate spatial chain-rule/coercivity input. -/
def intervalDomainLpWeightedGradientDissipation
    (pExp : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral
    (fun x => (u t x) ^ (pExp - 2) * (intervalDomain.gradNorm (u t) x) ^ 2)
/-- Chemotaxis contribution in the weighted Lp energy identity. -/
def intervalDomainLpChemotaxisIntegral
    (params : CM2Params) (pExp : ℝ)
    (u v : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral
    (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        intervalDomain.chemotaxisDiv params (u t) (v t) x)
/-- Logistic contribution in the weighted Lp energy identity. -/
def intervalDomainLpLogisticIntegral
    (params : CM2Params) (pExp : ℝ)
    (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral
    (fun x =>
      intervalDomainLpDiffusionTest pExp u t x *
        (u t x * (params.a - params.b * (u t x) ^ params.α)))
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end
end


