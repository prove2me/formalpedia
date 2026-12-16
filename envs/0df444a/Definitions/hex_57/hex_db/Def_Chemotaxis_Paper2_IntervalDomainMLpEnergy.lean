-- Prove2me | Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
-- name    : Chemotaxis_Paper2_IntervalDomainMLpEnergy
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:06.721716+00:00
-- url     : https://prove2.me/theorems/57dbd0e8-56b1-538d-9198-9deb6fef9a87
-- title:
--   Chemotactic terms in the power energy balance on the unit interval for general exponent m
-- statement:
--   Work on $[0,1]$ with parameters $m>0$ and $\beta\ge0$. Let $u,v$ be time-dependent profiles on $[0,1]$, fix a time $t$, and write $u=u(t,\cdot)$, $v=v(t,\cdot)$, extended by $0$ outside $[0,1]$ when derivatives are taken. For a real exponent $q$ the diffusion test function is
--   $$
--   \phi(x)=|u(x)|^{q-2}\,u(x),
--   $$
--   which is the multiplier obtained by testing the $u$-equation against $|u|^{q-2}u$. The chemotactic divergence with general exponent $m$ is
--   $$
--   \partial_x\!\left(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\right).
--   $$
--
--   Two quantities are defined.
--
--   The chemotaxis term before moving the divergence off the flux is
--   $$
--   \int_0^1 \phi(x)\,\partial_x\!\left(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\right)dx .
--   $$
--
--   The signed cross term after integration by parts is
--   $$
--   \int_0^1 \frac{u^{\,q+m-2}\,u_x\,v_x}{(1+v)^{\beta}}\,dy .
--   $$
--   Both are interval integrals over $(0,1)$ and powers of $u$ are meant for positive $u$. No auxiliary lemmas are stated in the bundle, and in particular the bundle does not state any relation between the two quantities.
--
--   The bundle names the chemotactic term tested against the power multiplier and the signed cross integral that appears after the divergence is moved off the flux, the latter keeping its sign. The relation between the two is not stated here.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMLpEnergy.lean, lines 23-39, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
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
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- Chemotaxis term before moving the divergence off the flux. -/
def lpChemotaxisIntegralM
    (p : CM2Params) (pExp : ℝ)
    (u v : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral
    (fun x => intervalDomainLpDiffusionTest pExp u t x *
      intervalDomainChemotaxisDivM p (u t) (v t) x)
/-- Signed cross term after integration by parts. -/
def lpSignedCrossIntegralM
    (p : CM2Params) (pExp : ℝ)
    (u v : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    (intervalDomainLift (u t) y) ^ (pExp + p.m - 2) *
      deriv (intervalDomainLift (u t)) y *
      deriv (intervalDomainLift (v t)) y /
        (1 + intervalDomainLift (v t) y) ^ p.β
end
end Chemotaxis.Paper2.IntervalDomainM
end


