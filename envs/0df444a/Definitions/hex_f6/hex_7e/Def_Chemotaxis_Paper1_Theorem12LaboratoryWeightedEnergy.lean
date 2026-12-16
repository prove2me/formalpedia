-- Prove2me | Definitions.hex_f6.hex_7e.Def_Chemotaxis_Paper1_Theorem12LaboratoryWeightedEnergy
-- name    : Chemotaxis_Paper1_Theorem12LaboratoryWeightedEnergy
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:53.929413+00:00
-- url     : https://prove2.me/theorems/f67e1e9e-cfc8-58c3-b314-5bf9a3f04b2b
-- title:
--   Moving and laboratory weighted perturbation energies
-- statement:
--   For a wave of speed $c$, the solution in the moving coordinate is $u(t,z+ct)$ with $z=x-ct$. The two weighted energies are
--   $$
--   \begin{aligned}
--   E_{\mathrm{mov}}(t)&=\int_{\mathbb R}e^{2\eta z}|u(t,z+ct)-U(z)|^2\,dz,\\
--   E_{\mathrm{lab}}(t)&=\int_{\mathbb R}e^{2\eta x}|u(t,x)-U(x-ct)|^2\,dx.
--   \end{aligned}
--   $$
--   Convergence in the moving weighted space requires the moving integrand to be integrable for all sufficiently large $t$ and $E_{\mathrm{mov}}(t)\to0$ as $t\to+\infty$. Two auxiliary test functions are the transported perturbation $U(x-ct)+e^{-\lambda t}f(x-ct)$ and the pulse $e^{-\eta z}\mathbf 1_{[0,1]}(z)$, whose squared weighted integral is one.
--
--   The definitions distinguish which coordinate carries the exponential weight and separate genuine weighted convergence from convergence of the bare integral without an integrability requirement.
-- source:
--   Chemotaxis/Paper1/Theorem12LaboratoryWeightedEnergy.lean, lines 18-257, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Weighted perturbation energy in the coordinate moving with the wave. -/
def coMovingWeightedL2Energy
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z : ℝ,
    Real.exp (2 * η * z) * |u t (z + c * t) - U z| ^ 2
/-- Laboratory solution observed in the coordinate moving at speed `c`. -/
def coMovingPath (c : ℝ) (u : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  u t (z + c * t)
/-- The laboratory-coordinate weighted perturbation energy appearing in the
current Lean headline and literally printed in (1.21). -/
def laboratoryWeightedL2Energy
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ,
    Real.exp (2 * η * x) * |u t x - U (x - c * t)| ^ 2
/-- The convergence actually proved by a moving-coordinate energy argument.

The eventual integrability clause is essential: the Bochner integral is
defined to be zero for a non-integrable function, so convergence of the bare
integral would not by itself express weighted `L²` convergence. -/
def CoMovingWeightedL2Convergence
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  (∀ᶠ t in atTop, Integrable (fun z : ℝ =>
    Real.exp (2 * η * z) * |u t (z + c * t) - U z| ^ 2)) ∧
  Tendsto (coMovingWeightedL2Energy η c u U) atTop (𝓝 0)
def transportedDecayingPerturbation
    (c lam : ℝ) (U f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  U (x - c * t) + Real.exp (-lam * t) * f (x - c * t)
/-- A compactly supported pulse normalized so its `η`-weighted energy is
exactly one. -/
def compactWeightedPulse (η z : ℝ) : ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun y => Real.exp (-η * y)) z
end Chemotaxis.Paper1
end
end


