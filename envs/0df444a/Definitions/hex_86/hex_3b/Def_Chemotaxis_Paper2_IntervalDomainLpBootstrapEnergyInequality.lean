-- Prove2me | Definitions.hex_86.hex_3b.Def_Chemotaxis_Paper2_IntervalDomainLpBootstrapEnergyInequality
-- name    : Chemotaxis_Paper2_IntervalDomainLpBootstrapEnergyInequality
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:05.347186+00:00
-- url     : https://prove2.me/theorems/863b02a3-edd3-528d-b2c8-529d5f435441
-- title:
--   Gradient and lower-order comparison conditions for the power-energy bootstrap
-- statement:
--   Let $u:\mathbb R\times[0,1]\to\mathbb R$ be a time-dependent profile, let $T$, $p_0$ and $\rho$ be real numbers. For $q\in\mathbb R$ write
--   $$
--   E_q(t)=\int_0^1|u(t,x)|^q\,dx,\qquad D_q(t)=\int_0^1 u(t,x)^{q-2}\,\bigl|\partial_x u(t,x)\bigr|^2\,dx ,
--   $$
--   where $\partial_x u(t,x)$ is the derivative of the zero extension of $u(t,\cdot)$ at $x$ and powers are real powers. Let the model parameters contain the reaction coefficient $a$.
--
--   Two properties of $u$ are defined in this bundle. No lemma is stated.
--
--   The first property is the Moser gradient comparison on $(0,T)$ above $p_0$. It states that for every $q\ge p_0$ there is a constant $c_q>0$, independent of $t$, such that for every $t\in(0,T)$
--   $$
--   \int_0^1\Bigl|\partial_x\bigl(u(t,\cdot)^{q/2}\bigr)(x)\Bigr|^2dx\,\le\,c_q\,D_q(t),
--   $$
--   where $u(t,\cdot)^{q/2}$ denotes the function $y\mapsto u(t,y)^{q/2}$.
--
--   The second property is the lower-order comparison on $(0,T)$ above $p_0$ with shift $\rho$. It states that for every $q\ge p_0$ there are a constant $K_q>0$ and a real number $L_q$, both independent of $t$, such that for every $t\in(0,T)$
--   $$
--   (a+1)\,E_q(t)\,\le\,K_q\int_0^1 u(t,x)^{q+\rho}\,dx+L_q .
--   $$
--
--   Both properties are conditions on $u$, and nothing is asserted here about any particular profile.
--
--   The first condition lets the absorbed weighted gradient term $D_q$ be rewritten in the Moser form, as the squared gradient of $u^{q/2}$ up to the factor $c_q$. The second condition lets the logistic growth contribution and the energy term $E_q$ be moved to a right-hand side of the form $K_q\int_0^1u^{q+\rho}\,dx+L_q$. They are the two comparison conditions on $u$ that an energy inequality for the powers $E_q$ in a bootstrap of $L^q$ bounds takes as inputs.
-- source:
--   Chemotaxis/Paper2/IntervalDomainLpBootstrapEnergyInequality.lean, lines 12-35, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
/-- Chain-rule comparison needed to express the absorbed weighted-gradient
dissipation in the Moser-gradient form used by `LpBootstrapEnergyInequality`. -/
def IntervalDomainLpMoserGradientControl
    (u : ℝ → intervalDomain.Point → ℝ) (T p0 : ℝ) : Prop :=
  ∀ pExp, p0 ≤ pExp →
    ∃ cGrad > 0, ∀ t, 0 < t → t < T →
      intervalDomain.integral (fun x =>
          (intervalDomain.gradNorm
            (fun y => (u t y) ^ (pExp / 2)) x) ^ 2) ≤
        cGrad * intervalDomainLpWeightedGradientDissipation pExp u t
/-- Lower-order comparison needed to move the logistic growth contribution and
the target `+ ∫u^p` term to the `∫u^(p+rho) + L` right-hand side. -/
def IntervalDomainLpLowerOrderControl
    (params : CM2Params) (u : ℝ → intervalDomain.Point → ℝ)
    (T rho p0 : ℝ) : Prop :=
  ∀ pExp, p0 ≤ pExp →
    ∃ Klow > 0, ∃ Llow,
      ∀ t, 0 < t → t < T →
        (params.a + 1) * intervalDomainLpEnergy pExp u t ≤
          Klow *
              intervalDomain.integral
                (fun x => (u t x) ^ (pExp + rho)) +
            Llow
end Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
end
end


