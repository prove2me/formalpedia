-- Prove2me | Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
-- name    : Chemotaxis_Paper3_EventualExponentialStability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:24:38.3104+00:00
-- url     : https://prove2.me/theorems/8f23ea0a-56aa-59e1-9b6e-923039429ee4
-- title:
--   Eventual exponential stability of spatially homogeneous chemotaxis equilibria
-- statement:
--   On a smooth bounded domain $\Omega\subset\mathbb R^N$ with $N\ge 1$, this collection defines a constant equilibrium, an eventual exponential convergence estimate, and two local stability properties, then assembles them into a spectral threshold statement. The parameters satisfy $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$, with $\chi_0\in\mathbb R$. A constant equilibrium $(u_*,v_*)$ satisfies $u_*>0$, $v_*\ge 0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. For prescribed real $C$, $r$, and $t_0$, the eventual exponential convergence condition in the prescribed $C^1$ distance $d_{C^1}$ is
--   $$
--   d_{C^1}(u(t),u_*)+d_{C^1}(v(t),v_*)\le C e^{-rt}\qquad\text{for every }t\ge t_0.
--   $$
--
--   Local stability from the supremum norm means that there exist $\delta,A,r,t_0>0$ such that every admissible initial datum $u_0$ that is strictly positive in $\Omega$ and satisfies $\|u_0-u_*\|_\infty<\delta$ admits a global classical solution pair satisfying the displayed estimate with $C=A$. The initial trace requires that for every $\varepsilon>0$ there exist $\eta>0$ such that $\|u(t)-u_0\|_\infty<\varepsilon$ whenever $0<t<\eta$. Global classical solvability requires classical regularity on every positive finite time interval $0<t<T$, with $u>0$ and $v\ge 0$ on $\overline\Omega$. In the interior the pair satisfies $u_t=\Delta u-\chi_0\mathcal D(u,v)+u(a-bu^\alpha)$ and $0=\Delta v-\mu v+\nu u^\gamma$, where $\mathcal D$ is the prescribed chemotactic divergence. Both normal derivatives vanish on $\partial\Omega$. The mass-constrained definition has the same quantifier order and adds the initial restriction $\int_\Omega u_0=|\Omega|u_*$.
--
--   For the supplied sequence of spectral values $(\lambda_n)_{n\in\mathbb N}$, the auxiliary growth rate is
--   $$
--   s(\lambda)=-\lambda+\frac{\chi_0\nu\gamma\,u_*^{m+\gamma-1}\lambda}{(1+v_*)^\beta(\mu+\lambda)}-a\alpha.
--   $$
--   Linear stability means $s(\lambda_n)<0$ for every $n\ne 0$, whereas linear instability means $s(\lambda_n)>0$ for at least one $n\ne 0$. For $a>0$ and $b>0$, the threshold statement concerns the equilibrium with $u_*=(a/b)^{1/\alpha}$ and $v_*=(\nu/\mu)u_*^\gamma$. Below the prescribed threshold $\chi_{\mathrm{crit}}(u_*)$ it asserts both linear stability and eventual local stability from the supremum norm. Above that threshold it asserts linear instability. When $a=b=0$, the statement applies to every $u_*>0$ with $v_*=(\nu/\mu)u_*^\gamma$. Below the threshold it asserts both linear stability and the mass-constrained form of eventual local stability. Above the threshold it asserts linear instability without a mass restriction. Neither comparison includes equality.
--
--   The eventual variant retains the linear conclusions of the original threshold result and changes only the time range of the nonlinear $C^1$ estimate. The estimate is required from an existentially chosen positive time that is uniform over the eligible initial data, with the initial mass restriction entering only the nonlinear stability conclusion when both reaction coefficients vanish.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorems 2.2–2.5, PDF pp. 11–13.
-- source:
--   Chemotaxis/Paper3/EventualExponentialStability.lean, lines 17-140, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
/-- Exponential `C¹` convergence after an explicitly supplied starting time. -/
def EventualExponentialC1ConvergenceWith
    (D : BoundedDomainData) (N : StabilityNorms D)
    (u v : ℝ → D.Point → ℝ) (uStar vStar C rate t₀ : ℝ) : Prop :=
  ∀ t, t₀ ≤ t →
    N.c1Distance (u t) (fun _ => uStar) +
      N.c1Distance (v t) (fun _ => vStar) ≤ C * Real.exp (-rate * t)
/-- The two constants are a positive spatially homogeneous steady state of
the parabolic-elliptic Paper3 system. -/
structure Paper3ConstantEquilibrium
    (p : CM2Params) (uStar vStar : ℝ) : Prop where
  u_pos : 0 < uStar
  v_nonneg : 0 ≤ vStar
  reaction_eq_zero :
    uStar * (p.a - p.b * uStar ^ p.α) = 0
  elliptic_relation :
    p.μ * vStar = p.ν * uStar ^ p.γ
/-- Sup-norm local stability with exponential `C¹` decay after a positive
smoothing time. -/
def EventualLocallyExponentiallyStableFromSup
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (uStar vStar : ℝ) : Prop :=
  ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
    ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
      SupCloseToConstant D u₀ uStar δ →
        ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2GlobalClassicalSolution D p u v ∧
          InitialTrace D u₀ u ∧
          EventualExponentialC1ConvergenceWith
            D N u v uStar vStar A rate t₀
/-- Mass-constrained counterpart of eventual sup-norm local stability. -/
def EventualMassConstrainedLocallyExponentiallyStableFromSup
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (uStar vStar : ℝ) : Prop :=
  ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
    ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
      SupCloseToConstant D u₀ uStar δ →
      D.integral u₀ = D.volume * uStar →
        ∃ u v : ℝ → D.Point → ℝ,
          IsPaper2GlobalClassicalSolution D p u v ∧
          InitialTrace D u₀ u ∧
          EventualExponentialC1ConvergenceWith
            D N u v uStar vStar A rate t₀
/-- Additive eventual-exponential variant of Paper3 Theorem 2.2.

The original `Theorem_2_2` remains unchanged.  The only change here is that
the nonlinear `C¹` convergence conjunct begins at an existential positive
time `t₀`.  The linear stable/unstable conclusions are identical. -/
def Theorem_2_2_EventualExponentialStability
    (D : BoundedDomainData) (p : CM2Params) (S : SpectralData)
    (N : StabilityNorms D) (C : Paper3Constants D p) : Prop :=
  (∀ (ha : 0 < p.a) (hb : 0 < p.b),
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    p.χ₀ < C.chiCritical eq.1 →
      LinearlyStable S p eq.1 eq.2 ∧
      ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
        ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
          SupCloseToConstant D u₀ eq.1 δ →
            ∃ u v : ℝ → D.Point → ℝ,
              IsPaper2GlobalClassicalSolution D p u v ∧
              InitialTrace D u₀ u ∧
              EventualExponentialC1ConvergenceWith
                D N u v eq.1 eq.2 A rate t₀) ∧
  (∀ (ha : 0 < p.a) (hb : 0 < p.b),
    let eq := positiveEquilibrium p ⟨ha, hb⟩
    C.chiCritical eq.1 < p.χ₀ →
      LinearlyUnstable S p eq.1 eq.2) ∧
  (p.a = 0 → p.b = 0 →
    ∀ uStar > 0,
      let eq := minimalEquilibrium p uStar
      p.χ₀ < C.chiCritical uStar →
        LinearlyStable S p eq.1 eq.2 ∧
        ∃ δ > 0, ∃ A > 0, ∃ rate > 0, ∃ t₀ > 0,
          ∀ u₀ : D.Point → ℝ, PositiveInitialDatum D u₀ →
            SupCloseToConstant D u₀ eq.1 δ →
            D.integral u₀ = D.volume * uStar →
              ∃ u v : ℝ → D.Point → ℝ,
                IsPaper2GlobalClassicalSolution D p u v ∧
                InitialTrace D u₀ u ∧
                EventualExponentialC1ConvergenceWith
                  D N u v eq.1 eq.2 A rate t₀) ∧
  (p.a = 0 → p.b = 0 →
    ∀ uStar > 0,
      let eq := minimalEquilibrium p uStar
      C.chiCritical uStar < p.χ₀ →
        LinearlyUnstable S p eq.1 eq.2)
end
end Chemotaxis.Paper3
end


