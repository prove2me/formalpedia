-- Prove2me | Definitions.hex_74.hex_50.Def_Chemotaxis_Paper3_IntervalDomainStrongBasinEntryGeneralM
-- name    : Chemotaxis_Paper3_IntervalDomainStrongBasinEntryGeneralM
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:10:29.78085+00:00
-- url     : https://prove2.me/theorems/745041ed-f7b8-5240-a8d5-b288bd43064e
-- title:
--   Uniform entry into a fractional Neumann ball and eventual exponential decay for nonlinear chemotaxis on the unit interval
-- statement:
--   These two properties concern the parabolic–elliptic chemotaxis system on $[0,1]$ with $m>0$ and no restriction to $m=1$. The parameters satisfy $N\in\mathbb N$, $N>0$, $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge0$, and $\chi_0\in\mathbb R$. At positive times the equations on $(0,1)$ are
--   $$
--   \partial_t u=\partial_{xx}u-\chi_0\partial_x\!\left(\frac{u^m\partial_xv}{(1+v)^\beta}\right)+u(a-bu^\alpha),\qquad 0=\partial_{xx}v-\mu v+\nu u^\gamma.
--   $$
--   Both fields have zero one-sided spatial derivatives at $0$ and $1$, and $u>0$ and $v\ge0$ on the closed interval at positive times. A global classical pair satisfies the classical solution conditions on every time interval $(0,T)$ with $T>0$. These include spatial $C^2$ regularity in the interior at each positive time, $C^1$ time dependence at every point of $[0,1]$, and joint continuity of $\partial_tu$ in the space-time interior. The initial data $u_0$ are bounded and continuous on $[0,1]$ and strictly positive on $(0,1)$. The trace condition is $\|u(t)-u_0\|_\infty\to0$ as $t\downarrow0$, with the supremum taken over $[0,1]$.
--
--   A constant equilibrium satisfies $u_*>0$, $v_*\ge0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. The Neumann eigenvalues are $\lambda_n=n^2\pi^2$ for $n\ge0$. For every $3/4<\sigma<1$, every such equilibrium, and every $g>0$ for which the linearized growth rate of every mode, including $n=0$, is at most $-g$, the first property requires the existence of $\delta>0$ and $t_0>0$ such that for every admissible $u_0$ with $\|u_0-u_*\|_\infty<\delta$ and every global classical pair with trace $u_0$,
--   $$
--   u(t_0)-u_*\in X_2^\sigma,\qquad \|u(t_0)-u_*\|_{X_2^\sigma}\le\frac{R}{2}.
--   $$
--   Here $X_2^\sigma=D((I-\Delta_N)^\sigma)$ is defined by finiteness of the weighted cosine energy $\sum_{n\ge0}(1+\lambda_n)^{2\sigma}|\widehat f_n|^2$ for the perturbation $f$, and the norm is its square root. The auxiliary radius is $R=\min\{R_{\mathrm{loc}},(8A+1)^{-1}\}$, where $R_{\mathrm{loc}}$ is the smaller of the local positivity and trace radius and the reciprocal of the product of the power scaling factor and the $X_2^\sigma$ to $C^1$ bound. The quantity $A$ is the product of the full-mode smoothing constant, the uniform quadratic nonlinear bound, and $(g/4)^{\sigma-1}\Gamma(1-\sigma)$.
--
--   For every such equilibrium, if $a>0$ and the linearized growth rate is strictly negative at every nonzero Neumann mode, the second property requires the existence of $\delta,C,\rho,t_0>0$ such that for every admissible $u_0$ with $\|u_0-u_*\|_\infty<\delta$, every global classical pair with trace $u_0$, and every $t\ge t_0$,
--   $$
--   \|u(t)-u_*\|_{C^1}+\|v(t)-v_*\|_{C^1}\le C e^{-\rho t}.
--   $$
--   The $C^1$ distance is the sum of the supremum of the absolute function difference and the supremum of the absolute spatial derivative of that difference.
--
--   The first definition specifies uniform entry at a common positive time from a supremum-norm neighborhood of the equilibrium density into the prescribed fractional Neumann ball. The second specifies a uniform eventual exponential bound in $C^1$ for both fields under its own linear stability hypothesis. Both quantify over global classical solutions with the prescribed trace and do not assert their existence.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongBasinEntryGeneralM.lean, lines 16-56, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_0b.hex_a1.Def_Chemotaxis_Paper3_IntervalDomainStrongBootstrapGeneralM
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform entry from the physical sup ball into the faithful general-`m`
strong bootstrap ball. -/
def IntervalDomainMSupToStrongBasinEntry (p : CM2Params) : Prop :=
  ∀ sigma uStar vStar gap,
    3 / 4 < sigma → sigma < 1 →
    ∀ (heq : Paper3ConstantEquilibrium p uStar vStar),
    UnitIntervalLinearSpectralGap p uStar vStar gap →
      ∃ delta > 0, ∃ t₀ > 0,
        ∀ u₀ : intervalDomainPoint → ℝ,
          PositiveInitialDatum intervalDomainM u₀ →
          SupCloseToConstant intervalDomainM u₀ uStar delta →
          ∀ u v : ℝ → intervalDomainPoint → ℝ,
            IsPaper2GlobalClassicalSolution intervalDomainM p u v →
            InitialTrace intervalDomainM u₀ u →
              IntervalDomainX2SigmaPerturbation sigma uStar (u t₀) ∧
              intervalDomainX2SigmaDistance sigma uStar (u t₀) ≤
                intervalDomainStrongBootstrapRadiusGeneralM
                  p sigma uStar vStar gap heq / 2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Faithful weak-data orbit interface.  The equation, datum, and trace all
use `intervalDomainM`; unlike the legacy bundle it carries no `p.m = 1`
specialization. -/
def IntervalDomainMWeakSupEventualSpectralSemigroupOrbitBound
    (p : CM2Params) : Prop :=
  ∀ uStar vStar,
    0 < p.a →
    Paper3ConstantEquilibrium p uStar vStar →
    LinearlyStable unitIntervalNeumannSpectrum p uStar vStar →
      ∃ delta > 0, ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
        ∀ u₀ : intervalDomainPoint → ℝ,
          PositiveInitialDatum intervalDomainM u₀ →
          SupCloseToConstant intervalDomainM u₀ uStar delta →
          ∀ u v : ℝ → intervalDomainPoint → ℝ,
            IsPaper2GlobalClassicalSolution intervalDomainM p u v →
            InitialTrace intervalDomainM u₀ u →
              ∀ t, t₀ ≤ t →
                intervalDomainSectorialC1Distance
                    (u t) (fun _ => uStar) +
                  intervalDomainSectorialC1Distance
                    (v t) (fun _ => vStar) ≤
                    C * Real.exp (-rate * t)
end
end Chemotaxis.Paper3
end


