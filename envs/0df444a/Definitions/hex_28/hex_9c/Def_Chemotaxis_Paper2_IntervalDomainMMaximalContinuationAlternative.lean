-- Prove2me | Definitions.hex_28.hex_9c.Def_Chemotaxis_Paper2_IntervalDomainMMaximalContinuationAlternative
-- name    : Chemotaxis_Paper2_IntervalDomainMMaximalContinuationAlternative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:28:59.313133+00:00
-- url     : https://prove2.me/theorems/289cfec8-fe03-5f2a-b769-e013668a7669
-- title:
--   Overlap uniqueness and the maximal continuation alternative for nonlinear chemotaxis on the unit interval
-- statement:
--   Fix a positive integer $N$ and real parameters $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge 0$, and $\chi_0\in\mathbb R$. For every bounded continuous $u_0\colon[0,1]\to\mathbb R$ with $u_0(x)\ge\eta$ for some $\eta>0$ and every $x\in[0,1]$, the corrected statement asserts overlap uniqueness and a maximal continuation alternative for the system
--   $$
--   \begin{aligned}
--    u_t &= u_{xx}-\chi_0\partial_x\!\left(\frac{u^m v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--    0 &= v_{xx}-\mu v+\nu u^\gamma .
--   \end{aligned}
--   $$
--   A classical solution up to $T>0$ satisfies these equations on $(0,T)\times(0,1)$, with $u>0$ and $v\ge 0$ on $(0,T)\times[0,1]$. At each positive time before $T$, both spatial profiles are $C^2$ on $(0,1)$ and have vanishing one-sided spatial derivatives at both endpoints. At each $x\in[0,1]$, both time profiles are $C^1$ on $(0,T)$, and $u_t$ is jointly continuous on the open space–time cylinder. The initial trace requires that for every $\varepsilon>0$ there be a $\delta>0$ such that $\sup_{x\in[0,1]}|u(t,x)-u_0(x)|<\varepsilon$ whenever $0<t<\delta$. Overlap uniqueness means that any two classical solutions with this trace up to horizons $T_1$ and $T_2$ agree in both components for every $0<t<\min(T_1,T_2)$ and every $x\in[0,1]$.
--
--   Let $\mathcal H$ be the set of positive horizons admitting such a solution with the prescribed trace. Either $\mathcal H$ is unbounded above and a single pair with that trace is a classical solution up to every $T>0$, or $\mathcal H$ is bounded above and a classical solution with that trace exists up to $T_*=\sup\mathcal H$. In the finite case at least one of the following conditions holds, and the first is required whenever $m\ge 1$.
--   $$
--   \begin{aligned}
--   &\forall M\in\mathbb R\ \forall S\in(0,T_*)\ \exists t\in(S,T_*)\ \exists x\in(0,1)\quad u(t,x)>M,\\
--   &\forall \delta>0\ \forall S\in(0,T_*)\ \exists t\in(S,T_*)\ \exists x\in(0,1)\quad u(t,x)<\delta .
--   \end{aligned}
--   $$
--
--   The statement ensures consistency of both solution components on common lifetimes and places the finite alternative at the supremum of all attainable horizons. The correction localizes the obstruction to continuation to every time tail before that endpoint, rather than merely requiring large or small values somewhere during the lifetime.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Proposition 1.1, PDF p. 6.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMMaximalContinuationAlternative.lean, lines 311-374, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f4.hex_e6.Def_Chemotaxis_Paper2_IntervalDomainMBoundedReachability
import Definitions.hex_c2.hex_d8.Def_Chemotaxis_Paper2_IntervalDomainMEndpointAlternative
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
/-- The canonical continuation dichotomy for the faithful general-`m`
equation.  Unlike the compatibility carrier, this proposition records in its
statement that the finite branch is realized exactly at the supremum of the
reachable horizons and that its blow-up/floor-collapse witnesses occur in
every time tail approaching that endpoint. -/
def CanonicalMaximalContinuationM
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) : Prop :=
  (¬ BddAbove (reachableClassicalHorizonSetM p u₀) ∧
    ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2GlobalClassicalSolution intervalDomainM p u v ∧
      InitialTrace intervalDomainM u₀ u) ∨
  (BddAbove (reachableClassicalHorizonSetM p u₀) ∧
    ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2ClassicalSolution intervalDomainM p
        (finiteMaximalReachableHorizonM p u₀) u v ∧
      InitialTrace intervalDomainM u₀ u ∧
      EndpointFiniteHorizonAlternative intervalDomainM
        (finiteMaximalReachableHorizonM p u₀) u ∧
      (1 ≤ p.m →
        UpperEndpointTail intervalDomainM
          (finiteMaximalReachableHorizonM p u₀) u))
/-- Corrected Paper 2 Proposition 1.1 on the paper-faithful interval model,
including uniqueness on overlaps and the endpoint-local maximal alternative. -/
def CorrectedProposition_1_1_intervalDomainM (p : CM2Params) : Prop :=
  ∀ u₀ : intervalDomainPoint → ℝ,
    PaperPositiveInitialDatum intervalDomainM u₀ →
      IntervalMClassicalSolutionOverlapUniqueAt p u₀ ∧
      CanonicalMaximalContinuationM p u₀
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end


