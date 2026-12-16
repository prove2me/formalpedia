-- Prove2me | Definitions.hex_9d.hex_30.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergy
-- name    : Chemotaxis_Paper2_IntervalDomainL2UEnergy
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:18.667716+00:00
-- url     : https://prove2.me/theorems/9d300ee1-b9e2-5c1b-98a2-6ef4119734da
-- title:
--   Density-Only $L^2$ Difference Energy and Its Uniqueness Criteria on the Unit Interval
-- statement:
--   Fix a parameter set $p$ with $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge0$ and $\chi_0\in\mathbb R$. A positive classical solution on $(0,T)$, with $T>0$, is a pair $(u,v)$ of functions on $(0,T)\times[0,1]$ with $u>0$ and $v\ge0$, spatially of class $C^2$ on $(0,1)$ and on $[0,1]$, differentiable in time at every point of $[0,1]$ with a continuous time derivative, with a jointly continuous time derivative on $(0,T)\times(0,1)$, with vanishing one-sided derivatives in $x$ of both components at $0$ and $1$ for every $0<t<T$, and solving for $0<t<T$ and $0<x<1$ $$\partial_tu=\partial_{xx}u-\chi_0\,\partial_x\!\left(\frac{u\,\partial_xv}{(1+v)^{\beta}}\right)+u\,(a-b\,u^{\alpha}),\qquad 0=\partial_{xx}v-\mu v+\nu u^{\gamma}.$$ A positive initial datum is a continuous bounded function $u_0$ on $[0,1]$ that is strictly positive on $(0,1)$. A solution has initial trace $u_0$ if for every $\varepsilon>0$ there is $\delta>0$ such that the supremum over $[0,1]$ of $|u(t,x)-u_0(x)|$ is less than $\varepsilon$ whenever $0<t<\delta$.
--
--   The bundle defines the density-only difference energy of two density profiles $u,U$ by $$E_u(t)=\int_0^1\bigl(u(t,x)-U(t,x)\bigr)^2\,dx.$$ It involves only the density difference, so no time derivative of the concentration difference enters.
--
--   The bundle then defines four structures, each attached to a time $T$ and to two positive classical solutions $(u,v)$ and $(U,V)$ on $(0,T)$. The first is the overlap certificate, which consists of four conditions. They are $E_u(t)\ge0$ for $0<t<T$, the existence of $K\ge0$ with $$E_u(t)\le E_u(s)\,e^{K(t-s)}\quad\text{for all }0<s\le t<T,$$ the vanishing of the initial energy, meaning that for every $\varepsilon>0$ there is $\delta>0$ with $E_u(s)<\varepsilon$ whenever $0<s<\min(\delta,T)$, and the implication that $E_u(t)=0$ for some $0<t<T$ forces $u(t,x)=U(t,x)$ and $v(t,x)=V(t,x)$ for all $x\in[0,1]$. The second is the difference energy criterion. It consists of a function $E'$ and a constant $K\ge0$ such that $E_u$ is continuous on $[s,t]$ whenever $0<s\le t<T$, such that for every $0<\tau<T$ the energy $E_u$ has right derivative $E'(\tau)$ at $\tau$ with $E'(\tau)\le K\,E_u(\tau)$, and such that the initial vanishing and the zero-energy implication above hold.
--
--   The third structure is the criterion builder for $p$. It assigns to every positive initial datum $u_0$, all $T_1,T_2$ and every pair of positive classical solutions $(u_1,v_1)$ on $(0,T_1)$ and $(u_2,v_2)$ on $(0,T_2)$ having initial trace $u_0$ a difference energy criterion on $(0,\min\{T_1,T_2\})$ for the pair. The fourth structure, the joint time regularity requirement for $p$, has exactly the same content as the criterion builder. Finally, a criterion builder is obtained from a joint time regularity requirement by applying the requirement to the same data.
--
--   The one auxiliary lemma states that $E_u(t)\ge0$ for all profiles $u,U$ and every real $t$, since the integrand is a square.
--
--   The bundle isolates conditions under which the difference of two solutions with a common initial trace is controlled by the density energy alone. These are a growth bound or a differential inequality $E_u'\le K E_u$ together with vanishing initial energy, and a zero-energy implication that recovers the concentration from the density through the static second equation. In this way no time derivative of the concentration difference is required.
-- source:
--   Chemotaxis/Paper2/IntervalDomainL2UEnergy.lean, lines 63-413, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- **The `u`-only L² difference energy** `E_u(t) = ∫₀¹ (u−U)²`.

This is the standard parabolic–elliptic uniqueness energy: it bundles ONLY the
parabolic `u`-difference, so its time derivative substitutes the `u`-PDE alone
and never asks for a `v−V` time derivative. -/
def intervalDomainClassicalL2DifferenceEnergyU
    (u U : ℝ → intervalDomain.Point → ℝ) (t : ℝ) : ℝ :=
  intervalDomain.integral fun x => (u t x - U t x) ^ 2
/-- The `u`-only L² difference energy is nonnegative (integral of a square). -/
theorem intervalDomainClassicalL2DifferenceEnergyU_nonneg
    (u U : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    0 ≤ intervalDomainClassicalL2DifferenceEnergyU u U t := by
  unfold intervalDomainClassicalL2DifferenceEnergyU
  change 0 ≤ intervalDomainIntegral (fun x => (u t x - U t x) ^ 2)
  unfold intervalDomainIntegral
  apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  intro x _hx
  unfold intervalDomainLift
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · simp only [hx, dif_pos]; positivity
  · simp only [hx, dif_neg, not_false_iff, le_refl]
/-- **`u`-only L²-energy overlap-uniqueness certificate.**

Mirrors `IntervalDomainClassicalOverlapL2EnergyCertificate` but with the
PARABOLIC `u`-only energy.  The four standard fields:

* `l2u_energy_nonneg`               — `E_u ≥ 0` (proved automatically below);
* `l2u_gronwall_from_positive_times`— the positive-time Grönwall bound for `E_u`;
* `l2u_initial_error_vanishes`      — the positive-time initial `E_u` error → 0;
* `l2u_zero_controls_pointwise`     — `E_u t = 0` forces `u = U` AND, via elliptic
  uniqueness from `u = U`, also `v = V`.

The `v = V` conclusion is built INTO `l2u_zero_controls_pointwise` precisely so
that the certificate never differentiates `v−V` in time: the `v`-equality comes
from the STATIC elliptic relation, not from any parabolic flow of `v`. -/
structure IntervalDomainClassicalOverlapL2UEnergyCertificate
    (p : CM2Params) (T : ℝ)
    (u v U V : ℝ → intervalDomain.Point → ℝ) where
  left_solution : IsPaper2ClassicalSolution intervalDomain p T u v
  right_solution : IsPaper2ClassicalSolution intervalDomain p T U V
  l2u_energy_nonneg :
    ∀ t, 0 < t → t < T →
      0 ≤ intervalDomainClassicalL2DifferenceEnergyU u U t
  l2u_gronwall_from_positive_times :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ s t, 0 < s → s ≤ t → t < T →
        intervalDomainClassicalL2DifferenceEnergyU u U t ≤
          intervalDomainClassicalL2DifferenceEnergyU u U s *
            Real.exp (K * (t - s))
  l2u_initial_error_vanishes :
    ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ → s < T →
      intervalDomainClassicalL2DifferenceEnergyU u U s < ε
  l2u_zero_controls_pointwise :
    ∀ t, 0 < t → t < T →
      intervalDomainClassicalL2DifferenceEnergyU u U t = 0 →
        ∀ x : intervalDomain.Point, u t x = U t x ∧ v t x = V t x
/-- **The `u`-only analytic frontier** (mirror of
`IntervalDomainL2DifferenceEnergyFrontier`).

The four standard fields for the PARABOLIC `u`-energy `E_u(t) = ∫₀¹ (u−U)²`:
`cont` (continuity on subintervals), `diffIneq` (`E_u' ≤ K·E_u`, the parabolic
differential inequality — NO `v` time derivative), `initial_vanishes`, and
`zero_pointwise` (concluding `u = U` AND `v = V`). -/
structure IntervalDomainL2UDifferenceEnergyCriterion
    (p : CM2Params) (T : ℝ)
    (u v U V : ℝ → intervalDomain.Point → ℝ) where
  Eprime : ℝ → ℝ
  K : ℝ
  K_nonneg : 0 ≤ K
  cont :
    ∀ s t, 0 < s → s ≤ t → t < T →
      ContinuousOn
        (intervalDomainClassicalL2DifferenceEnergyU u U) (Set.Icc s t)
  diffIneq :
    ∀ τ, 0 < τ → τ < T →
      HasDerivWithinAt
        (intervalDomainClassicalL2DifferenceEnergyU u U) (Eprime τ)
        (Set.Ici τ) τ ∧
      Eprime τ ≤ K * intervalDomainClassicalL2DifferenceEnergyU u U τ
  initial_vanishes :
    ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ → s < T →
      intervalDomainClassicalL2DifferenceEnergyU u U s < ε
  zero_pointwise :
    ∀ t, 0 < t → t < T →
      intervalDomainClassicalL2DifferenceEnergyU u U t = 0 →
        ∀ x : intervalDomain.Point, u t x = U t x ∧ v t x = V t x
/-- A per-pair `u`-only frontier builder: for any two interval classical
solutions with the same initial `u`-trace, produce the `u`-only difference
energy frontier.  This is the single remaining genuinely-upstream PDE obligation
of the standard parabolic–elliptic uniqueness method. -/
structure IntervalDomainL2UDifferenceEnergyCriterionBuilder
    (p : CM2Params) where
  criterion :
    ∀ {u₀ : intervalDomain.Point → ℝ},
      PositiveInitialDatum intervalDomain u₀ →
      ∀ {T₁ T₂ : ℝ}
        {u₁ v₁ u₂ v₂ : ℝ → intervalDomain.Point → ℝ},
        IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁ →
        IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂ →
        InitialTrace intervalDomain u₀ u₁ →
        InitialTrace intervalDomain u₀ u₂ →
          IntervalDomainL2UDifferenceEnergyCriterion
              p (min T₁ T₂) u₁ v₁ u₂ v₂
/-- **The single named `u`-only joint-time obligation** (replaces the joint
`IntervalDomainL2JointTimeRegularity`).

It packages exactly the analytic content of the PARABOLIC `u`-only differential
inequality `E_u' ≤ K·E_u` (time-Leibniz of `∫(u−U)²` + Neumann IBP dissipation +
chemotaxis/reaction Lipschitz absorption) together with the STATIC elliptic
control of `v−V` by `u−U` (resolver Lipschitz) used by `zero_pointwise`.  It is
STRICTLY WEAKER than the joint obligation because it does NOT require any time
derivative of `v−V`. -/
structure IntervalDomainL2UJointTimeRegularity
    (p : CM2Params) where
  criterion :
    ∀ {u₀ : intervalDomain.Point → ℝ},
      PositiveInitialDatum intervalDomain u₀ →
      ∀ {T₁ T₂ : ℝ}
        {u₁ v₁ u₂ v₂ : ℝ → intervalDomain.Point → ℝ},
        IsPaper2ClassicalSolution intervalDomain p T₁ u₁ v₁ →
        IsPaper2ClassicalSolution intervalDomain p T₂ u₂ v₂ →
        InitialTrace intervalDomain u₀ u₁ →
        InitialTrace intervalDomain u₀ u₂ →
          IntervalDomainL2UDifferenceEnergyCriterion
              p (min T₁ T₂) u₁ v₁ u₂ v₂
/-- **Builder from the named `u`-only obligation.** -/
def intervalDomainL2UDifferenceEnergyCriterionBuilder_of_uJointTimeRegularity
    {p : CM2Params}
    (hjoint : IntervalDomainL2UJointTimeRegularity p) :
    IntervalDomainL2UDifferenceEnergyCriterionBuilder p where
  criterion := fun {_u₀} hu₀ {_T₁} {_T₂} {_u₁} {_v₁} {_u₂} {_v₂}
      hsol₁ hsol₂ htr₁ htr₂ =>
    hjoint.criterion hu₀ hsol₁ hsol₂ htr₁ htr₂
end
end Chemotaxis.Paper2
end


