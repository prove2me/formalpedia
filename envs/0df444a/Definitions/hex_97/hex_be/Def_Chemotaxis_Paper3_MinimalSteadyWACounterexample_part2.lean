-- Prove2me | Definitions.hex_97.hex_be.Def_Chemotaxis_Paper3_MinimalSteadyWACounterexample_part2
-- name    : Chemotaxis_Paper3_MinimalSteadyWACounterexample_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T05:54:52.091724+00:00
-- url     : https://prove2.me/theorems/97be881e-a079-58eb-b5e0-5da1f81bf448
-- title:
--   Bounded mass-one orbits of the parabolic-elliptic system and pointwise attraction to the unit equilibrium
-- statement:
--   The fixed parabolic-elliptic system on $[0,1]$ has sensitivity $\chi$, cubic mobility, and $\beta=\gamma=\mu=\nu=u_*=1$. The definitions introduce bounded positive classical orbits with population mass one, and the property that every such orbit converges pointwise to the constant equilibrium $(1,1)$. Time is represented on $\mathbb R$, and both fields are $C^1$ in time at every real spatial coordinate and $C^2$ in space at every real time. For $t\in\mathbb R$ and $x\in\mathbb R$ the equations are
--
--   $$
--   \begin{aligned}
--   U_t&=U_{xx}-\chi\,\partial_x\!\left(\frac{U^3V_x}{1+V}\right), \\
--   0&=V_{xx}-V+U, \\
--   U_x(t,0)&=U_x(t,1)=V_x(t,0)=V_x(t,1)=0,
--   \end{aligned}
--   $$
--
--   and the mass condition is $\int_0^1 U(t,x)\,dx=1$ for every $t$. Both fields are strictly positive and bounded on $\mathbb R\times\mathbb R$. The attraction property requires that for every orbit in this class and then for every $x\in\mathbb R$, both $U(t,x)$ and $V(t,x)$ tend to $1$ as $t\to+\infty$.
--
--   Unlike the fully parabolic system, in which the signal equation is $V_t=V_{xx}-V+U$, the signal here is slaved to the population at every time. The definitions identify the evolving objects and specify the exact pointwise convergence property at the constant equilibrium $(1,1)$. They do not assert that this property holds or fails.
-- source:
--   Chemotaxis/Paper3/MinimalSteadyWACounterexample.lean, lines 314-397, Chemotaxis Lean formalization, commit 5321d0d3534f81b69039a6ee023513f69f93ab43

import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Filter Set Topology
/-- A bounded positive mass-one classical orbit of the fixed parabolic-elliptic
system, whose signal equation is `0 = V_xx - V + U`.  Time is represented on
`ℝ`; global attraction is tested at `atTop`. -/
structure BoundedMassOneMinimalEllipticOrbitM3
    (χ : ℝ) (U V : ℝ → ℝ → ℝ) : Prop where
  population_time_contDiff_one :
    ∀ x : ℝ, ContDiff ℝ 1 (fun t => U t x)
  signal_time_contDiff_one :
    ∀ x : ℝ, ContDiff ℝ 1 (fun t => V t x)
  population_space_contDiff_two :
    ∀ t : ℝ, ContDiff ℝ 2 (U t)
  signal_space_contDiff_two :
    ∀ t : ℝ, ContDiff ℝ 2 (V t)
  population_pos : ∀ t x : ℝ, 0 < U t x
  signal_pos : ∀ t x : ℝ, 0 < V t x
  population_neumann_zero : ∀ t : ℝ, deriv (U t) 0 = 0
  population_neumann_one : ∀ t : ℝ, deriv (U t) 1 = 0
  signal_neumann_zero : ∀ t : ℝ, deriv (V t) 0 = 0
  signal_neumann_one : ∀ t : ℝ, deriv (V t) 1 = 0
  population_equation : ∀ t x : ℝ,
    deriv (fun s => U s x) t =
      deriv (deriv (U t)) x -
        χ *
          deriv
            (fun y =>
              U t y ^ 3 * deriv (V t) y /
                (1 + V t y)) x
  signal_equation : ∀ t x : ℝ,
    0 = deriv (deriv (V t)) x - V t x + U t x
  population_mass : ∀ t : ℝ,
    (∫ x in (0 : ℝ)..1, U t x) = 1
  population_bounded : ∃ C : ℝ, ∀ t x : ℝ, |U t x| ≤ C
  signal_bounded : ∃ C : ℝ, ∀ t x : ℝ, |V t x| ≤ C
/-- Pointwise global attraction of every bounded positive mass-one classical
orbit of the parabolic-elliptic system (`0 = V_xx - V + U`) to the minimal
constant equilibrium `(1, 1)`. -/
def MinimalEquilibriumGloballyAttractsBoundedMassOneEllipticOrbitsM3
    (χ : ℝ) : Prop :=
  ∀ U V : ℝ → ℝ → ℝ,
    BoundedMassOneMinimalEllipticOrbitM3 χ U V →
      ∀ x : ℝ,
        Tendsto (fun t => U t x) atTop (𝓝 1) ∧
          Tendsto (fun t => V t x) atTop (𝓝 1)
end Chemotaxis.M3Counterexample
end
end


