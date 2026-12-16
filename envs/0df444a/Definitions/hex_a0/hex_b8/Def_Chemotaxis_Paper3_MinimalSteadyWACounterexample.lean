-- Prove2me | Definitions.hex_a0.hex_b8.Def_Chemotaxis_Paper3_MinimalSteadyWACounterexample
-- name    : Chemotaxis_Paper3_MinimalSteadyWACounterexample
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:45.62581+00:00
-- url     : https://prove2.me/theorems/a0b89698-316d-518f-b2f6-5da2dadecbc8
-- title:
--   Positive Neumann steady states and pointwise attraction at unit mass
-- statement:
--   The fixed system on $[0,1]$ has sensitivity $\chi$, cubic mobility, and $\beta=\gamma=\mu=\nu=u_*=1$. The definitions introduce positive $C^2$ Neumann steady profiles, their time independent extensions, and bounded positive classical orbits with population mass one. The mass constraint is separate from the definition of a positive steady state. For the orbits, time is represented on $\mathbb R$, and both fields are $C^1$ in time at every real spatial coordinate. The orbits obey the fully parabolic system on the interval:
--   $$
--   \begin{aligned}
--   U_t&=U_{xx}-\chi\,\partial_x\!\left(\frac{U^3V_x}{1+V}\right), \\
--   V_t&=V_{xx}-V+U, \\
--   U_x(t,0)&=U_x(t,1)=V_x(t,0)=V_x(t,1)=0.
--   \end{aligned}
--   $$
--   The steady equations replace $U_t$ and $V_t$ by zero, so a steady profile satisfies $0=V_{xx}-V+U$. The parabolic-elliptic orbit class, with $0=V_{xx}-V+U$ at every time, is defined in a separate bundle. The attraction property requires that for every orbit in the specified class and then for every $x\in\mathbb R$, both $U(t,x)$ and $V(t,x)$ tend to $1$ as $t\to+\infty$.
--
--   The definitions identify the stationary and evolving objects and specify the exact pointwise convergence property at the constant equilibrium $(1,1)$. They do not assert that this property holds or fails.
-- source:
--   Chemotaxis/Paper3/MinimalSteadyWACounterexample.lean, lines 27-236, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Filter Set Topology
/-- A positive classical Neumann steady state of the fixed minimal system

`0 = uₓₓ - χ ∂ₓ(u³ vₓ / (1 + v))`,
`0 = vₓₓ - v + u`.

Thus the parameters are exactly
`m = 3`, `β = γ = μ = ν = uStar = 1`, with the mass constraint stated
separately. -/
structure PositiveNeumannMinimalSteadyM3
    (χ : ℝ) (u v : ℝ → ℝ) : Prop where
  population_contDiff_two : ContDiff ℝ 2 u
  signal_contDiff_two : ContDiff ℝ 2 v
  population_pos : ∀ x : ℝ, 0 < u x
  signal_pos : ∀ x : ℝ, 0 < v x
  population_neumann_zero : deriv u 0 = 0
  population_neumann_one : deriv u 1 = 0
  signal_neumann_zero : deriv v 0 = 0
  signal_neumann_one : deriv v 1 = 0
  population_equation : ∀ x : ℝ,
    deriv (deriv u) x -
      χ *
        deriv
          (fun y =>
            u y ^ 3 * deriv v y / (1 + v y)) x = 0
  signal_equation : ∀ x : ℝ,
    deriv (deriv v) x - v x + u x = 0
def stationaryPopulationOrbit (u : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun _ => u
def stationarySignalOrbit (v : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun _ => v
/-- A bounded positive mass-one classical orbit of the fixed parabolic-
elliptic system.  Time is represented on `ℝ`; global attraction is tested at
`atTop`. -/
structure BoundedMassOneMinimalOrbitM3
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
    deriv (fun s => V s x) t =
      deriv (deriv (V t)) x - V t x + U t x
  population_mass : ∀ t : ℝ,
    (∫ x in (0 : ℝ)..1, U t x) = 1
  population_bounded : ∃ C : ℝ, ∀ t x : ℝ, |U t x| ≤ C
  signal_bounded : ∃ C : ℝ, ∀ t x : ℝ, |V t x| ≤ C
/-- Pointwise global attraction of every bounded positive mass-one classical
orbit to the minimal constant equilibrium `(1, 1)`. -/
def MinimalEquilibriumGloballyAttractsBoundedMassOneOrbitsM3
    (χ : ℝ) : Prop :=
  ∀ U V : ℝ → ℝ → ℝ,
    BoundedMassOneMinimalOrbitM3 χ U V →
      ∀ x : ℝ,
        Tendsto (fun t => U t x) atTop (𝓝 1) ∧
          Tendsto (fun t => V t x) atTop (𝓝 1)
end Chemotaxis.M3Counterexample
end
end


