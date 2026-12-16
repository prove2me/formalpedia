-- Prove2me | Definitions.hex_c6.hex_95.Def_Chemotaxis_Paper3_IntervalDomainMLinearCoefficients
-- name    : Chemotaxis_Paper3_IntervalDomainMLinearCoefficients
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:20.919751+00:00
-- url     : https://prove2.me/theorems/c695f2a0-e0de-5dba-8f50-626080cf959d
-- title:
--   Flux factor and linear coefficients on the interval
-- statement:
--   Let $U$ and $V$ be the real-variable representatives of the density and signal profiles on the interval, evaluated at real $t$ and $x$. Define the flux factor $q$, the expression $r$ for its spatial derivative after elliptic substitution, and the drift and reaction coefficients by
--   $$
--   \begin{aligned}
--   q&=V_x(1+V)^{-\beta},\\
--   r&=(\mu V-\nu U^\gamma)(1+V)^{-\beta}-\beta V_x^2(1+V)^{-\beta-1},\\
--   A&=-\chi_0mU^{m-1}q,\\
--   C&=a-bU^\alpha-\chi_0U^{m-1}r.
--   \end{aligned}
--   $$
--
--   The coefficients $A$ and $C$ collect the first-order and zeroth-order terms obtained by expanding the chemotactic divergence $-\chi_0\partial_x(U^m q)$ and including the reaction term. The entire spatial derivative of $q$ enters $C$, leaving no separate contribution linear in the positive part used for comparison.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMLinearCoefficients.lean, lines 15-45, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
/-- The physical resolver factor `vₓ (1+v)⁻ᵝ`. -/
def intervalDomainMFluxFactor
    (p : CM2Params) (v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  deriv (intervalDomainLift (v t)) x *
    (1 + intervalDomainLift (v t) x) ^ (-p.β)
/-- The physical derivative of the resolver factor, with `vₓₓ` replaced by
the elliptic equation. -/
def intervalDomainMFluxFactorDerivPhysical
    (p : CM2Params) (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  (p.μ * intervalDomainLift (v t) x -
      p.ν * intervalDomainLift (u t) x ^ p.γ) *
      (1 + intervalDomainLift (v t) x) ^ (-p.β) -
    p.β * deriv (intervalDomainLift (v t)) x ^ 2 *
      (1 + intervalDomainLift (v t) x) ^ (-p.β - 1)
/-- First-order coefficient obtained by expanding the faithful divergence
`∂ₓ(uᵐ q)`. -/
def intervalDomainMLinearDrift
    (p : CM2Params) (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  -p.χ₀ * p.m * intervalDomainLift (u t) x ^ (p.m - 1) *
    intervalDomainMFluxFactor p v t x
/-- Zeroth-order coefficient in the same expansion.  It contains the complete
`qₓ` contribution, so no term linear in a comparison positive part is left
outside the coefficient. -/
def intervalDomainMLinearReaction
    (p : CM2Params) (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  p.a - p.b * intervalDomainLift (u t) x ^ p.α -
    p.χ₀ * intervalDomainLift (u t) x ^ (p.m - 1) *
      intervalDomainMFluxFactorDerivPhysical p u v t x
end Chemotaxis.Paper3
end
end


