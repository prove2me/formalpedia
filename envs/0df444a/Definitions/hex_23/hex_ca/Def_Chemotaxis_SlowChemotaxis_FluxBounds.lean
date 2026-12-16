-- Prove2me | Definitions.hex_23.hex_ca.Def_Chemotaxis_SlowChemotaxis_FluxBounds
-- name    : Chemotaxis_SlowChemotaxis_FluxBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:43.343476+00:00
-- url     : https://prove2.me/theorems/23ca8eae-5ad6-5715-b3c4-40afed291293
-- title:
--   Expanded chemotactic flux divergence
-- statement:
--   For real $m,\beta,\mu,\nu,\gamma,U,P,V,Q$, define the scalar expression
--   $$
--   F=mU^{m-1}PQ(1+V)^{-\beta}+U^m(\mu V-\nu U^\gamma)(1+V)^{-\beta}-\beta U^mQ^2(1+V)^{-\beta-1}.
--   $$
--   The arguments $U,P,V,Q$ represent $u,u_x,v,v_x$, respectively.
--
--   The expression represents the spatial derivative of $u^m v_x(1+v)^{-\beta}$ with $v_{xx}$ replaced by $\mu v-\nu u^\gamma$. Its three terms distinguish differentiation of the density factor, the signal gradient, and the sensitivity factor.
-- source:
--   Chemotaxis/SlowChemotaxis/FluxBounds.lean, lines 17-21, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.SlowChemotaxis
/-- The expanded form of `(u^m v_x (1+v)^(-β))_x`. -/
noncomputable def fluxDivergence (m β μ ν γ U Ux V Vx : ℝ) : ℝ :=
  (m * U ^ (m - 1) * Ux) * Vx * (1 + V) ^ (-β) +
    U ^ m * (μ * V - ν * U ^ γ) * (1 + V) ^ (-β) -
    β * U ^ m * Vx ^ 2 * (1 + V) ^ (-β - 1)
end Chemotaxis.SlowChemotaxis
end


