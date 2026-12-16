-- Prove2me | Definitions.hex_c3.hex_22.Def_Chemotaxis_Paper3_IntervalDomainMLinearCoefficientConstruction
-- name    : Chemotaxis_Paper3_IntervalDomainMLinearCoefficientConstruction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:16.722485+00:00
-- url     : https://prove2.me/theorems/c322d4f9-210d-51e0-8de4-cc79b19ad819
-- title:
--   Bounds for the linear drift and reaction coefficients
-- statement:
--   For a real parameter $M$, set $Q=2\nu M^\gamma$ and define the drift and reaction bounds by
--   $$
--   \begin{aligned}
--   B_{\mathrm d}(M)&=|\chi_0|mM^{m-1}Q,\\
--   B_{\mathrm r}(M)&=a+bM^\alpha+|\chi_0|M^{m-1}\bigl(Q+\beta Q^2\bigr).
--   \end{aligned}
--   $$
--
--   These constants provide separate bounds for the first-order and zeroth-order coefficients in the expanded chemotaxis equation.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMLinearCoefficientConstruction.lean, lines 17-23, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
def intervalDomainMLinearDriftBound (p : CM2Params) (M : ℝ) : ℝ :=
  |p.χ₀| * p.m * M ^ (p.m - 1) * (2 * (p.ν * M ^ p.γ))
def intervalDomainMLinearReactionBound (p : CM2Params) (M : ℝ) : ℝ :=
  let Q := 2 * (p.ν * M ^ p.γ)
  p.a + p.b * M ^ p.α +
    |p.χ₀| * M ^ (p.m - 1) * (Q + p.β * Q ^ 2)
end Chemotaxis.Paper3
end
end


