-- Prove2me | Definitions.hex_15.hex_3b.Def_Chemotaxis_Paper3_IntervalDomainMMinimalChiNonposConvergence
-- name    : Chemotaxis_Paper3_IntervalDomainMMinimalChiNonposConvergence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:09.720624+00:00
-- url     : https://prove2.me/theorems/153bf28b-f349-57cc-9bb0-4d7cbd605881
-- title:
--   Maximum dissipation for nonpositive sensitivity
-- statement:
--   Write $G_v(u_*,d)$ for the signal gap constant associated with the reference density $u_*$ and the excess $d$. With $B$ denoting the density bound, define
--   $$
--   D=(-\chi_0)(u_*+d)^m\left(1+\frac{\nu B^\gamma}{\mu}\right)^{-\beta}\mu G_v(u_*,d).
--   $$
--
--   For nonpositive chemotactic sensitivity, this constant quantifies dissipation at the spatial maximum of a mass-constrained orbit. The signal gap is weighted by the $m$-th power of the density level rather than by the density level itself.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMMinimalChiNonposConvergence.lean, lines 152-160, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_55.hex_af.Def_Chemotaxis_Paper3_IntervalDomainSolutionPowerResolverGap
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.Paper2
noncomputable section
/-- General-`m` dissipation constant at the spatial maximum of a
mass-constrained orbit. Uses `u^m` instead of `u` in front of
the signal gap term. -/
def intervalDomainMMinimalMaxDissipationConstant
    (p : CM2Params) (uStar d B : ℝ) : ℝ :=
  (-p.χ₀) *
    ((uStar + d) ^ p.m *
      (1 + p.ν * B ^ p.γ / p.μ) ^ (-p.β) *
      (p.μ * intervalDomainSignalGapConstant p uStar d))
end
end Chemotaxis.Paper3
end


