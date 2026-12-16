-- Prove2me | Definitions.hex_55.hex_af.Def_Chemotaxis_Paper3_IntervalDomainSolutionPowerResolverGap
-- name    : Chemotaxis_Paper3_IntervalDomainSolutionPowerResolverGap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:43.309943+00:00
-- url     : https://prove2.me/theorems/55afc4c2-6aa7-5b2f-bf2b-b2f95e040a3e
-- title:
--   Uniform pointwise signal-gap constant
-- statement:
--   This definition introduces a pointwise signal-gap constant on the unit interval by multiplying the mass-gap factor $\kappa_{\mathrm N}$ of the positive Neumann resolver kernel by the mass-gap constant $G_m(u_*,d)$ for the power source, with reference density $u_*$ and gap parameter $d$.
--   $$
--   G_{\mathrm{sig}}=\kappa_{\mathrm N}G_m(u_*,d).
--   $$
--
--   Its role is to quantify the uniform pointwise signal gap associated with the power-source mass gap under the positive Neumann resolver.
-- source:
--   Chemotaxis/Paper3/IntervalDomainSolutionPowerResolverGap.lean, lines 139-144, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_92.hex_53.Def_Chemotaxis_Paper3_IntervalDomainPowerSourceMassGap
import Definitions.hex_2d.hex_c1.Def_Chemotaxis_Paper3_IntervalDomainResolverMassGap
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
/-- Uniform pointwise signal-gap constant obtained from the power-source mass
gap and the positive Neumann resolver kernel. -/
def intervalDomainSignalGapConstant
    (p : CM2Params) (uStar d : ℝ) : ℝ :=
  unitIntervalResolverMassGapConstant p *
    intervalPowerSourceGapConstant p uStar d
end Chemotaxis.Paper3
end
end


