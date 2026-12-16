-- Prove2me | Definitions.hex_92.hex_53.Def_Chemotaxis_Paper3_IntervalDomainPowerSourceMassGap
-- name    : Chemotaxis_Paper3_IntervalDomainPowerSourceMassGap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:20.450074+00:00
-- url     : https://prove2.me/theorems/92533afc-a9d7-5a63-b919-92b2185b7820
-- title:
--   Uniform Power Source Gap
-- statement:
--   For an equilibrium population level $u_*$ and a prescribed excess $d$, define
--   $$
--   G(u_*,d)=\begin{cases}
--   \nu\bigl((u_*+d)^\gamma-u_*^\gamma\bigr)&\text{if }\gamma\le1,\\
--   \nu(u_*+d)^{\gamma-1}d&\text{if }\gamma>1.
--   \end{cases}
--   $$
--
--   This quantity supplies a uniform gap for the power source. It depends on the equilibrium level and the prescribed excess, not on the actual profile maximum.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPowerSourceMassGap.lean, lines 62-69, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
/-- The uniform source-gap constant.  It depends only on the equilibrium mass
and the prescribed excess `d`, not on the actual profile maximum. -/
def intervalPowerSourceGapConstant
    (p : CM2Params) (uStar d : ℝ) : ℝ :=
  if p.γ ≤ 1 then
    p.ν * ((uStar + d) ^ p.γ - uStar ^ p.γ)
  else
    p.ν * ((uStar + d) ^ (p.γ - 1) * d)
end Chemotaxis.Paper3
end
end


