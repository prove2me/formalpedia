-- Prove2me | Definitions.hex_2d.hex_c1.Def_Chemotaxis_Paper3_IntervalDomainResolverMassGap
-- name    : Chemotaxis_Paper3_IntervalDomainResolverMassGap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:51.863031+00:00
-- url     : https://prove2.me/theorems/2dc1a67e-0390-5f26-8372-2a1d55124b9a
-- title:
--   Positive Resolvent Mass Gap on the Unit Interval
-- statement:
--   For signal decay rate $\mu$ and unit-window heat kernel floor $h_1$, define the mass coefficient
--   $$
--   c_\mu=\frac{e^{-\mu}h_1}{\mu}.
--   $$
--   The accompanying auxiliary result states that $c_\mu>0$ for the admissible model parameters.
--
--   This positive coefficient multiplies the source mass in the quantitative lower estimate for the Neumann resolvent on the unit interval.
-- source:
--   Chemotaxis/Paper3/IntervalDomainResolverMassGap.lean, lines 37-44, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Definitions.hex_40.hex_53.Def_Chemotaxis_Paper3_IntervalDomainUniformHeatKernelFloor
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
/-- The quantitative resolver coefficient multiplying the source mass. -/
def unitIntervalResolverMassGapConstant (p : CM2Params) : ℝ :=
  Real.exp (-p.μ) * unitWindowHeatKernelFloor / p.μ
theorem unitIntervalResolverMassGapConstant_pos (p : CM2Params) :
    0 < unitIntervalResolverMassGapConstant p := by
  unfold unitIntervalResolverMassGapConstant
  exact div_pos (mul_pos (Real.exp_pos _) unitWindowHeatKernelFloor_pos) p.hμ
end Chemotaxis.Paper3
end
end


