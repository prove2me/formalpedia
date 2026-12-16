-- Prove2me | Definitions.hex_7d.hex_d8.Def_Chemotaxis_Paper3_IntervalDomainMPositiveStripSquareHeat
-- name    : Chemotaxis_Paper3_IntervalDomainMPositiveStripSquareHeat
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:39.841791+00:00
-- url     : https://prove2.me/theorems/7dd84954-08c8-5209-a16e-bfda375b9155
-- title:
--   Squared-Heat Barrier Discount
-- statement:
--   Let $D(M)$ and $R(M)$ denote the drift and reaction bounds for the general-power equation at the prescribed bound parameter $M$. The discount is
--   $$
--   \Lambda(M)=\frac{D(M)^2}{2}+R(M).
--   $$
--
--   This discount is used in the squared-heat subsolution to account for the drift and reaction contributions.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMPositiveStripSquareHeat.lean, lines 18-22, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c3.hex_22.Def_Chemotaxis_Paper3_IntervalDomainMLinearCoefficientConstruction
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
/-- The discount required by the squared-heat subsolution for the explicit
faithful general-power drift and reaction bounds. -/
def intervalDomainMLinearBarrierDiscount (p : CM2Params) (M : ℝ) : ℝ :=
  intervalDomainMLinearDriftBound p M ^ 2 / 2 +
    intervalDomainMLinearReactionBound p M
end Chemotaxis.Paper3
end
end


