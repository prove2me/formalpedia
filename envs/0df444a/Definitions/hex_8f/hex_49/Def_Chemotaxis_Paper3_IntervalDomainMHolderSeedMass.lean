-- Prove2me | Definitions.hex_8f.hex_49.Def_Chemotaxis_Paper3_IntervalDomainMHolderSeedMass
-- name    : Chemotaxis_Paper3_IntervalDomainMHolderSeedMass
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:42.851889+00:00
-- url     : https://prove2.me/theorems/8f49d971-29c5-56f7-ac80-2d1f14205d27
-- title:
--   Square-root seed mass from a one-half Hölder bound
-- statement:
--   For real parameters $\eta$ and $G$, define
--   $$
--   S(\eta,G)=\frac{\sqrt{\eta/2}}{2}\min\left\{\frac12,\left(\frac{\eta}{2(G+1)}\right)^2\right\}.
--   $$
--
--   The constant is used as a lower bound for the seed mass of the square-root density. The minimum caps the spatial scale associated with the one-half Hölder bound.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMHolderSeedMass.lean, lines 23-25, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
def holderHalfSqrtSeedMassLower (eta G : ℝ) : ℝ :=
  (Real.sqrt (eta / 2) / 2) *
    min (1 / 2 : ℝ) ((eta / (2 * (G + 1))) ^ 2)
end Chemotaxis.Paper3
end
end


