-- Prove2me | Definitions.hex_aa.hex_93.Def_Chemotaxis_Paper1_WholeLineChiPosPlateauPersistence
-- name    : Chemotaxis_Paper1_WholeLineChiPosPlateauPersistence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:30.541108+00:00
-- url     : https://prove2.me/theorems/aa93b7ea-e19a-5f0f-9ee4-0f68b3e9796d
-- title:
--   Plateau height for a scaled chemotactic trap
-- statement:
--   For a parameter $Q$, the constant floor assigned to the scaled positive-sensitivity trap is
--   $$
--   h(Q)=\min\left\{1,\frac{1-\chi Q^\gamma}{2(1-\chi)}\right\}.
--   $$
--
--   This definition specifies the plateau height used in the lower trap. The cutoff at $1$ prevents the assigned height from exceeding the normalized equilibrium.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosPlateauPersistence.lean, lines 25-27, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The admissible constant height in a scaled positive-sensitivity trap. -/
def chiPosTrapPlateauFloor (p : CMParams) (Q : ℝ) : ℝ :=
  min 1 ((1 - p.χ * Q ^ p.γ) / (2 * (1 - p.χ)))
end Chemotaxis.Paper1
end
end


