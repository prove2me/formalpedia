-- Prove2me | Definitions.hex_3c.hex_41.Def_Chemotaxis_Paper1_WholeLineChiPosDecayFloorNatural
-- name    : Chemotaxis_Paper1_WholeLineChiPosDecayFloorNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:29.644132+00:00
-- url     : https://prove2.me/theorems/3c410ad5-ad45-5697-ac7a-5a70399dd7f6
-- title:
--   Exponential scalar lower barrier
-- statement:
--   The scalar floor $F$ and the rate $\lambda_G$ associated with the resolver ceiling $G^\gamma$ are defined by
--   $$
--   F(C,\lambda,t)=Ce^{-\lambda t},\qquad \lambda_G=\chi G^{m-1}G^\gamma+G^\alpha+1.
--   $$
--
--   The floor supplies a time-dependent scalar lower barrier, and $\lambda_G$ is the decay rate adapted to the stated resolver ceiling.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosDecayFloorNatural.lean, lines 21-28, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Exponentially decaying scalar floor. -/
def chiPosDecayFloor (C lam t : ℝ) : ℝ :=
  C * Real.exp (-lam * t)
/-- A deliberately generous decay rate valid under the resolver ceiling
`G ^ γ`. -/
def chiPosDecayFloorRate (p : CMParams) (G : ℝ) : ℝ :=
  p.χ * G ^ (p.m - 1) * G ^ p.γ + G ^ p.α + 1
end Chemotaxis.Paper1
end
end


