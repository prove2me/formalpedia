-- Prove2me | Definitions.hex_f0.hex_e9.Def_Chemotaxis_Paper1_NegativeRawWaveDerivativeConsequences
-- name    : Chemotaxis_Paper1_NegativeRawWaveDerivativeConsequences
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:26.154239+00:00
-- url     : https://prove2.me/theorems/f0e91b5a-d348-5542-b2a5-e0e83ceea882
-- title:
--   Right-tail endpoint for the negative-sensitivity lower barrier
-- statement:
--   For chemotaxis parameters $p$ with exponents $\alpha$ and $m$ and for a real wave speed $c$, define the endpoint in terms of the wave decay rate $\kappa(c)$.
--   $$
--   \beta_-(p,c)=\min\left\{(1+\alpha)\kappa(c),\,m\kappa(c)+\tfrac12,\,1\right\}.
--   $$
--
--   This endpoint is the exponent used in the raw lower barrier for the negative-sensitivity branch.
-- source:
--   Chemotaxis/Paper1/NegativeRawWaveDerivativeConsequences.lean, lines 23-25, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
namespace Chemotaxis.Paper1
noncomputable section
/-- The sharp branch endpoint, used as the raw lower-barrier exponent. -/
def negativeBranchTailCap (p : CMParams) (c : ℝ) : ℝ :=
  min ((1 + p.α) * kappa c) (min (p.m * kappa c + 1 / 2) 1)
end
end Chemotaxis.Paper1
end


