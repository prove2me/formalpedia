-- Prove2me | Definitions.hex_88.hex_93.Def_Chemotaxis_Paper2_IntervalDomainFluxCoeffBound
-- name    : Chemotaxis_Paper2_IntervalDomainFluxCoeffBound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:27.32821+00:00
-- url     : https://prove2.me/theorems/8893497c-186c-5e18-93a3-eb49d8b89335
-- title:
--   Explicit chemotactic flux coefficient
-- statement:
--   For real parameters $\beta$ and $B$, define the coefficient
--   $$
--   K_1(\beta,B)=\beta(2B)^2+2B.
--   $$
--
--   This expression specifies the constant used in the flux-coefficient bound.
-- source:
--   Chemotaxis/Paper2/IntervalDomainFluxCoeffBound.lean, lines 24-25, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- The explicit flux-coefficient constant `K₁(β,B) = β·(2B)² + 2B`. -/
def fluxCoeffConst (β B : ℝ) : ℝ := β * (2 * B) ^ 2 + 2 * B
end Chemotaxis.MinPersistenceAtoms
end
end


