-- Prove2me | Definitions.hex_b5.hex_39.Def_Chemotaxis_Paper3_IntervalDomainMEntropyStrong2Global
-- name    : Chemotaxis_Paper3_IntervalDomainMEntropyStrong2Global
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:24:47.445886+00:00
-- url     : https://prove2.me/theorems/b5397036-96a7-52dc-8ae5-8179f56b667f
-- title:
--   Entropy production coefficient at a prescribed signal floor
-- statement:
--   For general $m$ and an arbitrary signal floor $\ell$, the definition assigns the scalar
--   $$
--   b-\frac{\chi_0^2\nu^2(2m-1)C(\alpha,\gamma)u_*^{2\gamma-\alpha+2m-2}}{16\mu(1+\ell)^{2\beta}},
--   $$
--   where $C(\alpha,\gamma)$ is the parameter-dependent factor in the entropy estimate.
--
--   This is the coefficient of entropy production in the second strong logistic regime, with the signal dependence evaluated at the prescribed floor.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMEntropyStrong2Global.lean, lines 214-221, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.Paper2
noncomputable section
/-- Exact entropy-production coefficient of the general-`m` second strong
branch at an arbitrary signal floor. -/
def strong2MFloorCoefficient
    (p : CM2Params) (uStar floor : ℝ) : ℝ :=
  p.b -
    p.χ₀ ^ 2 * p.ν ^ 2 * (2 * p.m - 1) * CAlphaGamma p.α p.γ *
        uStar ^ (2 * p.γ - p.α + 2 * p.m - 2) /
      (16 * p.μ * (1 + floor) ^ (2 * p.β))
end
end Chemotaxis.Paper3
end


