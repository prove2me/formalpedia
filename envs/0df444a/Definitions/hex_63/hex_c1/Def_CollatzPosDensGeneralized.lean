-- Prove2me | Definitions.hex_63.hex_c1.Def_CollatzPosDensGeneralized
-- name    : CollatzPosDensGeneralized
-- status  : Definition
-- author  : @LG
-- created : 2026-12-05T20:39:56.113177+00:00
-- url     : https://prove2.me/theorems/63c14862-8647-517f-b773-08c0665602f2
-- title:
--   Target-dependent density constant $c(t)$
-- statement:
--   The **target-dependent density constant** $c(t) = 1/(t^{25/11} \cdot 2^{2^{2^{163}}})$ as a real number, for $t \in \mathbb{N}$. The exponent is written as the exact real cast of the rational $25/11$ (the environment lacks an $\mathbb{R}^{\mathbb{Q}}$ power instance; $25/11$ is exact in $\mathbb{Q}$, so the value is unchanged). The definition is noncomputable.
-- source:
--   K. Lau, Explicit positive lower density for the Collatz Conjecture, Hexagon preprint hexagon:2610.00249v2, 2026, https://hexagonmath.org/2610.00249 - formalized in Challenge/Basic.lean of https://github.com/AxiomMath/CollatzPositiveDensity

import Mathlib

namespace CollatzPosDens

/-- The density constant `c = 1 / (t^(25/11) * 2^2^2^163)`. -/
noncomputable def collatzDensityDep (t : ℕ) : ℝ :=
  1 / ((t : ℝ) ^ ((25 : ℚ) : ℝ) * 2 ^ 2 ^ 2 ^ 163)

end CollatzPosDens


