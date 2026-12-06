-- Prove2me | Definitions.hex_dd.hex_6d.Def_CollatzPosDensAccel
-- name    : CollatzPosDensAccel
-- status  : Definition
-- author  : @LG
-- created : 2026-12-05T20:39:44.516224+00:00
-- url     : https://prove2.me/theorems/dd6dd31b-13fe-5c13-980d-879acc1a09dd
-- title:
--   Accelerated Collatz (Syracuse) map
-- statement:
--   The **accelerated Collatz map** (Syracuse map) $S : \mathbb{N} \to \mathbb{N}$ sends $n$ to $(3n+1)/2^{v_2(3n+1)}$, where $v_2(m)$ is the exponent of $2$ in $m$: an odd step and the whole run of halvings that follows it are compressed into one step. It is total on $\mathbb{N}$ ($S(0) = 1$).
-- source:
--   K. Lau, Explicit positive lower density for the Collatz Conjecture, Hexagon preprint hexagon:2610.00249v2, 2026, https://hexagonmath.org/2610.00249 - formalized in Challenge/Basic.lean of https://github.com/AxiomMath/CollatzPositiveDensity

import Mathlib

namespace CollatzPosDens

/-- Accelerated Collatz map, aka Syracuse map. Sends odd `n` to `3n + 1` divided by the highest
power of 2 that divides `3n + 1`. -/
def collatzAccel (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

end CollatzPosDens


