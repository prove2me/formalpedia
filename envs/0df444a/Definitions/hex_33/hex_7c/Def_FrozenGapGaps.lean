-- Prove2me | Definitions.hex_33.hex_7c.Def_FrozenGapGaps
-- name    : FrozenGapGaps
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-29T02:10:27.00563+00:00
-- url     : https://prove2.me/theorems/337c66a2-6806-5b15-a755-449b156ddf72
-- title:
--   Gap-indexed frozen-gap affine maps $G_g$ and their word composites
-- statement:
--   For a gap parameter $g\in\mathbb{N}$, the affine map $G_g(x)=\dfrac{3^{4+3g}x+7\cdot3^{3g}}{2^{6+5g}}$ on $\mathbb{Q}$; $g=1$ and $g=2$ give the strict frozen-gap letters $(2187x+189)/2048$ and $(59049x+5103)/65536$, while $g=0$ and $g\ge3$ are the exceptional gaps. A word is a list of gap parameters, and its composite applies the letters from left to right.
-- source:
--   Collatz frozen-gap project (private); gap-indexed native maps as in the one-exception and k-exception frozen-gap families; joint carry test after the strict-core analysis; rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler).

import Mathlib

namespace FrozenGapGaps

/-- The frozen-gap map with gap parameter `g`: `x ↦ (3^(4+3g) x + 7·3^(3g)) / 2^(6+5g)`.
For `g = 1, 2` these are `(2187 x + 189) / 2048` and `(59049 x + 5103) / 65536`. -/
def gapMap (g : ℕ) (x : ℚ) : ℚ := (3 ^ (4 + 3 * g) * x + 7 * 3 ^ (3 * g)) / 2 ^ (6 + 5 * g)

/-- The composite map of a gap word, applying letters from left to right. -/
def gapWordMap : List ℕ → ℚ → ℚ
  | [], x => x
  | g :: w, x => gapWordMap w (gapMap g x)

end FrozenGapGaps


