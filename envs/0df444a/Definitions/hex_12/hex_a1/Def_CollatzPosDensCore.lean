-- Prove2me | Definitions.hex_12.hex_a1.Def_CollatzPosDensCore
-- name    : CollatzPosDensCore
-- status  : Definition
-- author  : @LG
-- created : 2026-12-05T20:39:34.4906+00:00
-- url     : https://prove2.me/theorems/12a1976e-764e-57df-9686-53daa1952a72
-- title:
--   Collatz map, reach predicate, and density constant $c$
-- statement:
--   Three basic objects, verbatim from the challenge file.
--
--   - The **Collatz map** $C : \mathbb{N} \to \mathbb{N}$ is total and given by $C(n) = n/2$ if $n$ is even and $C(n) = 3n+1$ if $n$ is odd (so $C(0) = 0$).
--   - For a self-map $f$ of a type, the predicate $\operatorname{ReachWithin}(f, \text{target}, n, \text{steps})$ holds iff there exists $r \le \text{steps}$ with the $r$-fold iterate $f^{[r]}(n) = \text{target}$.
--   - The **density constant** $c = 2^{-2^{2^{163}}}$, as an exact rational ($\lfloor cN \rfloor$ is the guaranteed count in the mission's theorems).
-- source:
--   K. Lau, Explicit positive lower density for the Collatz Conjecture, Hexagon preprint hexagon:2610.00249v2, 2026, https://hexagonmath.org/2610.00249 - formalized in Challenge/Basic.lean of https://github.com/AxiomMath/CollatzPositiveDensity

import Mathlib

namespace CollatzPosDens

/-- The Collatz map: `n ↦ n / 2` for even `n`, and `n ↦ 3n + 1` for odd `n`. -/
def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The orbit of `f` starting from `n` reaches `target` within `steps` steps. -/
@[reducible]
def ReachWithin {α : Type*} (f : α → α) (target n : α) (steps : ℕ) : Prop :=
  ∃ r ≤ steps, f^[r] n = target

/-- The density constant `c = 1 / 2^2^2^163`. -/
def collatzDensity : ℚ :=
  1 / 2 ^ 2 ^ 2 ^ 163

end CollatzPosDens


