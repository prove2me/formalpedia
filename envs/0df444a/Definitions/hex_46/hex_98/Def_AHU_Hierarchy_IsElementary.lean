-- Prove2me | Definitions.hex_46.hex_98.Def_AHU_Hierarchy_IsElementary
-- name    : AHU_Hierarchy_IsElementary
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:22:27.76463+00:00
-- url     : https://prove2.me/theorems/469821ce-bf88-5f20-a798-f8cc4944a98f
-- title:
--   The tower function g(m, n) and elementary functions (§11.4)
-- statement:
--   $g(0,n)=n$ and $g(m,n)=2^{g(m-1,n)}$ for $m>0$, a stack of $m$ 2's with the last 2 raised to the $n$th power. A function $f(n)$ is **elementary** if it is bounded above for all but a finite set of $n$'s by $g(m_0,n)$ for some fixed $m_0$ (p. 419).
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Section 11.4, p. 419

import Mathlib

/-!
The tower function `g(m, n)` and elementary functions — Aho, Hopcroft & Ullman, *The Design and
Analysis of Computer Algorithms* (1974), §11.4, p. 419.

"1. `g(0, n) = n`, 2. `g(m, n) = 2^{g(m−1, n)}` for `m > 0`. … A function `f(n)` is *elementary*
if it is bounded above for all but a finite set of `n`'s by `g(m₀, n)` for some fixed `m₀`."
-/

namespace AHU.Hierarchy

/-- `g(m, n)`: a stack of `m` 2's with the last 2 raised to the `n`th power (p. 419). -/
def g : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ g m n

/-- `f` is elementary (p. 419): for some fixed `m₀`, `f(n) ≤ g(m₀, n)` for all but finitely many
`n`. -/
def IsElementary (f : ℕ → ℕ) : Prop :=
  ∃ m₀ : ℕ, ∀ᶠ n in Filter.atTop, f n ≤ g m₀ n

end AHU.Hierarchy


