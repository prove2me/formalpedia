-- Prove2me | Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot
-- name    : AHU_FFT_PrincipalRoot
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:35.616381+00:00
-- url     : https://prove2.me/theorems/17bd6aa0-f047-5d1e-85a5-06d65dcbd716
-- title:
--   Principal nth root of unity in a commutative ring (§7.1, p. 252)
-- statement:
--   Let $(R,+,\cdot,0,1)$ be a commutative ring. An element $\omega\in R$ is a **principal $n$th root of unity** if (1) $\omega\ne1$, (2) $\omega^n=1$, and (3) $\sum_{j=0}^{n-1}\omega^{jp}=0$ for $1\le p<n$.
--
--   **Formalization Note** This is the book's three-condition definition, not Mathlib's `IsPrimitiveRoot`; over rings with zero divisors (such as $\mathbb Z/m\mathbb Z$, used in Theorem 7.5) the two differ. For $n\le1$ no element qualifies ($n=1$ contradicts (1)–(2); $n=0$ is excluded wherever $n$ must also be invertible).
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §7.1, p. 252

import Mathlib

/-!
Principal `n`th roots of unity in a commutative ring — Aho, Hopcroft & Ullman, *The Design and
Analysis of Computer Algorithms* (1974), §7.1, p. 252.

The book works over an arbitrary commutative ring `(R, +, ·, 0, 1)` and calls `ω ∈ R` a
*principal `n`th root of unity* if
1. `ω ≠ 1`,
2. `ωⁿ = 1`, and
3. `∑_{j=0}^{n-1} ω^{jp} = 0` for `1 ≤ p < n`.

This is the book's three-condition definition, not Mathlib's `IsPrimitiveRoot`: over rings with
zero divisors (such as `ℤ/mℤ`, used in §7.3) the two notions differ.
-/

namespace AHU.FFT

/-- `ω` is a principal `n`th root of unity in the commutative ring `R` (p. 252):
`ω ≠ 1`, `ωⁿ = 1` and `∑_{j=0}^{n-1} ω^{jp} = 0` for every `p` with `1 ≤ p < n`. -/
def IsPrincipalRoot {R : Type*} [CommRing R] (ω : R) (n : ℕ) : Prop :=
  ω ≠ 1 ∧ ω ^ n = 1 ∧ ∀ p : ℕ, 1 ≤ p → p < n → ∑ j ∈ Finset.range n, ω ^ (j * p) = 0

end AHU.FFT


