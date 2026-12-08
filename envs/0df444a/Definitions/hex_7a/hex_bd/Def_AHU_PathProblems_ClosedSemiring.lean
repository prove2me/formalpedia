-- Prove2me | Definitions.hex_7a.hex_bd.Def_AHU_PathProblems_ClosedSemiring
-- name    : AHU_PathProblems_ClosedSemiring
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:34.102533+00:00
-- url     : https://prove2.me/theorems/7abd6d1b-a4f6-5499-9db2-25361f53f13a
-- title:
--   Closed semirings: countable sums, properties 1–5, and the closure $a^*=\sum_{i\ge0}a^i$
-- statement:
--   A **closed semiring** is a system $(S,+,\cdot,0,1)$ satisfying:
--
--   1. $(S,+,0)$ and $(S,\cdot,1)$ are monoids, and $0$ is an annihilator: $a\cdot0=0\cdot a=0$;
--   2. $+$ is commutative and idempotent ($a+a=a$);
--   3. $\cdot$ distributes over $+$ on both sides;
--   4. every countable sequence $a_1,a_2,\dots$ has a unique sum $a_1+a_2+\cdots$, and associativity, commutativity and idempotence apply to infinite as well as finite sums;
--   5. $\cdot$ distributes over countably infinite sums as well as finite ones.
--
--   In Lean, properties 1–3 (without idempotence) are a `Semiring S`. The countable sum is an operation `csum` sending a family $f:\iota\to S$ over a countable index type $\iota$ to $\sum_{i\in\iota}f(i)$. `IsClosedSemiring S` asks for:
--   * idempotence of $+$;
--   * finite sums: over a finite index type `csum` is the finite sum (the empty sum is $0$);
--   * commutativity and idempotence: reindexing along a surjection $g:\iota\to\kappa$ does not change the sum, $\sum_i f(g(i))=\sum_k f(k)$;
--   * associativity: a sum over $\Sigma_{j\in J}K_j$ ($J$ and every $K_j$ countable) is $\sum_j\sum_{k\in K_j}f(j,k)$;
--   * property 5: $a\cdot\sum_if_i=\sum_ia\cdot f_i$ and $(\sum_if_i)\cdot a=\sum_if_i\cdot a$.
--
--   The **closure** of $a$ is $a^*=\sum_{i=0}^\infty a^i$, with $a^0=1$, $a^i=a\cdot a^{i-1}$.
--
--   **Formalization Note** Index types live in `Type` (universe 0), and $S$ in any universe. Because $+$ is idempotent, `csum` is the least upper bound for the order $a\le b\iff a+b=b$, so a closed semiring has only one countable sum.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §5.6, pp. 195–197 (definition of closed semiring and of a*)

import Mathlib

namespace AHU.PathProblems

/-!
# Closed semirings (AHU 1974, §5.6, pp. 195–197)

Aho, Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms* (1974), §5.6,
pp. 195–196 (PDF 204–205): a *closed semiring* is a system `(S, +, ·, 0, 1)` with

1. `(S, +, 0)` and `(S, ·, 1)` monoids, `0` an annihilator (`a · 0 = 0 · a = 0`);
2. `+` commutative and idempotent;
3. `·` distributes over `+` on both sides;
4. every countable sequence `a₁, a₂, …` has a (unique) sum `a₁ + a₂ + ⋯`, and associativity,
   commutativity and idempotence apply to infinite as well as finite sums;
5. `·` distributes over countably infinite sums as well as finite ones.

Properties 1–3 without idempotence are exactly Mathlib's `Semiring` (whose `natCast`/`npow`
fields are determined by `+`, `·`, `0`, `1`). The countable sum of property 4 is the operation
`CountableSum.csum`, indexed by an arbitrary countable type, and `IsClosedSemiring` collects
idempotence of `+` and properties 4–5:

* `csum_fintype`: a sum over a finite index type is the finite sum (finite sums, and the empty
  sum is `0`, p. 197);
* `csum_comp_surjective`: reindexing along a surjection does not change the sum (commutativity:
  bijections; idempotence: repeated terms, e.g. `a + a + a + ⋯ = a`);
* `csum_sigma`: a sum may be computed by first summing countably many countable blocks
  (associativity);
* `mul_csum`, `csum_mul`: property 5, on both sides.

`cstar a = Σ_{i ≥ 0} aⁱ` is the closure `a*` (p. 197), with `a⁰ = 1`, `aⁱ = a · aⁱ⁻¹`.
-/

universe u

/-- A countable-sum operation on `S`: `csum f` is the sum of the countable family `f`
(property 4, p. 196). -/
class CountableSum (S : Type u) where
  /-- The sum `Σ_{i ∈ ι} f i` of a countable family. -/
  csum : {ι : Type} → [Countable ι] → (ι → S) → S

export CountableSum (csum)

/-- `(S, +, ·, 0, 1)` together with the countable sum `csum` is a **closed semiring**
(AHU, Definition in §5.6, pp. 195–196). `Semiring S` gives properties 1, 3 and the commutativity
in 2; the fields add idempotence (2) and properties 4 and 5. -/
structure IsClosedSemiring (S : Type u) [Semiring S] [CountableSum S] : Prop where
  /-- Property 2: `+` is idempotent, `a + a = a`. -/
  add_idem : ∀ a : S, a + a = a
  /-- Property 4 (finite sums): the sum of a finite family is its finite sum (for the empty
  family, `0`). -/
  csum_fintype : ∀ {ι : Type} [Fintype ι] (f : ι → S), csum f = ∑ i, f i
  /-- Property 4 (commutativity and idempotence of infinite sums): reindexing along a surjection
  leaves the sum unchanged. -/
  csum_comp_surjective : ∀ {ι κ : Type} [Countable ι] [Countable κ] (f : κ → S) (g : ι → κ),
    Function.Surjective g → csum (f ∘ g) = csum f
  /-- Property 4 (associativity of infinite sums): a sum over countably many countable blocks
  is the sum of the block sums. -/
  csum_sigma : ∀ {J : Type} {K : J → Type} [Countable J] [∀ j, Countable (K j)]
    (f : (Σ j, K j) → S), csum f = csum (fun j => csum (fun k => f ⟨j, k⟩))
  /-- Property 5 (left): `a · Σ fᵢ = Σ a · fᵢ`. -/
  mul_csum : ∀ {ι : Type} [Countable ι] (a : S) (f : ι → S), a * csum f = csum (fun i => a * f i)
  /-- Property 5 (right): `(Σ fᵢ) · a = Σ fᵢ · a`. -/
  csum_mul : ∀ {ι : Type} [Countable ι] (f : ι → S) (a : S), csum f * a = csum (fun i => f i * a)

/-- The closure `a* = Σ_{i=0}^∞ aⁱ` (p. 197), where `a⁰ = 1` and `aⁱ = a · aⁱ⁻¹`. -/
def cstar {S : Type u} [Semiring S] [CountableSum S] (a : S) : S :=
  csum (fun i : ℕ => a ^ i)

end AHU.PathProblems


