-- Prove2me | Definitions.hex_50.hex_5c.Def_PIT_Identities
-- name    : PIT_Identities
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T10:22:18.116413+00:00
-- url     : https://prove2.me/theorems/505caa29-2d8a-5334-8bf0-dad4a427f7c8
-- title:
--   Polynomial identities and the standard polynomial
-- statement:
--   The raw material of polynomial identity (PI) theory, phrased in the free associative $K$-algebra `FreeAlgebra K ℕ` on generators $x_0, x_1, \dots$:
--
--   1. `PIT.IsPolynomialIdentity K A p` says that the noncommutative polynomial $p \in K\langle x_0, x_1, \dots \rangle$ is a *polynomial identity* of the $K$-algebra `A`: every substitution of the free generators by elements of `A` (any function $f : \mathbb{N} \to A$) evaluates $p$ to $0$ in `A`, where the evaluation is the algebra map `FreeAlgebra.lift K f p`.
--   2. `PIT.standardPoly K m` is the *standard polynomial* of degree $m$: $S_m = \sum_{\sigma \in \Sigma_m} \mathrm{sgn}(\sigma)\, x_{\sigma(0)} x_{\sigma(1)} \cdots x_{\sigma(m-1)}$ — the alternating sum over all orderings of $m$ distinct generators, the product taken in the order given by $\sigma$ (the free algebra is noncommutative, so the order matters).
--
--   Amitsur–Levitzki (1950) proves that $S_{2n}$ is an identity of $\mathrm{M}_n(K)$ and that no nonzero polynomial of degree $< 2n$ is; the graded refinements of such identities are the raw material of the PI-methods program this mission formalizes the frontier of.
-- source:
--   A. S. Amitsur and Jacob Levitzki, "Minimal identities for algebras", Proceedings of the American Mathematical Society 1 (1950), 449-463, https://doi.org/10.2307/2032354. — polynomial identities of associative algebras and the standard polynomial.

import Mathlib

/-!
# PIT — polynomial identities of associative algebras

Polynomial identity theory (PI theory): an element $p$ of the free associative
$K$-algebra `FreeAlgebra K ℕ` on countably many generators is a *polynomial
identity* of a $K$-algebra $A$ when every substitution of the generators by
elements of $A$ evaluates to $0$. The *standard polynomial* $S_m$ of degree $m$
is the alternating sum of all products of $m$ distinct generators in every order;
Amitsur–Levitzki (1950) proves $S_{2n}$ is an identity of the $n \times n$
matrix algebra and that no nonzero polynomial of degree $< 2n$ is. Identities
and their graded (homogeneous) refinements are the raw material of the
PI-methods program for algebraic lower bounds.
-/

namespace PIT

/-- The polynomial $p \in K\langle x_0, x_1, \dots\rangle$ is a polynomial identity
of the $K$-algebra $A$ when every substitution of the generators evaluates to $0$
in $A$. -/
def IsPolynomialIdentity (K : Type) [CommRing K] (A : Type) [Ring A] [Algebra K A]
    (p : FreeAlgebra K ℕ) : Prop :=
  ∀ f : ℕ → A, FreeAlgebra.lift K f p = 0

/-- The standard polynomial of degree $m$:
$S_m = \sum_{\sigma \in \Sigma_m} \mathrm{sgn}(\sigma)\,
x_{\sigma(0)} x_{\sigma(1)} \cdots x_{\sigma(m-1)}$, the product taken in the
given order since the free algebra is noncommutative. -/
def standardPoly (K : Type) [CommRing K] (m : ℕ) : FreeAlgebra K ℕ :=
  ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : K) •
    ((List.finRange m).map (fun i => FreeAlgebra.ι K ((σ i : ℕ)))).prod

end PIT


