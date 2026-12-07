-- Prove2me | Definitions.hex_14.hex_00.Def_HKA_Identities
-- name    : HKA_Identities
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T11:02:34.537263+00:00
-- url     : https://prove2.me/theorems/1400580c-06af-55d9-9b82-bf20b48f9456
-- title:
--   Polynomial identities of associative, Lie and Jordan algebras; the standard polynomial
-- statement:
--   The identity machinery of polynomial identity (PI) theory, over an arbitrary commutative ring $K$:
--
--   1. `HKA.IsPolynomialIdentity K A p` says that the noncommutative polynomial $p \in K\langle x_0, x_1, \dots \rangle$ is a *polynomial identity* of the $K$-algebra $A$: every substitution of the free generators by elements of $A$ (any function $f : \mathbb{N} \to A$) evaluates $p$ to $0$ in $A$, the evaluation being the algebra map `FreeAlgebra.lift K f p`.
--   2. `HKA.standardPoly K m` is the *standard polynomial* of degree $m$: $S_m = \sum_{\sigma \in \Sigma_m} \mathrm{sgn}(\sigma)\, x_{\sigma(0)} x_{\sigma(1)} \cdots x_{\sigma(m-1)}$, the alternating sum over all orderings of $m$ distinct generators, the product taken in the order given by $\sigma$.
--   3. `HKA.LiePoly K` is the inductive type of *Lie polynomials*: formal $K$-linear combinations of variables and iterated brackets, with constructors zero, scalar multiplication, addition, variables and bracket.
--   4. `HKA.JordanPoly K` is the analogous inductive type of *Jordan polynomials*, with a Jordan-product constructor in place of the bracket.
--   5. `HKA.LiePoly.eval f` evaluates a Lie polynomial in the $K$-algebra $A$ under a substitution $f$: brackets are interpreted as commutators $[a, b] = ab - ba$, and scalar constants evaluate to $0$ (Lie polynomials have no constant term).
--   6. `HKA.JordanPoly.eval f` evaluates a Jordan polynomial similarly, the Jordan product being interpreted as the anticommutator $a \circ b = ab + ba$.
--   7. `HKA.IsLiePolynomialIdentity K A p` and `HKA.IsJordanPolynomialIdentity K A p` say that every substitution evaluates the Lie (resp. Jordan) polynomial $p$ to $0$ in $A$.
--
--   **Formalization Note.** The Lie and Jordan polynomials live on dedicated inductive types because Mathlib's `FreeAlgebra` has no recursor that reinterprets the associative product as a commutator or anticommutator. The predicates take $A$ a (possibly noncommutative) $K$-algebra: the Lie and Jordan structures are the ones induced on $A$ by the commutator and anticommutator.
-- source:
--   W. Specht, "Gesetze in Ringen I", Mathematische Zeitschrift 52 (1950), 557-589, https://doi.org/10.1007/BF01199396. — the identity machinery of PI theory: associative identities, the standard polynomial, and the Lie/Jordan (nonassociative) variants.

import Mathlib

/-!
# HKA — polynomial identities of associative, Lie and Jordan algebras

Polynomial identity (PI) theory: an element $p$ of the free associative $K$-algebra
$K\langle x_0, x_1, \dots \rangle$ is a *polynomial identity* of a $K$-algebra $A$ when every
substitution of the generators by elements of $A$ evaluates to $0$. The *standard polynomial*
$S_m$ of degree $m$ is the alternating sum of all products of $m$ distinct generators in every
order. For the nonassociative fronts of the mission, *Lie polynomials* (bracket words,
evaluated through the commutator) and *Jordan polynomials* (anticommutator words, evaluated
through the Jordan product $a \circ b = ab + ba$) are modeled by dedicated inductive types.
-/

namespace HKA

/-- The polynomial $p \in K\langle x_0, x_1, \dots \rangle$ is a polynomial identity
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

/-- A *Lie polynomial* over $K$: a formal $K$-linear combination of variables and
iterated brackets $[u, v]$. -/
inductive LiePoly (K : Type) : Type where
  | zero : LiePoly K
  | smul : K → LiePoly K → LiePoly K
  | add : LiePoly K → LiePoly K → LiePoly K
  | var : ℕ → LiePoly K
  | bracket : LiePoly K → LiePoly K → LiePoly K

/-- A *Jordan polynomial* over $K$: a formal $K$-linear combination of variables and
iterated Jordan products $u \circ v$. -/
inductive JordanPoly (K : Type) : Type where
  | zero : JordanPoly K
  | smul : K → JordanPoly K → JordanPoly K
  | add : JordanPoly K → JordanPoly K → JordanPoly K
  | var : ℕ → JordanPoly K
  | anticomm : JordanPoly K → JordanPoly K → JordanPoly K

/-- Evaluation of a Lie polynomial in the $K$-algebra $A$ under a substitution
$f$ of the variables: brackets are interpreted as commutators
$[a, b] = ab - ba$, and scalar constants evaluate to $0$ (Lie polynomials have
no constant term). -/
def LiePoly.eval {K : Type} [CommRing K] {A : Type} [Ring A] [Algebra K A]
    (f : ℕ → A) : LiePoly K → A
  | .zero => 0
  | .smul c p => c • LiePoly.eval f p
  | .add p r => LiePoly.eval f p + LiePoly.eval f r
  | .var n => f n
  | .bracket p r => LiePoly.eval f p * LiePoly.eval f r - LiePoly.eval f r * LiePoly.eval f p

/-- Evaluation of a Jordan polynomial in the $K$-algebra $A$ under a substitution
$f$ of the variables: Jordan products are interpreted as anticommutators
$a \circ b = ab + ba$. -/
def JordanPoly.eval {K : Type} [CommRing K] {A : Type} [Ring A] [Algebra K A]
    (f : ℕ → A) : JordanPoly K → A
  | .zero => 0
  | .smul c p => c • JordanPoly.eval f p
  | .add p r => JordanPoly.eval f p + JordanPoly.eval f r
  | .var n => f n
  | .anticomm p r =>
      JordanPoly.eval f p * JordanPoly.eval f r + JordanPoly.eval f r * JordanPoly.eval f p

/-- $p$ is a *Lie polynomial identity* of $A$ when every substitution evaluates
to $0$ in $A$ under the commutator product. -/
def IsLiePolynomialIdentity (K : Type) [CommRing K] (A : Type) [Ring A] [Algebra K A]
    (p : LiePoly K) : Prop :=
  ∀ f : ℕ → A, LiePoly.eval f p = 0

/-- $p$ is a *Jordan polynomial identity* of $A$ when every substitution evaluates
to $0$ in $A$ under the Jordan product. -/
def IsJordanPolynomialIdentity (K : Type) [CommRing K] (A : Type) [Ring A] [Algebra K A]
    (p : JordanPoly K) : Prop :=
  ∀ f : ℕ → A, JordanPoly.eval f p = 0

end HKA


