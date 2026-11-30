-- Prove2me | Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
-- name    : SparseRatInterp_Classes
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:16:09.859212+00:00
-- url     : https://prove2.me/theorems/99877f0a-b8c1-46d6-9669-d5b45a8a75ea
-- title:
--   The classes $\mathcal P(n,s,d)$ and $\mathcal P_{\mathrm{Factors}}(n,s,d)$, joint coprimality, reverse-monic polynomials and primitive divisors
-- statement:
--   Let $F$ be a field and $x=(x_1,\dots,x_n)$.
--
--   **The classes (Definition 2.1).** A polynomial $f\in F[x]$ is **$s$-sparse** if it is a sum of at most $s$ monomials, and of **bounded individual degree $d$** if $\deg_{x_i}f\le d$ for every $i$. `InP s d f` says $f\in\mathcal P(n,s,d)$, the class of $s$-sparse polynomials of bounded individual degree $d$. `InPF s d f` says $f\in\mathcal P_{\mathrm{Factors}}(n,s,d)$: $f$ divides some non-zero $g\in\mathcal P(n,s,d)$.
--
--   **Joint coprimality.** `JointCoprime b a` says $\gcd(b,a_1,\dots,a_N)=1$: every common divisor of $b$ and of all the $a_j$ is a unit.
--
--   **Degree of a gcd.** `gcdDeg p q` is $\deg\gcd(p,q)$ for univariate polynomials over a field.
--
--   **Reverse-monic (Definition 2.8).** A polynomial of $F[x][x_0]$ is reverse-monic with respect to $x_0$ if its free term as a polynomial in $x_0$ is $1$ (`RevMonic`).
--
--   **A polynomial as a univariate in $x_i$.** `uniIn i p` is the image of $p$ under $x_i\mapsto u$, $x_k\mapsto x_k$ ($k\ne i$) in $F[x][u]$; its $u$-degree is $\deg_{x_i}p$.
--
--   **Primitive divisors (Definition 5.2).** For a class $A$ of non-zero polynomials, a non-constant $\varphi$ is a primitive divisor for $A$ (`IsPrimitiveDivisor A φ`) if
--
--   1. every $p\in A$ can be written $p=\varphi^kq$ with $k\ge0$ and $\gcd(\varphi,q)=1$ (`PowerSplits A φ`), and
--   2. no multiple of $\varphi$ that is not associate to $\varphi$ satisfies condition 1.
--
--   `classP s d` is $\mathcal P(n,s,d)\setminus\{0\}$.
--
--   **Formalization Note** Sparsity and individual degree are the published `SparseLowFactors.BoundedDeg.IsSparse` and `IndDegLE`. The zero polynomial belongs to every $\mathcal P(n,s,d)$. In `InPF` the multiple $g$ is required to be non-zero, since every polynomial divides $0$; so members of $\mathcal P_{\mathrm{Factors}}$ are non-zero. `gcdDeg` uses the Euclidean gcd, with $\gcd(0,0)=0$ of degree $0$. In `uniIn i p` the coefficients are polynomials in all of $x$ that do not involve $x_i$.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), Definition 2.1 p. 7, Definition 2.8 p. 9, Corollary 3.4 p. 12, Definition 5.2 p. 17

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse

set_option autoImplicit false

/-!
# The classes `P(n, s, d)` and `P_Factors(n, s, d)`, joint coprimality, primitive divisors

A. Chuyoon, A. Shpilka, *Factoring Products of Sparse Irreducibles of Bounded Individual Degree via
Rational Interpolation*, STOC 2027 submission #569 (first version: ECCC TR26-108): Definition 2.1
(p. 7), Definition 2.8 (p. 9), Definition 5.2 (p. 17), the convention "`deg_u gcd`" of
Corollary 3.4 (p. 12).

Sparsity and individual degree are the published `SparseLowFactors.BoundedDeg.IsSparse` and
`IndDegLE`.
-/

namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

/-- `f ∈ P(n, s, d)` (Definition 2.1): `f` is `s`-sparse (a sum of at most `s` monomials) and of
bounded individual degree `d` (`deg_{x_i} f ≤ d` for every `i`). The zero polynomial belongs to
every `P(n, s, d)`. -/
def InP {σ F : Type*} [CommSemiring F] (s d : ℕ) (f : MvPolynomial σ F) : Prop :=
  IsSparse s f ∧ IndDegLE d f

/-- `f ∈ P_Factors(n, s, d)` (Definition 2.1): `f` is a factor of a polynomial in `P(n, s, d)`.

**Formalization Note.** The polynomial that `f` divides is required to be non-zero: every
polynomial divides `0 ∈ P(n, s, d)`, and the paper uses `f(G_{(m)}) ≠ 0` for every
`f ∈ P_Factors(n, s, d)` (Lemma 2.16). In particular `f ≠ 0`. -/
def InPF {σ F : Type*} [CommSemiring F] (s d : ℕ) (f : MvPolynomial σ F) : Prop :=
  ∃ g : MvPolynomial σ F, g ≠ 0 ∧ InP s d g ∧ f ∣ g

/-- `gcd(b, a_1, …, a_N) = 1`: the only common divisors of `b` and of all the `a_j` are units.
Used in `F[x]` (Theorem 1.6) and in `F(t)[u]` (Lemmas 3.1, 4.1, 4.2). -/
def JointCoprime {R ι : Type*} [CommSemiring R] (b : R) (a : ι → R) : Prop :=
  ∀ c : R, c ∣ b → (∀ j, c ∣ a j) → IsUnit c

open Classical in
/-- `deg gcd(p, q)` for univariate polynomials over a field (the monic gcd; `gcd(0, 0) = 0` has
degree `0`). -/
noncomputable def gcdDeg {K : Type*} [Field K] (p q : Polynomial K) : ℕ :=
  (EuclideanDomain.gcd p q).natDegree

/-- A polynomial of `F[x_0, x] = F[x][x_0]` is **reverse-monic** with respect to `x_0`
(Definition 2.8) if its free term as a polynomial in `x_0` is `1`. -/
def RevMonic {R : Type*} [Semiring R] (f : Polynomial R) : Prop := f.coeff 0 = 1

/-- `p` viewed as a univariate polynomial in `x_i`: the image of `p` under `x_i ↦ u`,
`x_k ↦ x_k` (`k ≠ i`) in `F[x][u]`. Its coefficients do not involve `x_i`, so it lies in
`F[x_{≠ i}][u]`; `deg_u` of it is `deg_{x_i} p`. -/
noncomputable def uniIn {n : ℕ} {F : Type*} [CommSemiring F] (i : Fin n)
    (p : MvPolynomial (Fin n) F) : Polynomial (MvPolynomial (Fin n) F) :=
  MvPolynomial.aeval (fun k : Fin n => if k = i then Polynomial.X else Polynomial.C (X k)) p

/-- Condition (1) of Definition 5.2 for a class `A` of polynomials: every `p ∈ A` can be written
`p = φ^k q` with `k ≥ 0` and `gcd(φ, q) = 1`. -/
def PowerSplits {σ F : Type*} [CommSemiring F] (A : Set (MvPolynomial σ F))
    (φ : MvPolynomial σ F) : Prop :=
  ∀ p ∈ A, ∃ (k : ℕ) (q : MvPolynomial σ F), p = φ ^ k * q ∧ IsRelPrime φ q

/-- **Primitive divisor** (Definition 5.2, [CS26b, Definition 4.1]): a non-constant `φ` is a
primitive divisor for a class `A` of non-zero polynomials if (1) every `p ∈ A` is `φ^k q` with
`gcd(φ, q) = 1`, and (2) no multiple of `φ` that is not associate to `φ` satisfies (1). -/
def IsPrimitiveDivisor {σ F : Type*} [CommSemiring F] (A : Set (MvPolynomial σ F))
    (φ : MvPolynomial σ F) : Prop :=
  (∀ c : F, φ ≠ C c) ∧ PowerSplits A φ ∧
    ∀ ψ : MvPolynomial σ F, φ ∣ ψ → ¬ Associated ψ φ → ¬ PowerSplits A ψ

/-- The class `P(n, s, d)` without the zero polynomial, the class for which primitive divisors are
taken in Lemma 5.3. -/
def classP {σ F : Type*} [CommSemiring F] (s d : ℕ) : Set (MvPolynomial σ F) :=
  {p | p ≠ 0 ∧ InP s d p}

end SparseRatInterp


