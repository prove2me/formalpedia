-- Prove2me | Definitions.hex_ca.hex_5b.Def_OAIVPVNP
-- name    : OAIVPVNP
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T16:21:35.476734+00:00
-- url     : https://prove2.me/theorems/ca5b1c14-79c0-5cf6-bf79-8108e6c6f99e
-- title:
--   Valiant's classes VP and VNP of polynomial families over a field, with exact circuits (OpenAI's VP versus VNP challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `VPVNP`, in the namespace `OAI.Computability.VPVNP.Valiant.Project`; $F$ is a field throughout.
--
--   **Circuits** (`Computes`). `Computes s p` says that a table of $s$ gates computes the polynomial $p \in F[X_j : j \in \sigma]$: there are polynomials $v_0, \dots, v_{s-1}$ such that each $v_i$ is $a+b$, $a-b$ or $a\cdot b$ for values $a, b$ available before gate $i$, and $p$ itself is available after all $s$ gates. Available before gate $k$ are every variable $X_j$, every constant $c \in F$, and the gates $v_j$ with $j < k$. So variables and field constants cost nothing, gates have fan-in two, any gate may be reused any number of times, and the computation is of formal polynomials, with no restriction on the degrees of intermediate gates.
--
--   **Polynomial bounds** (`PolynomiallyBounded`). $f : \mathbb N \to \mathbb N$ is polynomially bounded if there are $A, d, N$ with $f(n) \le A n^d$ for all $n \ge N$.
--
--   **Families** (`Family`, `PFamily`). A family over the index types $\sigma(n)$ (each finite) is a sequence $p_n \in F[X_j : j \in \sigma(n)]$. It is a p-family if the number of variables $|\sigma(n)|$ and the total degree of $p_n$ are both polynomially bounded in $n$.
--
--   **VP** (`IsVP`). A p-family $(p_n)$ is in VP if there is a polynomially bounded $s(n)$ such that a table of $s(n)$ gates computes $p_n$ for every $n$.
--
--   **VNP** (`IsVNP`). A p-family $(p_n)$ is in VNP if there are finite witness types $W(n)$ with $|W(n)|$ polynomially bounded and a VP family $g_n \in F[X_j, Y_w : j \in \sigma(n), w \in W(n)]$ such that for every $n$
--   $$p_n \;=\; \sum_{y \in \{0,1\}^{W(n)}} g_n(X, y),$$
--   the sum over all assignments of $0$ and $1$ to the witness variables $Y_w$.
--
--   Source: OpenAI's openai/math, result family 379, comparator challenge `lean/ComparatorChallenges/VPVNP.lean` at commit 3344da5 (Apache License 2.0), everything before the theorem, copied unchanged apart from the import, narrowed from all of Mathlib to `Mathlib.Algebra.MvPolynomial.Degrees` (every declaration elaborates to the same term). These are the classes of OpenAI, [VP and VNP are different](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/VP-and-VNP-are-different-November-23-2026/paper.pdf) (November 23, 2026), p. 2: "VP over a field consists of families of multivariate polynomials of polynomial degree in polynomially many variables, computable by polynomial size arithmetic circuits; VNP allows, on top, summing over all settings of polynomially many auxiliary inputs to zero and one. Here and throughout, size and degree bounds for classes are polynomial in the family index, circuits are nonuniform, computing with free field constants and binary additions, subtractions and multiplications, and the computation is of formal polynomials. No assumptions are made about degrees along the way."
-- source:
--   OpenAI, "VP and VNP are different" (preprint, November 23, 2026), Section 1, the definitions of VP and VNP, p. 2, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/VP-and-VNP-are-different-November-23-2026/paper.pdf; OpenAI Math Release, result family 379; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VPVNP.lean, Apache License 2.0

import Mathlib.Algebra.MvPolynomial.Degrees

namespace OAI

namespace Computability.VPVNP.Valiant.Project

open scoped Classical

/-- A table of `s` binary gates computes `p`. Variables and scalars are free, and the
output and later gates may reuse any previously available value. -/
def Computes {F σ : Type*} [Field F] (s : ℕ) (p : MvPolynomial σ F) : Prop :=
  ∃ v : Fin s → MvPolynomial σ F,
    let available (k : ℕ) (x : MvPolynomial σ F) :=
      (∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < k ∧ v j = x
    available s p ∧ ∀ i : Fin s, ∃ a b, available i.val a ∧ available i.val b ∧
      (v i = a + b ∨ v i = a - b ∨ v i = a * b)

/-- A polynomial bound uniform in all sufficiently large indices. -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop := ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

/-- At each index a family has its own finite type of indeterminates. -/
abbrev Family (F : Type*) [Field F] (σ : ℕ → Type) := (n : ℕ) → MvPolynomial (σ n) F

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- Arity and total degree grow at most polynomially with the index. -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

/-- VP consists of polynomial families computed by polynomial-size exact circuits. -/
def IsVP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, Computes (s n) (p n)

/-- A VNP family sums a VP verifier over all Boolean assignments to its witness variables. -/
def IsVNP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ (W : ℕ → Type) (inst : ∀ n, Fintype (W n)) (g : Family F (fun n => σ n ⊕ W n)),
    PolynomiallyBounded (fun n => @Fintype.card _ (inst n)) ∧ IsVP g ∧ ∀ n,
      p n = ∑ y : W n → Bool, MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0))) (g n)

end Computability.VPVNP.Valiant.Project

end OAI


