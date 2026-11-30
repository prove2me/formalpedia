-- Prove2me | Definitions.hex_1e.hex_12.Def_StableCoordinateFour
-- name    : StableCoordinateFour
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T16:52:20.785957+00:00
-- url     : https://prove2.me/theorems/1e123d26-a129-5073-9415-84b7e646e492
-- title:
--   Coordinates, one-stable coordinates, rectifiable fibers and the degree-five polynomial f (OpenAI's stable coordinate challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/StableCoordinateFour.lean` (openai/math, result family 049), copied unchanged except that `import Mathlib` is narrowed to the three Mathlib modules they use (each declaration elaborates to the same term) and that the challenge's theorem is published separately.
--
--   The paper's defining sentences, p. 1. “Let $k = \mathbf{C}$. An element $f \in k[x_1, \dots, x_n]$ is a coordinate if there are elements $f_2, \dots, f_n$ such that $k[x_1, \dots, x_n] = k[f, f_2, \dots, f_n]$ as a polynomial ring. Equivalently, a polynomial automorphism sends $f$ to $x_1$. It is a one-stable coordinate if it is a coordinate in $k[x_1, \dots, x_n, w]$, where $w$ is independent.” In Theorem 1.1: “In $R = \mathbf{C}[x_1, x_2, x_3, x_4]$, put $Q = x_2^2 - x_4^2 + x_1x_3$, $f = x_1 - 2Q\bigl(Q(x_2 + x_4) + x_1x_4\bigr)$.” And: “A closed embedding $\mathbb{A}^{n-1} \hookrightarrow \mathbb{A}^n$ is rectifiable if an automorphism of the ambient affine space takes its image to a coordinate hyperplane.”
--
--   Lean variables are numbered from $0$: `R n` is the polynomial ring `MvPolynomial (Fin n) ℂ`, and its variables $X_0, \dots, X_{n-1}$ are the paper's $x_1, \dots, x_n$.
--
--   **The polynomials.** `Q` is $X_1^2 - X_3^2 + X_0X_2$ in `R 4`, and `f` is $X_0 - 2Q\,\bigl(Q(X_1 + X_3) + X_0X_3\bigr)$ in `R 4`: formula (1.1) of the paper.
--
--   **Coordinates.** For $n > 0$ and $g$ in `R n`, `IsCoordinate` says that some $\mathbb{C}$-algebra automorphism $\varphi$ of `R n` has $\varphi(g) = X_0$. This is the paper's equivalent formulation (a polynomial automorphism sends $g$ to $x_1$).
--
--   **Stabilization.** `stabilize` is the $\mathbb{C}$-algebra map `R 4` $\to$ `R 5` that keeps the four variables, so that $X_4$ plays the role of the paper's added variable $w$. `IsOneStableCoordinate`, for $g$ in `R 4`, says that some $\mathbb{C}$-algebra automorphism $\varphi$ of `R 5` has $\varphi(\texttt{stabilize}\ g) = X_0$. The definition is made for four original variables and one added variable only, the case the paper's theorem needs.
--
--   **Fibers.** For $t \in \mathbb{C}$, `fiberIdeal` is the principal ideal $(f - t)$ of `R 4` and `FiberRing` is the quotient `R 4` modulo it, the coordinate ring of the hypersurface $f^{-1}(t)$ (the paper notes in the proof of Corollary 1.2 that $(f - \lambda)$ is the prime defining ideal of the fiber). `IsAffineThreeSpaceFiber` says that there is a $\mathbb{C}$-algebra isomorphism from `FiberRing` to `R 3`, that is, the fiber is isomorphic to $\mathbb{A}^3$. `IsRectifiableFiber` says that some $\mathbb{C}$-algebra automorphism $\varphi$ of `R 4` carries the ideal $(f - t)$ onto the ideal $(X_0)$: $\varphi$ maps the defining ideal of the fiber to that of the coordinate hyperplane $X_0 = 0$. A coordinate hyperplane $x_i = 0$ for another index $i$ is reached from this one by permuting the variables.
--
--   **Packages.** `PolynomialPackage` is the conjunction: `f` has total degree $5$; `f` is a one-stable coordinate; `f` is not a coordinate. `FiberPackage` says that for every $t \in \mathbb{C}$ the fiber is affine three-space and is not rectifiable. `PrincipalPackage` is the conjunction of the two. These three are propositions defined here, not assertions; the mission's theorem asserts `PrincipalPackage`.
--
--   *Formalization note.* Two of the paper's notions are formalized more narrowly. `IsOneStableCoordinate` is defined only for polynomials in `R 4`, with one added variable, whereas the paper defines the notion for an element of $k[x_1, \dots, x_n]$ with any $n$. `IsAffineThreeSpaceFiber` and `IsRectifiableFiber` are defined only for the fibers $f - t$ of this particular $f$, whereas the paper defines rectifiability for any closed embedding $\mathbb{A}^{n-1} \hookrightarrow \mathbb{A}^n$. `IsRectifiableFiber` is a condition on the ideal $(f - t)$ alone and does not itself require the fiber to be isomorphic to $\mathbb{A}^3$; `FiberPackage` asserts that isomorphism alongside non-rectifiability.
-- source:
--   OpenAI, A stable coordinate that is not a coordinate in four variables, OpenAI Math Release preprint, October 5, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-stable-coordinate-that-is-not-a-coordinate-in-four-variables-October-5-2026/stable-coordinate-four-variables.pdf, p. 1, §1 (coordinates, one-stable coordinates, rectifiability, and the polynomial (1.1)); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StableCoordinateFour.lean (result family 049), Apache License 2.0

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OAI

namespace StableCoordinate

open MvPolynomial

abbrev R (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def Q : R 4 :=
  X 1 ^ 2 - X 3 ^ 2 + X 0 * X 2

noncomputable def f : R 4 :=
  X 0 - 2 * Q * (Q * (X 1 + X 3) + X 0 * X 3)

def IsCoordinate {n : ℕ} (hn : 0 < n) (g : R n) : Prop :=
  ∃ φ : R n ≃ₐ[ℂ] R n, φ g = X ⟨0, hn⟩

noncomputable def stabilize : R 4 →ₐ[ℂ] R 5 :=
  rename (Fin.castSucc : Fin 4 → Fin 5)

def IsOneStableCoordinate (g : R 4) : Prop :=
  ∃ φ : R 5 ≃ₐ[ℂ] R 5, φ (stabilize g) = X 0

noncomputable def fiberIdeal (t : ℂ) : Ideal (R 4) :=
  Ideal.span ({f - C t} : Set (R 4))

abbrev FiberRing (t : ℂ) := R 4 ⧸ fiberIdeal t

def IsAffineThreeSpaceFiber (t : ℂ) : Prop :=
  Nonempty (FiberRing t ≃ₐ[ℂ] R 3)

def IsRectifiableFiber (t : ℂ) : Prop :=
  ∃ φ : R 4 ≃ₐ[ℂ] R 4,
    Ideal.map φ.toRingHom (fiberIdeal t) = Ideal.span ({X 0} : Set (R 4))

def PolynomialPackage : Prop :=
  f.totalDegree = 5 ∧
  IsOneStableCoordinate f ∧
  ¬ IsCoordinate (by decide : 0 < 4) f

def FiberPackage : Prop :=
  ∀ t : ℂ, IsAffineThreeSpaceFiber t ∧ ¬ IsRectifiableFiber t

def PrincipalPackage : Prop := PolynomialPackage ∧ FiberPackage

end StableCoordinate

end OAI


