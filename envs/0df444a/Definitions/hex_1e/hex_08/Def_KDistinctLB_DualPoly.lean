-- Prove2me | Definitions.hex_1e.hex_08.Def_KDistinctLB_DualPoly
-- name    : KDistinctLB_DualPoly
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:56.994342+00:00
-- url     : https://prove2.me/theorems/1e08426b-33fc-50dc-8046-df5e2b7c43fc
-- title:
--   Dual polynomials and Boolean evaluation problems with distribution $p_y=|\theta(y)|$ (Section 3.6)
-- statement:
--   Take $q=2$ and identify a real function $\theta$ on $\{0,1\}^n$ with the vector $|\theta\rangle=\sum_x\theta(x)|x\rangle\in\mathcal X$.
--
--   1. A **dual polynomial of degree $d$** is $\theta:\{0,1\}^n\to\mathbb R$ with $\sum_x|\theta(x)|=1$ and $|\theta\rangle\perp\mathcal X_{\le d}$ (Eq. (3.32)).
--   2. $g(y)=1$ if $\theta(y)\ge0$ and $g(y)=0$ otherwise.
--   3. For a Boolean function $h:\{0,1\}^n\to\{0,1\}$, the problem of evaluating $h$ under $p_y=|\theta(y)|$ has no hidden types (the input $y$ has type $y$), responses $R=\{0,1\}$ and $R_y=\{h(y)\}$.
--
--   These are the objects through which the polynomial method appears in the framework (Claim 3.13, Corollary 3.14, Theorem 3.15).
--
--   **Formalization Note** $\{0,1\}$ is `ZMod 2`. Orthogonality to $\mathcal X_{\le d}$ is stated with the inner product of `EuclideanSpace`; $\mathcal X_{\le d}$ is the span of the Fourier characters with support of size at most $d$, which for $q=2$ is the space of multilinear polynomials of degree at most $d$.
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 18, Section 3.6 (Eqs. (3.32), (3.34))

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

/-!
# The dual-polynomial setting of Section 3.6 (Belovs)

A. Belovs, *Tight Quantum Lower Bound for k-Distinctness*, arXiv:2604.05133v2, Section 3.6,
p. 18 (Eqs. (3.32), (3.34) and the definitions of `p_y`, `g`, `M_0`, `M_1`).

Total Boolean functions: `q = 2`, `R = {0,1}` (`ZMod 2`), no types (`M = Y = {0,1}^n`,
input `y` has type `y`), so that `Y = X`.  A real function `θ` on `{0,1}^n` is identified with
the vector `|θ⟩ = Σ_x θ(x)|x⟩ ∈ X`.
-/

noncomputable section

namespace KDistinctLB

variable {n : ℕ}

/-- `|θ⟩ = Σ_x θ(x)|x⟩ ∈ X` for a real function `θ` on `{0,1}^n`. -/
def realVec (θ : Inp n 2 → ℝ) : EuclideanSpace ℂ (Inp n 2) :=
  WithLp.toLp 2 fun x => (θ x : ℂ)

/-- A dual polynomial of degree `d` (Eq. (3.32)): `Σ_x |θ(x)| = 1` and `|θ⟩ ⊥ X_{≤d}`. -/
def IsDualPoly (d : ℕ) (θ : Inp n 2 → ℝ) : Prop :=
  (∑ x, |θ x| = 1) ∧ ∀ φ ∈ Xle n 2 d, inner ℂ (realVec θ) φ = 0

/-- The Boolean function `g(y) = 1` iff `θ(y) ≥ 0` (p. 18). -/
def gOf (θ : Inp n 2 → ℝ) (y : Inp n 2) : ZMod 2 :=
  if 0 ≤ θ y then 1 else 0

/-- The problem of evaluating a Boolean function `h` with input distribution `p_y = |θ(y)|`
(p. 18): types `M = {0,1}^n`, input `y` of type `y`, responses `R = {0,1}`, `R_y = {h(y)}`. -/
def boolProblem (θ : Inp n 2 → ℝ) (h : Inp n 2 → ZMod 2) :
    HiddenProblem n 2 (Inp n 2) (Inp n 2) (ZMod 2) where
  typ := id
  str := id
  prob := fun y => |θ y|
  correct := fun y r => r = h y

end KDistinctLB


