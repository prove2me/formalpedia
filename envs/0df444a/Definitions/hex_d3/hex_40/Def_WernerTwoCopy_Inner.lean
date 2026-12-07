-- Prove2me | Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
-- name    : WernerTwoCopy_Inner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:55.432931+00:00
-- url     : https://prove2.me/theorems/d3409d75-7d5b-5767-86f5-2d01162e19c3
-- title:
--   Inner products $x^*y$, $\langle S,T\rangle_F$, squared norms and rank-one operators $xy^*$
-- statement:
--   For column vectors $x,y\in\mathbb C^n$ the inner product and squared norm are $\langle x,y\rangle=x^*y=\sum_i\overline{x_i}\,y_i$ and $\|x\|^2=\sum_i|x_i|^2$. For matrices $S,T\in M_{m,n}(\mathbb C)$ the **Frobenius** inner product and squared norm are
--
--   $$
--   \langle S,T\rangle_F=\mathrm{tr}(S^*T)=\sum_{i,j}\overline{S_{ij}}\,T_{ij},\qquad \|T\|_F^2=\sum_{i,j}|T_{ij}|^2 .
--   $$
--
--   Both inner products are conjugate-linear in the first argument. For $x\in\mathbb C^m$, $y\in\mathbb C^n$ the rank-at-most-one matrix $xy^*$ has entries $x_i\overline{y_j}$.
--
--   **Formalization Note** Norms are recorded through their squares (no square roots); $x^*y$ is written `star x ⬝ᵥ y`.
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Eqs. (5)–(6), p. 4; Section 5.3, p. 4

import Mathlib

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-!
# Inner products, squared norms and rank-one operators

arXiv:2607.24309v1, Eqs. (5)–(6), p. 4, and Section 5.3. `⟨x, y⟩ = x* y = Σ conj(x_i) y_i` and
`⟨S, T⟩_F = tr(S* T)` are conjugate-linear in the first argument; norms are stated squared,
`‖x‖² = Σ |x_i|²`, `‖T‖_F² = Σ |T_ij|²`. `x y*` is the matrix with entries `x_i conj(y_j)`.
-/

variable {p q : Type*} [Fintype p] [Fintype q]

/-- Squared Frobenius norm `‖T‖_F² = Σ_{i,j} |T_ij|²` (Eq. (6)). -/
noncomputable def frobSq (T : Matrix p q ℂ) : ℝ := ∑ i, ∑ j, ‖T i j‖ ^ 2

/-- Frobenius inner product `⟨S, T⟩_F = tr(S* T)`, conjugate-linear in `S` (Eq. (6)). -/
def frobInner (S T : Matrix p q ℂ) : ℂ := Matrix.trace (Sᴴ * T)

/-- Squared Euclidean norm `‖x‖² = Σ_i |x_i|²` (Eq. (5)). -/
noncomputable def vecNormSq (x : p → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

/-- The rank-at-most-one matrix `x y*`, with entries `x_i conj(y_j)`. -/
def outer (x : p → ℂ) (y : q → ℂ) : Matrix p q ℂ := vecMulVec x (star y)

end WernerTwoCopy


