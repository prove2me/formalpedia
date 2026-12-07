-- Prove2me | Definitions.hex_9c.hex_80.Def_ApproxQCA1D_OpAlg
-- name    : ApproxQCA1D_OpAlg
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:18.488978+00:00
-- url     : https://prove2.me/theorems/9c809250-08af-53ed-8714-0ceb1838d90f
-- title:
--   Approximate inclusions, Hilbert–Schmidt projections, operator and cb norm bounds
-- statement:
--   Let $V$ be a normed vector space and $\varepsilon\ge 0$. For subsets $S,T\subseteq V$ and $x\in V$ the **approximate inclusion** and **approximate membership** carry a *relative* error:
--   $$S\subset_\varepsilon T\iff \forall x\in S\ \exists y\in T:\ \|x-y\|\le\varepsilon\|x\|,\qquad x\in_\varepsilon T\iff \exists y\in T:\ \|x-y\|\le\varepsilon\|x\|.$$
--
--   A finite-dimensional C\*-algebra is realised inside a full matrix algebra $B(\mathbb C^\iota)=M_\iota(\mathbb C)$ with the operator norm. The **Hilbert–Schmidt projection** $P_V$ onto a subspace $V\subseteq B(\mathbb C^\iota)$ is the orthogonal projection for the Hilbert–Schmidt inner product
--   $$\langle x,y\rangle=\operatorname{tr}(x^*y)=\sum_{i,j}\overline{x_{ij}}\,y_{ij};$$
--   for a unital $*$-subalgebra $A$ it is the trace-preserving conditional expectation $P_A$ onto $A$ (Eq. (4.1)).
--
--   For a map $f$ defined on a unital $*$-subalgebra $V\subseteq B(\mathbb C^\iota)$ with values in $B(\mathbb C^\kappa)$, two bounds are defined:
--   1. $\|f\|\le c$ (the operator norm $\|f\|_{\infty\to\infty}$): $\|f(x)\|\le c\|x\|$ for all $x\in V$;
--   2. $\|f\|_{cb}\le c$ (the completely bounded norm $\sup_C\|f\otimes\mathrm{id}_C\|$): for every $k$ and every $k\times k$ block matrix $X=(x_{ij})$ with entries in $V$, the block matrix $(f(x_{ij}))$ has operator norm at most $c\|X\|$, both computed in $B(\mathbb C^k\otimes\mathbb C^\iota)$, resp. $B(\mathbb C^k\otimes\mathbb C^\kappa)$.
--
--   These notions express every approximate statement of the paper: near inclusions of algebras, approximately commuting conditional expectations, and closeness of homomorphisms.
--
--   **Formalization Note** The completely bounded norm is computed through matrix amplifications $M_k$, which give the same supremum as arbitrary algebras $C$. The operator norm on matrices is Mathlib's `Matrix.Norms.L2Operator`.
-- source:
--   D. Ranard, M. Walter, F. Witteveen, Approximate QCAs in one dimension using approximate algebras, arXiv:2603.08702v1, p. 3 (approximate inclusion), p. 6 (Section 4: ⊂_ε, ∈_ε, Eq. (4.1) P_B, ‖f‖_cb), p. 16 (Appendix A)

import Mathlib

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ApproxQCA1D

/-! # Operator-algebra tools (arXiv:2603.08702v1, Section 4 and Appendix A)

Approximate inclusions with relative error (p. 3, p. 6, p. 16), the Hilbert–Schmidt projection
onto a subspace of a matrix algebra (Eq. (4.1), p. 6), and bounds on the operator norm
`‖f‖ = ‖f‖_{∞→∞}` and on the completely bounded norm `‖f‖_cb = sup_C ‖f ⊗ id_C‖` (p. 6–7) of a
linear map defined on a subalgebra of a matrix algebra.

Throughout, a finite-dimensional C*-algebra is realised concretely inside a full matrix algebra
`Matrix ι ι ℂ = B(ℂ^ι)` with the operator norm (`Matrix.Norms.L2Operator`), and the
Hilbert–Schmidt inner product is `⟨x, y⟩ = tr(x* y)`. -/

section NearInclusion

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Approximate inclusion `V ⊂_ε W` (p. 3, p. 6): every `x ∈ V` has some `y ∈ W` with
`‖x - y‖ ≤ ε ‖x‖` (relative error). -/
def NearIncl (V W : Set E) (ε : ℝ) : Prop :=
  ∀ x ∈ V, ∃ y ∈ W, ‖x - y‖ ≤ ε * ‖x‖

/-- Approximate membership `x ∈_ε W` (p. 6, p. 16): some `y ∈ W` has `‖x - y‖ ≤ ε ‖x‖`. -/
def NearMem (x : E) (W : Set E) (ε : ℝ) : Prop :=
  ∃ y ∈ W, ‖x - y‖ ≤ ε * ‖x‖

end NearInclusion

section HilbertSchmidt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear isometry-to-be identifying a matrix `x` with its vector of entries in
`ℓ²(ι × ι)`; under it the Euclidean inner product is the Hilbert–Schmidt inner product
`⟨x, y⟩ = Σ_{ij} conj(x_ij) y_ij = tr(x* y)`. -/
def hsEquiv : Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
  (Matrix.ofLinearEquiv ℂ).symm ≪≫ₗ (LinearEquiv.curry ℂ ℂ ι ι).symm ≪≫ₗ
    (WithLp.linearEquiv 2 ℂ ((ι × ι) → ℂ)).symm

/-- Eq. (4.1): the Hilbert–Schmidt projection `P_V` onto a subspace `V` of `Matrix ι ι ℂ`, i.e. the
orthogonal projection for the inner product `⟨x, y⟩ = tr(x* y)`. For a unital subalgebra `V`
this is the trace-preserving conditional expectation onto `V`. -/
def hsProj (V : Submodule ℂ (Matrix ι ι ℂ)) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  hsEquiv.symm.toLinearMap ∘ₗ (V.map (hsEquiv (ι := ι)).toLinearMap).starProjection.toLinearMap
    ∘ₗ hsEquiv.toLinearMap

/-- `P_A` (Eq. (4.1), p. 6): the Hilbert–Schmidt projection onto a unital ∗-subalgebra `A`. -/
abbrev hsProjAlg (A : StarSubalgebra ℂ (Matrix ι ι ℂ)) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  hsProj (Subalgebra.toSubmodule A.toSubalgebra)

end HilbertSchmidt

section Norms

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The block matrix in `M_k(B(ℂ^κ)) = B(ℂ^k ⊗ ℂ^κ)` with blocks `Y i j`. -/
def blockMat {k : ℕ} (Y : Matrix (Fin k) (Fin k) (Matrix κ κ ℂ)) :
    Matrix (Fin k × κ) (Fin k × κ) ℂ :=
  fun p q => Y p.1 q.1 p.2 q.2

/-- Operator-norm bound `‖f‖ ≤ c` (p. 6, `‖f‖ = ‖f‖_{∞→∞}`) for a map `f` defined on a subalgebra
`V` of `Matrix ι ι ℂ`, both sides carrying the operator norm. -/
def OpNormLE (V : StarSubalgebra ℂ (Matrix ι ι ℂ)) (f : V → Matrix κ κ ℂ) (c : ℝ) : Prop :=
  ∀ x : V, ‖f x‖ ≤ c * ‖(x : Matrix ι ι ℂ)‖

/-- Completely bounded norm bound `‖f‖_cb ≤ c` (p. 6–7, `‖f‖_cb = sup_C ‖f ⊗ id_C‖`) for a map `f`
defined on a subalgebra `V` of `Matrix ι ι ℂ`: for every `k` and every `X ∈ M_k(V)`, the
amplification `(id_{M_k} ⊗ f)(X)` has operator norm at most `c ‖X‖` (finite-dimensional
amplifications compute the cb norm). -/
def CBNormLE (V : StarSubalgebra ℂ (Matrix ι ι ℂ)) (f : V → Matrix κ κ ℂ) (c : ℝ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin k) (Fin k) V),
    ‖blockMat (X.map f)‖ ≤ c * ‖blockMat (X.map (fun v : V => (v : Matrix ι ι ℂ)))‖

end Norms

end ApproxQCA1D


