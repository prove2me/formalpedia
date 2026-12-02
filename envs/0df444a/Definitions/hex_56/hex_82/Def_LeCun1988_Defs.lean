-- Prove2me | Definitions.hex_56.hex_82.Def_LeCun1988_Defs
-- name    : LeCun1988_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:59:31.809837+00:00
-- url     : https://prove2.me/theorems/5682ca0d-75c6-559d-841c-17d194a47866
-- title:
--   Forward pass, Lagrange function, and the sigmoid network
-- statement:
--   Over real normed spaces $E$ (states) and $\Theta$ (weights):
--
--   1. `forward F x0 W`: $X(0)=x_0$, $X(k+1)=F_k(X(k),W(k))$.
--   2. `lagrangian C F N X W B` $=C(X(N))+\sum_{k<N}B(k+1)\big(X(k+1)-F_k(X(k),W(k))\big)$ (eq. 1), with $B(k)$ continuous linear maps $E\to\mathbb R$.
--
--   On $\mathbb R^n$ (`Fin n → ℝ`):
--
--   3. `act σ y` $=(\sigma(y_i))_i$; `dact σ' y` is the diagonal map $v\mapsto(\sigma'(y_i)v_i)_i$.
--   4. `cov b` is the covector $v\mapsto\sum_i b_iv_i$; `sqerr D x` $=\sum_i(D_i-x_i)^2$.
--   5. `netF σ k x V` $=\sigma(Vx)$ for a weight map $V:\mathbb R^n\to\mathbb R^n$.
--   6. `bvec σ' D X W N k`: $b(N)=2(D-X(N))$ and, for $k<N$, $b(k)=W(k)^\top y(k)$, where `yvec` $y(k)_i=\sigma'((W(k)X(k))_i)\,b(k+1)_i$ (eqs. 5, 7, 8).
-- source:
--   Y. LeCun, A Theoretical Framework for Back-Propagation, Proc. 1988 Connectionist Models Summer School (Morgan Kaufmann), pp. 21-28, http://yann.lecun.com/exdb/publis/pdf/lecun-88.pdf Section 2.1-2.2, eqs. (1), (5)-(8)

import Mathlib

namespace LeCun1988

variable {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Forward pass: `X(0) = x₀`, `X(k+1) = F_k(X(k), W(k))`. -/
def forward (F : ℕ → E → Θ → E) (x0 : E) (W : ℕ → Θ) : ℕ → E
  | 0 => x0
  | k + 1 => F k (forward F x0 W k) (W k)

/-- LeCun's Lagrange function (eq. (1)), for one pattern:
`L(X, W, B) = C(X(N)) + Σ_{k<N} B(k+1) (X(k+1) - F_k(X(k), W(k)))`. -/
noncomputable def lagrangian (C : E → ℝ) (F : ℕ → E → Θ → E) (N : ℕ) (X : ℕ → E) (W : ℕ → Θ)
    (B : ℕ → E →L[ℝ] ℝ) : ℝ :=
  C (X N) + ∑ k ∈ Finset.range N, B (k + 1) (X (k + 1) - F k (X k) (W k))

end LeCun1988

namespace LeCun1988
open Finset

section Net
variable {n : ℕ}

/-- Componentwise activation `σ` applied to a pre-activation vector. -/
def act (σ : ℝ → ℝ) (y : Fin n → ℝ) : Fin n → ℝ := fun i => σ (y i)

/-- Its derivative: the diagonal map `v ↦ (σ'(y i) * v i)_i`. -/
noncomputable def dact (σ' : ℝ → ℝ) (y : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => σ' (y i) • ContinuousLinearMap.proj i

/-- Covector `v ↦ ∑ i, b i * v i` of a vector `b`. -/
noncomputable def cov (b : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, b i • ContinuousLinearMap.proj i

/-- Squared error `∑ i, (D i - x i)^2`. -/
def sqerr (D x : Fin n → ℝ) : ℝ := ∑ i, (D i - x i) ^ 2

/-- Layer map `x ↦ σ(V x)`, the same for every layer index. -/
def netF (σ : ℝ → ℝ) : ℕ → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) → (Fin n → ℝ) :=
  fun _ x V => act σ (V x)

/-- Backward vectors (LeCun eqs. 5, 7, 8): `b N = 2 (D - X N)`;
for `k < N`, `b k = W kᵀ y k` with `y k i = σ'((W k (X k)) i) * b (k+1) i`. -/
noncomputable def bvec (σ' : ℝ → ℝ) (D : Fin n → ℝ) (X : ℕ → Fin n → ℝ)
    (W : ℕ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (N : ℕ) (k : ℕ) : Fin n → ℝ :=
  if h : N ≤ k then fun i => 2 * (D i - X N i)
  else fun j => ∑ i, (σ' ((W k (X k)) i) * bvec σ' D X W N (k + 1) i) *
    (W k (fun m => if j = m then 1 else 0)) i
termination_by N - k

/-- The error signal `y k` of LeCun's eq. (7). -/
noncomputable def yvec (σ' : ℝ → ℝ) (D : Fin n → ℝ) (X : ℕ → Fin n → ℝ)
    (W : ℕ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (N k : ℕ) : Fin n → ℝ :=
  fun i => σ' ((W k (X k)) i) * bvec σ' D X W N (k + 1) i

end Net
end LeCun1988


