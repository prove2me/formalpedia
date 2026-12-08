-- Prove2me | Definitions.hex_30.hex_2e.Def_BeyondKappaQLS_SVD
-- name    : BeyondKappaQLS_SVD
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:32.395712+00:00
-- url     : https://prove2.me/theorems/302e60fc-9d55-5d49-9841-7cc45404371f
-- title:
--   Norms, singular vector projections $\Pi_{\mathrm{left},S}$, $\Pi_{\mathrm{right},S}$, singular value transformation $(A)^{-t}_{\mathrm{sv}}$, effective condition number $\kappa_{\mathrm{eff}}$
-- statement:
--   Vectors are $v\in\mathbb C^n$ with Euclidean norm $\|v\|$; $v/\|v\|$ is the normalized vector; $\|M\|$ is the spectral (operator) norm of a square matrix; $|u\rangle\langle v|$ is the rank-one matrix $u v^\dagger$.
--
--   For $A=\sum_j\sigma_j|u_j\rangle\langle v_j|$ (singular value decomposition) and $S\subseteq\mathbb R$:
--   - $\Pi_{\mathrm{right},S}=\sum_{\sigma_j\in S}|v_j\rangle\langle v_j|$ and $\Pi_{\mathrm{left},S}=\sum_{\sigma_j\in S}|u_j\rangle\langle u_j|$ (Section 3.1);
--   - $(A)^{-t}_{\mathrm{sv}}=\sum_j\sigma_j^{-t}|u_j\rangle\langle v_j|=A^{-1\dagger}(A^\dagger A)^{-(t-1)/2}$ for invertible $A$ and real $t$ (Eq. (50));
--   - $x=A^{-1}|b\rangle$ and, for $0<\varepsilon<1$, the **effective condition number** (Eq. (56))
--   $$\kappa_{\mathrm{eff}}(A,|b\rangle,\varepsilon)=\sup\{\sigma^{-1}:\sigma>0,\ \|\Pi_{\mathrm{right},[0,\sigma]}|x\rangle\|>\varepsilon\},\qquad |x\rangle=x/\|x\|.$$
--
--   **Formalization Note** The projections are defined without choosing an SVD: $\Pi_{\mathrm{right},S}=\mathbf 1_S(\sqrt{A^\dagger A})$ and $\Pi_{\mathrm{left},S}=\mathbf 1_S(\sqrt{AA^\dagger})$ by the Hermitian functional calculus (`cfc`). Since $A^\dagger A=\sum_j\sigma_j^2|v_j\rangle\langle v_j|$, these equal the paper's sums for every SVD, also with repeated singular values. A matrix has finite spectrum, so every function is continuous on it and `cfc` never takes its junk value. $(A)^{-t}_{\mathrm{sv}}$ uses `cfc` of $s\mapsto s^{-(t-1)/2}$ on $A^\dagger A$. $\kappa_{\mathrm{eff}}$ is a real supremum over $\sigma>0$ (a declared reading in Theorem 1). For invertible $A$ with $\|A\|\le1$ and $0<\varepsilon<1$ the set contains $1$ (as $\Pi_{\mathrm{right},[0,1]}=I$) and is bounded by $\|A^{-1}\|$, so the supremum is genuine. The spectral norm is the norm of the operator on Euclidean space (`Matrix.toEuclideanCLM`).
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Section 2.3 (p. 14), Section 3.1 (pp. 15-16), Eq. (50) (p. 20), Theorem 1 Eq. (56) (p. 21)

import Mathlib

set_option autoImplicit false

/-!
Vectors and matrices of the quantum linear system problem: Euclidean norm, normalization,
spectral (operator) norm, rank-one matrices `|u⟩⟨v|`, the singular vector projections
`Π_left,S`, `Π_right,S`, the singular value transformation `(A)^{-t}_sv` and the effective condition
number `κ_eff` (A. M. Dalzell, J. Li, Y. Su, *Faster quantum linear system solver beyond the
condition number*, arXiv:2607.07691v2, Section 2.3, p. 14; Section 3.1, pp. 15-16; Eq. (50), p. 20;
Theorem 1, Eq. (56), p. 21).

Vectors on a finite index type `n` are functions `n → ℂ`, matrices are `Matrix m n ℂ` acting by
`*ᵥ`; `ᴴ` is the conjugate transpose `†`.

The singular vector projections are defined without choosing a singular value decomposition: if
`A = Σ_j σ_j |u_j⟩⟨v_j|`, then `A†A = Σ_j σ_j² |v_j⟩⟨v_j|` and `AA† = Σ_j σ_j² |u_j⟩⟨u_j|`, so
`Π_right,S = Σ_{σ_j ∈ S} |v_j⟩⟨v_j| = 1_S(√(A†A))` and `Π_left,S = 1_S(√(AA†))` (Hermitian functional
calculus `cfc`; the spectrum of a matrix is finite, so every function is continuous on it).
Likewise `(A)^{-t}_sv = Σ_j σ_j^{-t} |u_j⟩⟨v_j| = A^{-1†} (A†A)^{-(t-1)/2}` for invertible `A` and
every real `t`.
-/

noncomputable section

open Matrix

namespace BeyondKappaQLS

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Euclidean norm `‖v‖ = (Σ_i |v_i|²)^{1/2}` of a vector `v : n → ℂ`. -/
def vnorm {m : Type*} [Fintype m] (v : m → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ m)‖

/-- The normalized vector `v / ‖v‖` (the paper writes `|x⟩ = x / ‖x‖`). -/
def normalize {m : Type*} [Fintype m] (v : m → ℂ) : m → ℂ :=
  ((vnorm v : ℂ)⁻¹) • v

/-- Spectral norm `‖M‖ = max_{‖v‖ = 1} ‖M v‖` of a square matrix (the operator norm of `M`
acting on Euclidean space). -/
def opNorm (M : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M‖

/-- The rank-one matrix `|u⟩⟨v|`. -/
def ketBra {m : Type*} (u v : m → ℂ) : Matrix m m ℂ :=
  Matrix.of fun i j => u i * star (v j)

/-- Right singular vector projection `Π_right,S = Σ_{σ_j ∈ S} |v_j⟩⟨v_j|` of `A = Σ_j σ_j|u_j⟩⟨v_j|`
(arXiv:2607.07691v2, Section 3.1, pp. 15-16), i.e. the spectral projection of `A†A` onto the
eigenvalues `σ²` with `σ = √(σ²) ∈ S`. -/
def svProjRight (A : Matrix n n ℂ) (S : Set ℝ) : Matrix n n ℂ :=
  cfc (fun s : ℝ => S.indicator (fun _ => (1 : ℝ)) (Real.sqrt s)) (Aᴴ * A)

/-- Left singular vector projection `Π_left,S = Σ_{σ_j ∈ S} |u_j⟩⟨u_j|` of `A = Σ_j σ_j|u_j⟩⟨v_j|`
(arXiv:2607.07691v2, Section 3.1, pp. 15-16), the spectral projection of `AA†` onto the
eigenvalues `σ²` with `σ ∈ S`. -/
def svProjLeft (A : Matrix n n ℂ) (S : Set ℝ) : Matrix n n ℂ :=
  cfc (fun s : ℝ => S.indicator (fun _ => (1 : ℝ)) (Real.sqrt s)) (A * Aᴴ)

/-- The singular value transformation `(A)^{-t}_sv = Σ_j σ_j^{-t} |u_j⟩⟨v_j|` of an invertible
matrix `A = Σ_j σ_j|u_j⟩⟨v_j|` (arXiv:2607.07691v2, Eq. (50), p. 20), for real `t`, written
basis-free as `A^{-1†} (A†A)^{-(t-1)/2}`. -/
def svtInv (A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (A⁻¹)ᴴ * cfc (fun s : ℝ => s ^ (-(t - 1) / 2)) (Aᴴ * A)

/-- The solution `x = A⁻¹|b⟩` of the linear system `Ax = |b⟩` (arXiv:2607.07691v2, Eq. (28)). -/
def solution (A : Matrix n n ℂ) (b : n → ℂ) : n → ℂ :=
  A⁻¹ *ᵥ b

/-- The effective condition number of Theorem 1, Eq. (56) (arXiv:2607.07691v2, p. 21):
`κ_eff(A, |b⟩, ε) = sup {σ⁻¹ : σ > 0, ‖Π_right,[0,σ] |x⟩‖ > ε}` with `|x⟩ = A⁻¹|b⟩ / ‖A⁻¹|b⟩‖`.
For invertible `A` with `‖A‖ ≤ 1` and `0 < ε < 1` the set is nonempty (it contains `1`, since
`Π_right,[0,1] = I`) and bounded above by `‖A⁻¹‖` (`Π_right,[0,σ] = 0` for `σ` below the
smallest singular value), so the real supremum is the genuine one. -/
def effCond (A : Matrix n n ℂ) (b : n → ℂ) (ε : ℝ) : ℝ :=
  sSup {k : ℝ | ∃ σ : ℝ, 0 < σ ∧ k = σ⁻¹ ∧
    ε < vnorm (svProjRight A (Set.Icc 0 σ) *ᵥ normalize (solution A b))}

end BeyondKappaQLS


