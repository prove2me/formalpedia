-- Prove2me | Definitions.hex_9a.hex_79.Def_FermiLeeYang_Trotter
-- name    : FermiLeeYang_Trotter
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:53.607102+00:00
-- url     : https://prove2.me/theorems/9a7957f9-4e76-5f86-aa98-ff8b46c07247
-- title:
--   Trotterized partition functions (26), (39), auxiliary polynomial (41); Nambu vector, quadratic operators, $Q$, $\Gamma$, $E_m$, $F_m$ and the block matrix $\mathfrak D$ of (33)
-- statement:
--   Field factor $\prod_i(I-n_i+u_in_i)$. $\mathcal Z_\epsilon(H_0,u)=\mathrm{Tr}\prod_{m=0}^{M-1}[e^{-\epsilon H_0}\prod_i(I-n_i+u_{i,m}n_i)]$ (Eq. (26)), layers multiplied left to right in increasing $m$. For a Definition-1 Hamiltonian, $T_k=I+\epsilon U_kr_ks_k$ and $\mathcal Z_\epsilon(H,u)=\mathrm{Tr}\prod_m[e^{-\epsilon H_0}(\prod_kT_kT_k^\dagger)\prod_i(I-n_i+u_{i,m}n_i)]$ (Eq. (39)), with $\prod_kT_kT_k^\dagger=\prod_k(T_kT_k^\dagger)$ in increasing $k$. $\tilde{\mathcal Z}_\epsilon(u,y,z)$: in layer $m$ the factor $T_k$ is replaced by $[(1-y)I+\sqrt{\epsilon U_k}(1+y)r_k][(1-z)I+\sqrt{\epsilon U_k}(1+z)s_k]$ with variables $(y_{m,k},z_{m,k})$ and $T_k^\dagger$ by the same expression in $s_k^\dagger,r_k^\dagger$ with variables $(y'_{m,k},z'_{m,k})$ (Eq. (41)). Nambu vector $\psi=(a_0,\dots,a_{N-1},a_0^\dagger,\dots,a_{N-1}^\dagger)$, so $\psi^\dagger=(a^\dagger,a)$ as in (29); $\tfrac12\psi^\dagger K\psi=\tfrac12\sum_{\alpha\beta}K_{\alpha\beta}\psi_\alpha^\dagger\psi_\beta$; $K$ is BdG-symmetric when $K=-\tau K^T\tau$, $\tau=\begin{pmatrix}0&I\\I&0\end{pmatrix}$. $Q=\begin{pmatrix}A&B\\B^\dagger&-A^*\end{pmatrix}$ (28), $\Gamma=\mathrm{diag}(1_N,-1_N)$, $E_m=\mathrm{diag}(u_{\cdot,m},1_N)$, $F_m=\mathrm{diag}(1_N,u_{\cdot,m})$, $W=e^{-\epsilon Q}$. $\mathfrak D(u)$ (33): block $(m,m)$ is $F_m$, block $(m,m+1)$ is $-WE_{m+1}$ for $m<M-1$, block $(M-1,0)$ is $+WE_0$; for $M=1$ the two blocks coincide and are added.
--
--   **Formalization Note** Every quadratic operator equals $\tfrac12\psi^\dagger K\psi$ for exactly one BdG-symmetric $K$, and then $e^{K}$ is its single-particle matrix ($H_0=\tfrac12\psi^\dagger Q\psi+\tfrac12\mathrm{Tr}A$, $e^{-\epsilon H_0}\leftrightarrow e^{-\epsilon Q}$).
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Eqs. (26), (28)-(29), (33), (35), (39), (41), pp. 9-12

import Definitions.hex_6a.hex_34.Def_FermiLeeYang_LYHam

set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- The field factor `Π_i (I − n_i + u_i n_i)` of one Trotter layer (the `n_i` commute, so the
order of the product is immaterial; it is taken in increasing `i`)
(arXiv:2609.23942v2, Eq. (26), p. 9). -/
def fieldFactor (N : ℕ) (u : Fin N → ℂ) : Op N :=
  ((List.finRange N).map fun i => (1 - num N i + u i • num N i)).prod

/-- The Trotterized partition function of a free-fermion Hamiltonian, Eq. (26):
`𝒵_ϵ(H₀, u) = Tr Π_{m=0}^{M−1} [e^{−ϵH₀} Π_i (I − n_i + u_{i,m} n_i)]`, the product over layers taken
left to right in increasing `m` (arXiv:2609.23942v2, Eq. (26), p. 9). -/
def trotterFree {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (ϵ : ℝ) (M : ℕ)
    (u : Fin N → Fin M → ℂ) : ℂ :=
  (((List.finRange M).map fun m =>
      NormedSpace.exp (-(ϵ : ℂ) • H0 A B) * fieldFactor N (fun i => u i m)).prod).trace

/-- `T_k = I + ϵ U_k r_k s_k` (arXiv:2609.23942v2, Section 3, p. 11). -/
def LYHam.T {N : ℕ} (d : LYHam N) (ϵ : ℝ) (k : Fin d.K) : Op N :=
  1 + ((ϵ * d.U k : ℝ) : ℂ) • ((d.r k).op * (d.s k).op)

/-- `Π_k T_k T_k†`, read as `Π_k (T_k T_k†)` in increasing `k`
(arXiv:2609.23942v2, Eq. (39), p. 11). -/
def LYHam.interFactor {N : ℕ} (d : LYHam N) (ϵ : ℝ) : Op N :=
  ((List.finRange d.K).map fun k => d.T ϵ k * (d.T ϵ k)ᴴ).prod

/-- The Trotterized partition function of an interacting Hamiltonian, Eq. (39):
`𝒵_ϵ(H, u) = Tr Π_m [e^{−ϵH₀} (Π_k T_k T_k†) Π_i (I − n_i + u_{i,m} n_i)]`, layers in increasing `m`
(arXiv:2609.23942v2, Eq. (39), p. 11). -/
def LYHam.trotter {N : ℕ} (d : LYHam N) (ϵ : ℝ) (M : ℕ) (u : Fin N → Fin M → ℂ) : ℂ :=
  (((List.finRange M).map fun m =>
      NormedSpace.exp (-(ϵ : ℂ) • H0 d.A d.B) * d.interFactor ϵ *
        fieldFactor N (fun i => u i m)).prod).trace

/-- The replacement (41): `[(1−y)I + c(1+y) X][(1−z)I + c(1+z) Y]` with `c = √(ϵU_k)`; it replaces
`T_k` with `(X, Y) = (r_k, s_k)` and `T_k†` with `(X, Y) = (s_k†, r_k†)`
(arXiv:2609.23942v2, Eq. (41), p. 12). -/
def repl {N : ℕ} (c : ℝ) (y z : ℂ) (X Y : Op N) : Op N :=
  ((1 - y) • (1 : Op N) + ((c : ℂ) * (1 + y)) • X) * ((1 - z) • (1 : Op N) + ((c : ℂ) * (1 + z)) • Y)

/-- The auxiliary polynomial `𝒵̃_ϵ(u, y, z)` of Section 3: `𝒵_ϵ(H, u)` of Eq. (39) with the occurrence
of `T_k` in layer `m` replaced by (41) with its own variables `(y m k, z m k)` and the occurrence of
`T_k†` in layer `m` replaced by the same expression in `s_k†, r_k†` with its own variables
`(y' m k, z' m k)` (arXiv:2609.23942v2, Eq. (41) and Lemma 6, p. 12). -/
def LYHam.trotterAux {N : ℕ} (d : LYHam N) (ϵ : ℝ) (M : ℕ) (u : Fin N → Fin M → ℂ)
    (y z y' z' : Fin M → Fin d.K → ℂ) : ℂ :=
  (((List.finRange M).map fun m =>
      NormedSpace.exp (-(ϵ : ℂ) • H0 d.A d.B) *
        ((List.finRange d.K).map fun k =>
            repl (Real.sqrt (ϵ * d.U k)) (y m k) (z m k) (d.r k).op (d.s k).op *
              repl (Real.sqrt (ϵ * d.U k)) (y' m k) (z' m k) ((d.s k).op)ᴴ ((d.r k).op)ᴴ).prod *
        fieldFactor N (fun i => u i m)).prod).trace

/-- The Nambu vector `ψ = (a_0, …, a_{N−1}, a_0†, …, a_{N−1}†)`, so that
`ψ† = (a_0†, …, a_{N−1}†, a_0, …, a_{N−1})` as in Eq. (29); index `Sum.inl i` is `a_i`, `Sum.inr i`
is `a_i†` (arXiv:2609.23942v2, Eq. (29), p. 10). -/
def nambu (N : ℕ) : Fin N ⊕ Fin N → Op N
  | Sum.inl i => ann N i
  | Sum.inr i => cre N i

/-- The quadratic fermion operator `½ ψ† K ψ = ½ Σ_{α,β} K_{αβ} ψ_α† ψ_β` of a `2N × 2N` matrix `K`
(arXiv:2609.23942v2, Eqs. (29), (43), pp. 10, 12). -/
def quad {N : ℕ} (K : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : Op N :=
  (1 / 2 : ℂ) • ∑ α, ∑ β, K α β • ((nambu N α)ᴴ * nambu N β)

/-- `τ = [[0, I], [I, 0]]`, the matrix with `ψ† = (τψ)` entrywise. -/
def tauSwap (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := fromBlocks 0 1 1 0

/-- `K` is BdG-symmetric: `K = −τ Kᵀ τ`. Exactly for these `K` the quadratic operator `½ψ†Kψ` has
single-particle matrix `e^K` (every quadratic operator is `½ψ†Kψ` for a unique such `K`). -/
def IsBdGSymm {N : ℕ} (K : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : Prop :=
  K = -(tauSwap N * Kᵀ * tauSwap N)

/-- The Bogoliubov–de Gennes matrix `Q = [[A, B], [B†, −A*]]` of Eq. (28) (`A*` the entrywise
complex conjugate) (arXiv:2609.23942v2, Eq. (28), p. 10). -/
def bdgQ {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  fromBlocks A B Bᴴ (-(A.map star))

/-- The metric `Γ = diag(+1_N, −1_N)` of Section 2 (arXiv:2609.23942v2, Eq. (35), p. 11). -/
def gammaMetric (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := fromBlocks 1 0 0 (-1)

/-- `E_m = diag({u_{i,m}}_i, 1_N)` (arXiv:2609.23942v2, p. 10). -/
def Eblk {N : ℕ} (u : Fin N → ℂ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  diagonal (Sum.elim u 1)

/-- `F_m = diag(1_N, {u_{i,m}}_i)` (arXiv:2609.23942v2, p. 10). -/
def Fblk {N : ℕ} (u : Fin N → ℂ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  diagonal (Sum.elim 1 u)

/-- The `M × M` block matrix `𝔇(u)` of Eq. (33), with `2N × 2N` blocks indexed by
`(m, α) ∈ Fin M × (Fin N ⊕ Fin N)`: diagonal blocks `F_m`, block `(m, m+1)` equal to `−W E_{m+1}` for
`m < M − 1`, block `(M−1, 0)` equal to `+W E_0`, zero elsewhere, `W = e^{−ϵQ}`. For `M = 1` the
corner block and the diagonal block are the same block and are added: `𝔇 = F_0 + W E_0`
(arXiv:2609.23942v2, Eq. (33), p. 10). -/
def frakD {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (ϵ : ℝ) (M : ℕ) (u : Fin N → Fin M → ℂ) :
    Matrix (Fin M × (Fin N ⊕ Fin N)) (Fin M × (Fin N ⊕ Fin N)) ℂ :=
  fun p q =>
    (if q.1 = p.1 then Fblk (fun i => u i p.1) p.2 q.2 else 0) +
      (if q.1.val = (p.1.val + 1) % M then
        (if p.1.val + 1 = M then (1 : ℂ) else -1) *
          (NormedSpace.exp (-(ϵ : ℂ) • bdgQ A B) * Eblk (fun i => u i q.1)) p.2 q.2
      else 0)

end FermiLeeYang


