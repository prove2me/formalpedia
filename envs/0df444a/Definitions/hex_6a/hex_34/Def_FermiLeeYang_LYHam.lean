-- Prove2me | Definitions.hex_6a.hex_34.Def_FermiLeeYang_LYHam
-- name    : FermiLeeYang_LYHam
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:48.301437+00:00
-- url     : https://prove2.me/theorems/6a3431b3-0dcc-5efa-9156-d74eafe6d4d0
-- title:
--   Definition 1: the set $\mathcal Q$ of $q^\pm_{v,w}$, fermionic Lee-Yang Hamiltonians $H=H_0+V$, $\mathcal Z(h)$, $\lambda_{\max}$, spectral gap
-- statement:
--   For a sign $\sigma$ and modes $v,w$: $q^\sigma_{v,w}=\tfrac12(I-n(v)-n(w))+\tfrac{\sigma}2(a^\dagger(v)a^\dagger(w)-a(w)a(v))$ (Eq. (1)). An element of $\mathcal Q$ (`QOp N`) is a sign $\pm$ with an orthonormal pair $(v,w)$. $H_0(A,B)=\sum_{ij}A_{ij}a_i^\dagger a_j+\tfrac12\sum_{ij}(B_{ij}a_i^\dagger a_j^\dagger+\bar B_{ij}a_ja_i)$ (Eq. (2b)) and $V=-\sum_kU_k(r_ks_k+s_k^\dagger r_k^\dagger)$ (Eq. (2c)), with no conditions built in. **Definition 1** (`LYHam N`): $A=A^\dagger\succeq0$, $B=-B^T$, finitely many terms with $U_k\ge0$ and $r_k,s_k\in\mathcal Q$; $H=H_0+V$. The partition function of $H$ in the field $hF$ is $\mathrm{Tr}\exp(-\beta(H+hF))$ for complex $h$ (matrix exponential); with $F=\sum_in_i$ it is $\mathcal Z(h)$ of Eq. (5). $\lambda_{\max}(A)$ is the largest eigenvalue of a Hermitian $A$ ($0$ when $N=0$). `HasGroundGap H δ`: there are $E_0$ and $\psi_0\ne0$ with $H\psi_0=E_0\psi_0$ such that every eigenvector with a real eigenvalue $E<E_0+\delta$ is a multiple of $\psi_0$; for Hermitian $H$ and $\delta>0$ this is a simple lowest eigenvalue with every other eigenvalue $\ge E_0+\delta$.
--
--   **Formalization Note** The three side conditions of Definition 1 are fields of the structure, so a `LYHam` is exactly a member of the class. $\lambda_{\max}$ at $N=0$ is irrelevant: there $\mathcal Q$ is empty and $\mathcal Z\equiv1$.
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Eq. (1), Definition 1, Eq. (5), Theorem 3, pp. 2-3

import Definitions.hex_bd.hex_7c.Def_FermiLeeYang_Fock

set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- The operator `q^σ_{v,w} = ½(I − n(v) − n(w)) + σ·½(a†(v)a†(w) − a(w)a(v))` of Eq. (1), for a
sign `σ` (the paper uses `σ = ±1`) and modes `v, w ∈ ℂ^N`
(arXiv:2609.23942v2, Eq. (1), p. 2). -/
def qop {N : ℕ} (σ : ℂ) (v w : Fin N → ℂ) : Op N :=
  (1 / 2 : ℂ) • (1 - numV v - numV w) + (σ / 2) • (creV v * creV w - annV w * annV v)

/-- An element of the set `𝒬` of Eq. (1): a sign (`true` = `+`, `false` = `−`) and an orthonormal
pair of modes `(v, w)` (`‖v‖ = ‖w‖ = 1`, `⟨v, w⟩ = 0`). Orthogonality is imposed only between the
two modes of one element (arXiv:2609.23942v2, Section 1.1, p. 2). -/
structure QOp (N : ℕ) where
  /-- the sign: `true` for `q⁺`, `false` for `q⁻` -/
  plus : Bool
  /-- the first mode `v` -/
  v : Fin N → ℂ
  /-- the second mode `w` -/
  w : Fin N → ℂ
  norm_v : star v ⬝ᵥ v = 1
  norm_w : star w ⬝ᵥ w = 1
  orth : star v ⬝ᵥ w = 0

/-- The sign `±1` of an element of `𝒬`. -/
def QOp.sign {N : ℕ} (q : QOp N) : ℂ := if q.plus then 1 else -1

/-- The Fock operator `q^±_{v,w}` of an element of `𝒬`. -/
def QOp.op {N : ℕ} (q : QOp N) : Op N := qop q.sign q.v q.w

/-- The free-fermion (quadratic) Hamiltonian of Eq. (2b):
`H₀ = Σ_{i,j} A_ij a_i†a_j + ½ Σ_{i,j} (B_ij a_i†a_j† + B*_ij a_j a_i)`
(arXiv:2609.23942v2, Eq. (2b), p. 2). No condition on `A`, `B` is built in. -/
def H0 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : Op N :=
  (∑ i, ∑ j, A i j • (cre N i * ann N j)) +
    (1 / 2 : ℂ) • ∑ i, ∑ j, (B i j • (cre N i * cre N j) + star (B i j) • (ann N j * ann N i))

/-- The interaction of Eq. (2c): `V = −Σ_k U_k (r_k s_k + s_k† r_k†)` for finitely many terms
`k : Fin K` (arXiv:2609.23942v2, Eq. (2c), p. 2). No sign condition on `U` is built in. -/
def Vint {N K : ℕ} (U : Fin K → ℝ) (r s : Fin K → QOp N) : Op N :=
  -∑ k, (U k : ℂ) • ((r k).op * (s k).op + ((s k).op)ᴴ * ((r k).op)ᴴ)

/-- **Definition 1** (fermionic Lee-Yang Hamiltonians). The data of `H = H₀ + V`:
a positive-semidefinite hopping matrix `A = A† ⪰ 0`, an antisymmetric pairing matrix `B = −Bᵀ`,
finitely many interaction terms `k : Fin K` with couplings `U_k ≥ 0` and arbitrary `r_k, s_k ∈ 𝒬`
(arXiv:2609.23942v2, Definition 1, p. 2). -/
structure LYHam (N : ℕ) where
  /-- the hopping matrix `A` -/
  A : Matrix (Fin N) (Fin N) ℂ
  /-- the pairing matrix `B` -/
  B : Matrix (Fin N) (Fin N) ℂ
  /-- the number of interaction terms -/
  K : ℕ
  /-- the couplings `U_k` -/
  U : Fin K → ℝ
  /-- the operators `r_k ∈ 𝒬` -/
  r : Fin K → QOp N
  /-- the operators `s_k ∈ 𝒬` -/
  s : Fin K → QOp N
  A_psd : A.PosSemidef
  B_antisymm : Bᵀ = -B
  U_nonneg : ∀ k, 0 ≤ U k

/-- The Hamiltonian `H = H₀ + V` of Definition 1. -/
def LYHam.H {N : ℕ} (d : LYHam N) : Op N := H0 d.A d.B + Vint d.U d.r d.s

/-- The partition function `Tr exp(−β(H + h F))` of a Hamiltonian `H` in the field `h F`, for complex
`h` (the matrix exponential of a non-Hermitian matrix when `h ∉ ℝ`); with `F = Σ_i n_i` it is
`𝒵(h)` of Eq. (5) (arXiv:2609.23942v2, Eq. (5), p. 3). -/
def partitionFn {N : ℕ} (β : ℝ) (H F : Op N) (h : ℂ) : ℂ :=
  (NormedSpace.exp (-(β : ℂ) • (H + h • F))).trace

/-- The largest eigenvalue `λ_max(A)` of a Hermitian matrix (`0` when there are no modes). -/
def lamMax {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) : ℝ :=
  ⨆ i, hA.eigenvalues i

/-- `H` has a nondegenerate ground state with a spectral gap at least `δ` above it: there are an
energy `E₀` and an eigenvector `ψ₀ ≠ 0` with `H ψ₀ = E₀ ψ₀`, and every eigenvector of `H` with a real
eigenvalue `E < E₀ + δ` is a multiple of `ψ₀`. For Hermitian `H` and `δ > 0` this says: the lowest
eigenvalue `E₀` is simple and every other eigenvalue is `≥ E₀ + δ`
(arXiv:2609.23942v2, Theorem 3, p. 3). -/
def HasGroundGap {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (δ : ℝ) : Prop :=
  ∃ (E₀ : ℝ) (ψ₀ : ι → ℂ), ψ₀ ≠ 0 ∧ H *ᵥ ψ₀ = (E₀ : ℂ) • ψ₀ ∧
    ∀ (E : ℝ) (ψ : ι → ℂ), ψ ≠ 0 → H *ᵥ ψ = (E : ℂ) • ψ → E < E₀ + δ → ∃ c : ℂ, ψ = c • ψ₀

end FermiLeeYang


