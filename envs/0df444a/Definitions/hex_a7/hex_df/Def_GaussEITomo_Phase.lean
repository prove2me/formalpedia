-- Prove2me | Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
-- name    : GaussEITomo_Phase
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:56.854452+00:00
-- url     : https://prove2.me/theorems/a7dfcf40-a0e8-5555-9f96-6cb054f9a00d
-- title:
--   Symplectic form, valid covariance matrices, Williamson and Euler data, matrix norms (interleaved, vacuum $\mathbb 1$)
-- statement:
--   Quadratures of $n$ modes are ordered $\hat R=(\hat x_1,\hat p_1,\dots,\hat x_n,\hat p_n)^{\mathsf T}$ (S8) and covariance matrices are $V_{kl}=\mathrm{Tr}[\{\hat R_k-m_k,\hat R_l-m_l\}\rho]$ (S14), so the vacuum has $V=\mathbb 1$.
--
--   1. The symplectic form $\Omega=\bigoplus_{j=1}^n\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ (S10); $S$ is symplectic if $S\Omega S^{\mathsf T}=\Omega$, and symplectic orthogonal if moreover $SS^{\mathsf T}=\mathbb 1$.
--   2. $V$ is a valid covariance matrix if it is real symmetric and $V+i\Omega\ge0$ (S16).
--   3. $D=\bigoplus_j\mathrm{diag}(d_j,d_j)$ (S19); a Williamson decomposition of $V$ is $V=SDS^{\mathsf T}$ with $S$ symplectic and all $d_j>0$ (S18).
--   4. $Z=\bigoplus_j\mathrm{diag}(z_j,1/z_j)$ (S21) and $\mathbb 1_n\otimes Z$ with $Z=\mathrm{diag}(1,-1)$ (S29), which flips the sign of every momentum.
--   5. $V^{-1/2}=(\sqrt V)^{-1}$, $|A|=\sqrt{A^{\mathsf T}A}$, $\|A\|_1=\mathrm{Tr}|A|$ and $\|v\|_2=\sqrt{\sum_a v_a^2}$ (pp. 10-11).
--
--   **Formalization Note** Square roots of positive semidefinite matrices are Mathlib's continuous functional calculus `CFC.sqrt`. The operator norm $\|\cdot\|_\infty$ is the published `AgnGaussTomo.opNorm`.
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Sec. I, Eqs. (S10), (S16), (S18)-(S21), (S29), pp. 10-13, 15

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open scoped MatrixOrder ComplexOrder
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)

namespace GaussEITomo

/-!
# Phase-space linear algebra of `n` bosonic modes

Bittel, Mele, Eisert, Mele, *Energy-independent tomography of Gaussian states*,
arXiv:2508.14979v2, Sec. I (Notations and preliminaries), pp. 10-13.

Quadratures are indexed by the published `InterleavedQuadrature I = I × Fin 2`
(`(j, 0) = x̂_j`, `(j, 1) = p̂_j`), which is the paper's ordering
`R̂ = (x̂₁, p̂₁, …, x̂ₙ, p̂ₙ)ᵀ` (S8). Covariance matrices use the paper's convention
`V_kl = Tr[{R̂_k − m_k, R̂_l − m_l} ρ]` (S14), so the vacuum has `V = 𝟙`.

* `Omega` — the symplectic form `Ω = ⊕_j [[0, 1], [−1, 0]]` (S10).
* `IsSymplectic S` — `S Ω Sᵀ = Ω` (p. 13); `IsSymplecticOrthogonal O` — symplectic and `O Oᵀ = 𝟙`.
* `IsValidCov V` — `V` real symmetric with `V + iΩ ≥ 0` (S16), the uncertainty relation that
  characterises covariance matrices of states (p. 13).
* `pairDiag d` — `D = ⊕_j diag(d_j, d_j)` (S19); `IsWilliamsonDecomp V S d` — `V = S D Sᵀ`,
  `S` symplectic, every `d_j > 0` (S18)-(S19).
* `squeezeDiag z` — `Z = ⊕_j diag(z_j, 1/z_j)` (S21).
* `zflip` — `𝟙ₙ ⊗ Z` with `Z = diag(1, −1)` (S29): flips the sign of every momentum.
* `invSqrt V = V^{−1/2}`, `matAbs A = |A| = √(Aᵀ A)`, `trNorm A = ‖A‖₁ = Tr |A|`,
  `vnorm2 v = ‖v‖₂` (p. 10-11).

**Formalization Note.** Square roots of positive semidefinite real matrices are Mathlib's
`CFC.sqrt` (continuous functional calculus, `MatrixOrder`). `|A| = √(A†A)` is the paper's
definition (p. 10); for symmetric `A` it is `√(A²)`. The operator norm `‖·‖∞` is the published
`AgnGaussTomo.opNorm`.
-/

/-- The symplectic form `Ω = ⊕_{j} [[0, 1], [−1, 0]]` in the interleaved ordering (S10). -/
def Omega (I : Type) [DecidableEq I] : Matrix (InterleavedQuadrature I) (InterleavedQuadrature I) ℝ :=
  fun a b => if a.1 = b.1 then
    (if a.2 = 0 ∧ b.2 = 1 then 1 else if a.2 = 1 ∧ b.2 = 0 then -1 else 0) else 0

/-- `S ∈ Sp(2n)`: `S Ω Sᵀ = Ω` (p. 10, p. 13). -/
def IsSymplectic {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix (InterleavedQuadrature I) (InterleavedQuadrature I) ℝ) : Prop :=
  S * Omega I * S.transpose = Omega I

/-- `O ∈ O(2n) ∩ Sp(2n)`: a symplectic orthogonal matrix (passive transformation, p. 14). -/
def IsSymplecticOrthogonal {I : Type} [Fintype I] [DecidableEq I]
    (O : Matrix (InterleavedQuadrature I) (InterleavedQuadrature I) ℝ) : Prop :=
  IsSymplectic O ∧ O * O.transpose = 1

/-- A valid covariance matrix: real symmetric with `V + iΩ ≥ 0` (S16), p. 13. -/
def IsValidCov {I : Type} [Fintype I] [DecidableEq I] (V : OscillatorCovariance I) : Prop :=
  V.transpose = V ∧
    (V.map (fun x : ℝ => (x : ℂ)) + Complex.I • (Omega I).map (fun x : ℝ => (x : ℂ))).PosSemidef

/-- `D = ⊕_j diag(d_j, d_j)` (S19): the Williamson diagonal in the interleaved ordering. -/
def pairDiag {I : Type} [DecidableEq I] (d : I → ℝ) :
    Matrix (InterleavedQuadrature I) (InterleavedQuadrature I) ℝ :=
  Matrix.diagonal (fun a => d a.1)

/-- A Williamson decomposition `V = S D Sᵀ` with `S` symplectic and `D = ⊕_j diag(d_j, d_j)`,
`d_j > 0` (S18)-(S19), p. 13. -/
def IsWilliamsonDecomp {I : Type} [Fintype I] [DecidableEq I]
    (V S : Matrix (InterleavedQuadrature I) (InterleavedQuadrature I) ℝ) (d : I → ℝ) : Prop :=
  IsSymplectic S ∧ (∀ j, 0 < d j) ∧ V = S * pairDiag d * S.transpose

/-- `Z = ⊕_j diag(z_j, 1/z_j)` (S21), the squeezing matrix of an Euler decomposition. -/
noncomputable def squeezeDiag {I : Type} [DecidableEq I] (z : I → ℝ) :
    Matrix (InterleavedQuadrature I) (InterleavedQuadrature I) ℝ :=
  Matrix.diagonal (fun a => if a.2 = 0 then z a.1 else (z a.1)⁻¹)

/-- `𝟙ₙ ⊗ Z` with `Z = diag(1, −1)` (S29): flips the sign of every momentum quadrature. -/
def zflip (I : Type) [DecidableEq I] :
    Matrix (InterleavedQuadrature I) (InterleavedQuadrature I) ℝ :=
  Matrix.diagonal (fun a => if a.2 = 0 then 1 else -1)

/-- `V^{−1/2}`: the inverse of the positive square root (for positive definite `V`). -/
noncomputable def invSqrt {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (CFC.sqrt V)⁻¹

/-- The matrix absolute value `|A| = √(Aᵀ A)` (p. 10). -/
noncomputable def matAbs {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  CFC.sqrt (A.transpose * A)

/-- The trace norm `‖A‖₁ = Tr |A|` of a real matrix (p. 11). -/
noncomputable def trNorm {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : ℝ :=
  (matAbs A).trace

/-- The Euclidean norm `‖v‖₂ = √(∑ v_a²)` (p. 11). -/
noncomputable def vnorm2 {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ a, v a ^ 2)

end GaussEITomo


