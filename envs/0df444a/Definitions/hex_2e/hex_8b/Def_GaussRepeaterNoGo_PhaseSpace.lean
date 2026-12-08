-- Prove2me | Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace
-- name    : GaussRepeaterNoGo_PhaseSpace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:30.08583+00:00
-- url     : https://prove2.me/theorems/2e8bd813-211e-5740-b204-2e1a6a07b27d
-- title:
--   Phase-space helpers: direct sums on $A|B$, the attenuation $\mathrm{id}_A\otimes\mathcal A_\lambda$ on QCMs, $I_A\oplus S$, inverse on the support
-- statement:
--   A bipartite bosonic system $A|B$ has modes $A\sqcup B$ and quadratures $(x_1,p_1,\dots)$ in interleaved order. For matrices $P$ on the $A$ quadratures and $Q$ on the $B$ quadratures, $P\oplus Q$ is the block-diagonal matrix. The attenuation channel $\mathcal A_\lambda$ (transmissivity $\lambda$) acting on every mode of $B$ maps a QCM $V_{AB}$ to $(I_A\oplus\sqrt\lambda I_B)V_{AB}(I_A\oplus\sqrt\lambda I_B)+0_A\oplus(1-\lambda)I_B$ (p. 2: $V\mapsto\lambda V+(1-\lambda)I$). A matrix $S$ on $B$ acts on $A|B$ as $I_A\oplus S$; a vector $\delta$ on $B$ is extended by $0$ on $A$. The inverse on the support of a real symmetric matrix $D$ is $f(D)$ with $f(x)=x^{-1}$, $f(0)=0$ (the Moore–Penrose inverse; $D^{-1}$ when $D$ is invertible).
--
--   **Formalization Note** Quadratures are `InterleavedQuadrature I = I × Fin 2` (published); matrices are real. The QCM is normalised so that the vacuum is $I$; the printed $V_{jk}=\mathrm{Tr}[(R_jR_k+R_kR_j)\rho]-d_jd_k$ is read as the centred $\mathrm{Tr}[\{R_j-d_j,R_k-d_k\}\rho]$, as the attenuation rule requires. The support inverse is `cfc (·⁻¹)` (continuous functional calculus), and $0^{-1}=0$ in Lean gives exactly the inverse on the support for a symmetric matrix.
-- source:
--   arXiv:2606.05097v2, Preliminaries, p. 2; proofs of Lemmas 3 and 5, pp. 3-4

import Mathlib
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase

open scoped MatrixOrder ComplexOrder
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (Omega IsValidCov IsSymplectic zflip)

/-!
# Phase-space layer: quantum covariance matrices of bipartite bosonic systems

Ahmed, Smith, *No-Go Theorem for Gaussian Quantum Repeaters from Fractional Extendibility*,
arXiv:2606.05097v2, Preliminaries, p. 2; proofs of Lemmas 3-5, pp. 3-4.

Modes are indexed by a finite type `I`; quadratures by the published
`InterleavedQuadrature I = I × Fin 2` (`(j, 0) = x_j`, `(j, 1) = p_j`), the paper's ordering
`R = (x₁, p₁, …, x_N, p_N)ᵀ`. The symplectic form `Ω = [[0,1],[−1,0]]^{⊕N}` is the published
`GaussEITomo.Omega`; a QCM (real symmetric `V` with `V ≥ iΩ`) is the published
`GaussEITomo.IsValidCov` (stated there as `V + iΩ ≥ 0`, which for a real symmetric `V` is the
complex conjugate of `V − iΩ ≥ 0`, hence equivalent). The QCM is normalised so that the vacuum has
`V = I` (the attenuation rule `V ↦ ηV + (1 − η)I`, p. 2, forces this; the printed formula
`V_jk = Tr[(R_jR_k + R_kR_j)ρ] − d_jd_k` is read as the centred `Tr[{R_j − d_j, R_k − d_k}ρ]`).

A bipartite system `A|B` has modes `A ⊕ B`.

* `cplx M` — a real matrix viewed as a complex one.
* `dsum P Q` — the direct sum `P ⊕ Q` of a matrix on `A` quadratures and one on `B` quadratures
  (rectangular in general), the paper's `⊕`.
* `attenB λ V` — the QCM image of `id_A ⊗ A_λ` (attenuation channel of transmissivity `λ` on every
  mode of `B`): `(I_A ⊕ √λ I_B) V (I_A ⊕ √λ I_B) + 0_A ⊕ (1 − λ) I_B` (p. 2, proof of Lemma 3).
* `liftB S` — `I_A ⊕ S` for a matrix `S` on the `B` quadratures (a symplectic `S` is the Gaussian
  unitary `U_S` acting on `B`).
* `embedB δ` — a vector on the `B` quadratures, extended by `0` on `A`.
* `pinvSym D` — the inverse on the support (Moore–Penrose inverse) of a real symmetric matrix,
  `f(D)` for `f(x) = x⁻¹` (`0⁻¹ = 0`) by the continuous functional calculus; it is `D⁻¹` when `D` is
  invertible.
-/

namespace GaussRepeaterNoGo

/-- A real matrix as a complex matrix. -/
def cplx {m n : Type} (M : Matrix m n ℝ) : Matrix m n ℂ := M.map (fun x : ℝ => (x : ℂ))

/-- The direct sum `P ⊕ Q` of a matrix on the `A` quadratures and a matrix on the `B` quadratures,
as a matrix on the quadratures of `A ⊕ B` (zero off-diagonal blocks). -/
def dsum {R : Type} [Zero R] {A A' B B' : Type}
    (P : Matrix (A × Fin 2) (A' × Fin 2) R) (Q : Matrix (B × Fin 2) (B' × Fin 2) R) :
    Matrix ((A ⊕ B) × Fin 2) ((A' ⊕ B') × Fin 2) R :=
  fun a b =>
    match a.1, b.1 with
    | Sum.inl i, Sum.inl j => P (i, a.2) (j, b.2)
    | Sum.inr i, Sum.inr j => Q (i, a.2) (j, b.2)
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0

/-- `I_A ⊕ S`: the matrix `S` acting on the `B` quadratures, the identity on `A`. -/
def liftB {A B : Type} [DecidableEq A] (S : Matrix (B × Fin 2) (B × Fin 2) ℝ) :
    Matrix ((A ⊕ B) × Fin 2) ((A ⊕ B) × Fin 2) ℝ :=
  dsum (1 : Matrix (A × Fin 2) (A × Fin 2) ℝ) S

/-- QCM image of `id_A ⊗ A_λ`, the attenuation channel of transmissivity `λ` on every mode of `B`
(p. 2: `V ↦ λV + (1 − λ)I` on `B`): `(I_A ⊕ √λ I_B) V (I_A ⊕ √λ I_B) + 0_A ⊕ (1 − λ) I_B`. -/
noncomputable def attenB {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (lam : ℝ) (V : OscillatorCovariance (A ⊕ B)) : OscillatorCovariance (A ⊕ B) :=
  liftB (Real.sqrt lam • (1 : Matrix (B × Fin 2) (B × Fin 2) ℝ)) * V *
      liftB (Real.sqrt lam • (1 : Matrix (B × Fin 2) (B × Fin 2) ℝ)) +
    dsum (0 : Matrix (A × Fin 2) (A × Fin 2) ℝ) ((1 - lam) • (1 : Matrix (B × Fin 2) (B × Fin 2) ℝ))

/-- A vector on the `B` quadratures, extended by `0` on the `A` quadratures. -/
def embedB {A B : Type} (δ : B × Fin 2 → ℝ) : (A ⊕ B) × Fin 2 → ℝ :=
  fun a => match a.1 with
    | Sum.inl _ => 0
    | Sum.inr b => δ (b, a.2)

/-- The inverse on the support (Moore–Penrose inverse) of a real symmetric matrix, by the
continuous functional calculus with `x ↦ x⁻¹` (`0⁻¹ = 0` in Lean): it inverts `D` on its range
and vanishes on its kernel; for invertible `D` it is `D⁻¹`. -/
noncomputable def pinvSym {κ : Type} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℝ) :
    Matrix κ κ ℝ :=
  cfc (fun x : ℝ => x⁻¹) D

end GaussRepeaterNoGo


