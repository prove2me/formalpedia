-- Prove2me | Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace
-- name    : WolfBosonicCap_PhaseSpace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:24.129318+00:00
-- url     : https://prove2.me/theorems/435ebb17-6b66-521a-863e-00a74fa41a14
-- title:
--   Bosonic modes, phase space, Weyl operators $W_\xi=e^{i\xi\cdot R}$ and characteristic functions
-- statement:
--   A system of $N$ bosonic modes, labelled by a finite set $M$, has canonical operators $R=(Q_1,P_1,\dots,Q_N,P_N)$ with $[R_k,R_l]=i\sigma_{kl}$, where
--   $$\sigma=\bigoplus_{j=1}^N\begin{pmatrix}0&1\\-1&0\end{pmatrix}.$$
--   Its Hilbert space is the Fock space $\ell^2(\mathbb N^M)$, and operators are given by their matrices $\langle m|A|m'\rangle$ in the occupation-number basis, with no cutoff.
--
--   1. **Phase space.** The coordinates are $\mathrm{Phase}(M)=M\times\{0,1\}$, with $(j,0)\leftrightarrow Q_j$ and $(j,1)\leftrightarrow P_j$. The matrix $\Lambda=\mathrm{diag}(1,-1,1,-1,\dots)$ is $+1$ on positions and $-1$ on momenta.
--   2. **Weyl operators.** For $\xi\in\mathbb R^{2N}$, $W_\xi=e^{i\xi\cdot R}=\bigotimes_j D(z_j)$ with $z_j=(-\xi_{P_j}+i\xi_{Q_j})/\sqrt2$ and $D(z)=\exp(za^\dagger-\bar za)$. Since $Q=(a+a^\dagger)/\sqrt2$ and $P=(a-a^\dagger)/(i\sqrt2)$, this gives $i(\xi_QQ+\xi_PP)=za^\dagger-\bar za$. The Fock matrix of $D(z)$ is the published normal-ordered formula.
--   3. **Characteristic function.** $\chi_\rho(\xi)=\operatorname{tr}[\rho W_\xi]=\sum_m\sum_{m'}\rho_{mm'}(W_\xi)_{m'm}$.
--   4. **Gaussian characteristic function.** $\exp(i\xi\cdot d-\tfrac14\,\xi\cdot\Gamma\xi)$, the right-hand side of Eq. (1).
--
--   **Formalization Note** Operators are `Matrix (M → ℕ) (M → ℕ) ℂ`. The trace is written as an iterated `tsum`; for trace-class $\rho$ and bounded $W_\xi$ both series converge absolutely.
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, Preliminaries, p. 1 (Weyl operators, characteristic function, Eq. (1)); p. 2 (Λ)

import Mathlib
import Definitions.hex_27.hex_8c.Def_QAlgorithms_Papers_Independent_Dependency50_P39

/-!
# Bosonic modes, phase space, Weyl operators and characteristic functions

Wolf, Pérez-García, Giedke, *Quantum Capacities of Bosonic Channels*, arXiv:quant-ph/0606132v1,
Preliminaries, p. 1 (PDF p. 1), Eq. (1).

A system of finitely many bosonic modes, labelled by a finite type `M`, is modelled on the Fock
space `ℓ²(M → ℕ)` (occupation-number basis `|m⟩`, no cutoff); operators are their coefficient
arrays `Matrix (M → ℕ) (M → ℕ) ℂ`.

* `Phase M = M × Fin 2`: phase-space coordinates, `(j, 0)` the position `Q_j` and `(j, 1)` the
  momentum `P_j` of mode `j`, so `R = (Q₁, P₁, …, Q_N, P_N)`.
* `symplecticForm M = σ = ⊕ⱼ (0 1; −1 0)`, the matrix with `[R_k, R_l] = iσ_kl`.
* `lam M = Λ = diag(1, −1, 1, −1, …)` (p. 2, Eq. (4)).
* `weyl ξ = W_ξ = e^{iξ·R}`, `ξ ∈ ℝ^{2N}`, written as the product over modes of the published
  Fock-basis displacement matrices `⟨m|D(z)|n⟩` (`Dependency50.P39.displacementMatrix`),
  `D(z) = exp(z a† − z̄ a)`: with `Q = (a + a†)/√2`, `P = (a − a†)/(i√2)` one has
  `i(ξ_Q Q + ξ_P P) = z a† − z̄ a` for `z = (−ξ_P + i ξ_Q)/√2`.
* `traceMul ρ A = tr[ρA] = ∑ᵢ ∑ⱼ ρᵢⱼ Aⱼᵢ` and `charFun ρ ξ = χ_ρ(ξ) = tr[ρ W_ξ]`.
* `gaussChar d Γ ξ = exp(iξ·d − ¼ ξ·Γξ)`, the right-hand side of Eq. (1).
-/

noncomputable section

open scoped ComplexConjugate

namespace WolfBosonicCap

attribute [local instance] Classical.propDecidable

/-- Fock-basis labels (occupation numbers) of the modes `M`. -/
abbrev Fock (M : Type) := M → ℕ

/-- Operators (coefficient arrays in the Fock basis) on the Fock space of the modes `M`. -/
abbrev Op (M : Type) := Matrix (Fock M) (Fock M) ℂ

/-- Phase-space coordinates of the modes `M`: `(j, 0) ↦ Q_j`, `(j, 1) ↦ P_j`. -/
abbrev Phase (M : Type) := M × Fin 2

/-- The single-mode symplectic matrix `(0 1; −1 0)`. -/
def sigma2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The symplectic matrix `σ = ⊕ⱼ (0 1; −1 0)` of the modes `M`: `[R_k, R_l] = iσ_kl`. -/
def symplecticForm (M : Type) : Matrix (Phase M) (Phase M) ℝ :=
  fun p q => if p.1 = q.1 then sigma2 p.2 q.2 else 0

/-- `Λ = diag(1, −1, 1, −1, …)`: `+1` on positions, `−1` on momenta (p. 2). -/
def lam (M : Type) : Matrix (Phase M) (Phase M) ℝ :=
  Matrix.diagonal (fun p => if p.2 = 0 then 1 else -1)

/-- The complex amplitude `z_j = (−ξ_{P_j} + i ξ_{Q_j})/√2` of mode `j`, so that
`i(ξ_{Q_j} Q_j + ξ_{P_j} P_j) = z_j a_j† − z̄_j a_j`. -/
def modeAmplitude {M : Type} (ξ : Phase M → ℝ) (j : M) : ℂ :=
  ⟨-ξ (j, 1) / Real.sqrt 2, ξ (j, 0) / Real.sqrt 2⟩

/-- The Weyl displacement operator `W_ξ = e^{iξ·R}` on the Fock space of the modes `M`:
`⟨m|W_ξ|m'⟩ = ∏ⱼ ⟨mⱼ|D(z_j)|m'ⱼ⟩`. -/
def weyl {M : Type} [Fintype M] (ξ : Phase M → ℝ) : Op M :=
  fun m m' => ∏ j, QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix
    (modeAmplitude ξ j) (m j) (m' j)

/-- `tr[ρA] = ∑ᵢ (ρA)ᵢᵢ = ∑ᵢ ∑ⱼ ρᵢⱼ Aⱼᵢ` (for trace-class `ρ` and bounded `A` the inner series and
the diagonal series converge absolutely). -/
def traceMul {I : Type} (ρ A : Matrix I I ℂ) : ℂ := ∑' i, ∑' j, ρ i j * A j i

/-- The characteristic function `χ_ρ(ξ) = tr[ρ W_ξ]` (p. 1). -/
def charFun {M : Type} [Fintype M] (ρ : Op M) (ξ : Phase M → ℝ) : ℂ := traceMul ρ (weyl ξ)

/-- The Gaussian characteristic function `exp(iξ·d − ¼ ξ·Γξ)` of Eq. (1). -/
def gaussChar {M : Type} [Fintype M] (d : Phase M → ℝ) (Γ : Matrix (Phase M) (Phase M) ℝ)
    (ξ : Phase M → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ξ ⬝ᵥ d : ℝ) : ℂ) - (1 / 4 : ℂ) * ((ξ ⬝ᵥ Γ.mulVec ξ : ℝ) : ℂ))

end WolfBosonicCap


