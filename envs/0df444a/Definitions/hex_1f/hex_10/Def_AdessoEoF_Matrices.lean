-- Prove2me | Definitions.hex_1f.hex_10.Def_AdessoEoF_Matrices
-- name    : AdessoEoF_Matrices
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:47.377481+00:00
-- url     : https://prove2.me/theorems/1f107acb-7e68-5cd8-a7ce-da284f0b9dce
-- title:
--   Density matrices, von Neumann entropy, Schmidt decompositions and the entanglement of formation
-- statement:
--   A separable Hilbert space is $\ell^2(\iota)$ for a countable basis $\iota$; vectors are coefficient functions and operators are matrices in that basis. For a bipartite system the basis is $\iota_A\times\iota_B$.
--
--   1. A **density matrix** is a matrix all of whose finite principal submatrices are positive semidefinite and whose diagonal sums to $1$ (a positive trace-class operator of trace one).
--   2. The **von Neumann entropy** is $S(\rho)=-\sum_l\lambda_l\ln\lambda_l$ over the eigenvalues of a spectral decomposition $\rho=\sum_l\lambda_l|u_l\rangle\langle u_l|$, valued in $[0,\infty]$.
--   3. The partial traces $\rho_A=\mathrm{Tr}_B\rho$, $\rho_B=\mathrm{Tr}_A\rho$, and the **entanglement entropy** $E(\psi)=S(\mathrm{Tr}_B|\psi\rangle\langle\psi|)$ of a bipartite pure vector.
--   4. A **Schmidt decomposition** $C_{ik}=\sum_l c_l\,u_l(i)\,v_l(k)$ of a coefficient operator, $c_l\ge0$, with orthonormal families on the support.
--   5. The **entanglement of formation** (Eq. (1))
--
--   $$
--   E_F(\rho)=\inf\Big\{\sum_j p_jE(\psi_j)\;:\;\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|\Big\},
--   $$
--
--   the infimum over all countable pure-state decompositions with probability weights and unit vectors (non-Gaussian, any energy), valued in $[0,\infty]$.
--
--   **Formalization Note** The entropy uses a spectral decomposition chosen by `Classical.choose`; the value is independent of the choice. Finite ensembles are padded with zero weights.
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Eq. (1), p. 1; Sec. S1, Eqs. (S1)-(S3), p. 7

import Mathlib

open scoped ENNReal ComplexConjugate ComplexOrder

namespace AdessoEoF

/-!
# Vectors, density operators, entropies and the entanglement of formation in a basis

G. Adesso, *Optimality of Gaussian Entanglement of Formation*, arXiv:2608.01909v3,
Eq. (1), p. 1; Sec. S1, Eqs. (S1)–(S3), p. 7; Sec. S10, p. 19.

A separable Hilbert space is `ℓ²(ι)` for a countable index set `ι` (for bosonic modes, the Fock
basis: `ι` = occupation numbers). Vectors are coefficient functions `ψ : ι → ℂ`; operators are
their matrices `ρ : ι → ι → ℂ` in that basis (`ρ i j = ⟨i|ρ|j⟩`). For a bipartite system the
index set is a product `ιA × ιB` (`|i⟩_A |k⟩_B`).

* `IsUnitVec ψ`: `∑ᵢ |ψᵢ|² = 1`.
* `pureMat ψ = |ψ⟩⟨ψ|`.
* `IsDensity ρ`: every finite principal submatrix of `ρ` is positive semidefinite and
  `∑ᵢ ρᵢᵢ = 1`. This is exactly a positive trace-class operator of trace one on `ℓ²(ι)`
  (a matrix all of whose finite sections are positive semidefinite, with summable diagonal, is
  the matrix of a positive trace-class operator, and conversely).
* `IsSpectral ρ λ u`: `ρ = ∑ₗ λₗ |uₗ⟩⟨uₗ|` with `λₗ ≥ 0` and the `uₗ` with `λₗ ≠ 0`
  orthonormal (a spectral decomposition on the support).
* `vnEntropy ρ = −∑ₗ λₗ ln λₗ` (nats) over the eigenvalues of a spectral decomposition, in `ℝ≥0∞`.
* `ptraceA`, `ptraceB`: partial traces `ρ_B = Tr_A ρ`, `ρ_A = Tr_B ρ`.
* `entEntropy ψ = S(Tr_B |ψ⟩⟨ψ|)`, the entanglement entropy `E(ψ)` of a bipartite pure vector
  (Eq. (1), (S2)): the entropy of the reduced state on `A` (equal to that on `B`).
* `IsSchmidt C c u v`: `C_{ik} = ∑ₗ cₗ uₗ(i) vₗ(k)` with `cₗ ≥ 0` and orthonormal families on
  the support (a singular-value / Schmidt decomposition of the coefficient operator `C`, Eq. (S1)).
* `IsPureDecomp ρ p ψ`: `ρ = ∑ₖ pₖ |ψₖ⟩⟨ψₖ|`, a countable pure-state decomposition with
  probability weights and unit vectors.
* `EF ρ = inf ∑ₖ pₖ E(ψₖ)` over all countable pure-state decompositions (Eq. (1)), in `[0, ∞]`.

**Formalization Note.** The entropy is defined through a spectral decomposition chosen with
`Classical.choose`; the value does not depend on the choice, because the nonzero `λₗ` of any
decomposition of the stated form are exactly the nonzero eigenvalues of `ρ` with multiplicity, and
the sum of nonnegative terms is invariant under reindexing and zero padding. Every density matrix
has such a decomposition (compact self-adjoint spectral theorem). The decompositions in `EF` are
indexed by `ℕ` (finite ensembles are padded with zero weights); components are arbitrary unit
vectors (non-Gaussian, any energy), as in Eq. (1).
-/

variable {ι ιA ιB : Type*}

/-- `ψ` is a unit vector of `ℓ²(ι)`: `∑ᵢ |ψᵢ|² = 1`. -/
def IsUnitVec (ψ : ι → ℂ) : Prop := HasSum (fun i => ‖ψ i‖ ^ 2) 1

/-- The matrix of `|ψ⟩⟨ψ|`. -/
def pureMat (ψ : ι → ℂ) : ι → ι → ℂ := fun i j => ψ i * conj (ψ j)

/-- `ρ` is (the matrix of) a density operator on `ℓ²(ι)`: all finite principal submatrices are
positive semidefinite and the diagonal sums to one. -/
def IsDensity (ρ : ι → ι → ℂ) : Prop :=
  (∀ s : Finset ι, (Matrix.of fun i j : s => ρ i j).PosSemidef) ∧
    HasSum (fun i => (ρ i i).re) 1

/-- The family `u` is orthonormal on the indices `l` with `w l ≠ 0`. -/
def IsOrthonormalOn (w : ℕ → ℝ) (u : ℕ → ι → ℂ) : Prop :=
  ∀ l l', w l ≠ 0 → w l' ≠ 0 →
    HasSum (fun i => conj (u l i) * u l' i) (if l = l' then 1 else 0)

/-- `ρ = ∑ₗ λₗ |uₗ⟩⟨uₗ|` with `λₗ ≥ 0` and the `uₗ` (`λₗ ≠ 0`) orthonormal. -/
def IsSpectral (ρ : ι → ι → ℂ) (lam : ℕ → ℝ) (u : ℕ → ι → ℂ) : Prop :=
  (∀ l, 0 ≤ lam l) ∧ IsOrthonormalOn lam u ∧
    ∀ i j, HasSum (fun l => (lam l : ℂ) * u l i * conj (u l j)) (ρ i j)

open Classical in
/-- The von Neumann entropy `S(ρ) = −Tr ρ ln ρ = −∑ₗ λₗ ln λₗ` in nats, computed from a spectral
decomposition, in `ℝ≥0∞` (`∞` if no spectral decomposition exists, which does not happen for a
density matrix). -/
noncomputable def vnEntropy (ρ : ι → ι → ℂ) : ℝ≥0∞ :=
  if h : ∃ lam : ℕ → ℝ, ∃ u : ℕ → ι → ℂ, IsSpectral ρ lam u then
    ∑' l, ENNReal.ofReal (Real.negMulLog (h.choose l))
  else ⊤

/-- Partial trace over `B`: `(Tr_B ρ)_{i i'} = ∑ₖ ρ_{(i,k),(i',k)}`. -/
noncomputable def ptraceB (ρ : ιA × ιB → ιA × ιB → ℂ) : ιA → ιA → ℂ :=
  fun i i' => ∑' k, ρ (i, k) (i', k)

/-- Partial trace over `A`: `(Tr_A ρ)_{k k'} = ∑ᵢ ρ_{(i,k),(i,k')}`. -/
noncomputable def ptraceA (ρ : ιA × ιB → ιA × ιB → ℂ) : ιB → ιB → ℂ :=
  fun k k' => ∑' i, ρ (i, k) (i, k')

/-- The entanglement entropy `E(ψ) = S(ρ_A)`, `ρ_A = Tr_B |ψ⟩⟨ψ|`, of a bipartite pure vector
(Eq. (1), (S2)), in nats, in `ℝ≥0∞`. -/
noncomputable def entEntropy (ψ : ιA × ιB → ℂ) : ℝ≥0∞ := vnEntropy (ptraceB (pureMat ψ))

/-- A Schmidt (singular-value) decomposition `C_{ik} = ∑ₗ cₗ uₗ(i) vₗ(k)` of a coefficient
operator `C`, with `cₗ ≥ 0` and `(uₗ)`, `(vₗ)` orthonormal on the support of `c`. -/
def IsSchmidt (C : ιA → ιB → ℂ) (c : ℕ → ℝ) (u : ℕ → ιA → ℂ) (v : ℕ → ιB → ℂ) : Prop :=
  (∀ l, 0 ≤ c l) ∧ IsOrthonormalOn c u ∧ IsOrthonormalOn c v ∧
    ∀ i k, HasSum (fun l => (c l : ℂ) * u l i * v l k) (C i k)

/-- A countable pure-state decomposition `ρ = ∑ₖ pₖ |ψₖ⟩⟨ψₖ|` (Eq. (1)): probability weights and
unit vectors. -/
def IsPureDecomp (ρ : ι → ι → ℂ) (p : ℕ → ℝ) (ψ : ℕ → ι → ℂ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧ (∀ k, IsUnitVec (ψ k)) ∧
    ∀ i j, HasSum (fun k => (p k : ℂ) * ψ k i * conj (ψ k j)) (ρ i j)

/-- The entanglement of formation `E_F(ρ) = inf ∑ₖ pₖ E(ψₖ)` over all countable pure-state
decompositions of the bipartite state `ρ` (Eq. (1)), in `[0, ∞]`. -/
noncomputable def EF (ρ : ιA × ιB → ιA × ιB → ℂ) : ℝ≥0∞ :=
  ⨅ (p : ℕ → ℝ) (ψ : ℕ → ιA × ιB → ℂ) (_ : IsPureDecomp ρ p ψ),
    ∑' k, ENNReal.ofReal (p k) * entEntropy (ψ k)

end AdessoEoF


