-- Prove2me | Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
-- name    : DepolGaussian_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:35.146491+00:00
-- url     : https://prove2.me/theorems/bd55e643-24d1-518f-86a6-f12c8d9a48c4
-- title:
--   Operators on $\ell^2(\iota)$: trace norm, ampliation, quantum channels, diamond norm, von Neumann entropy (bits) and coherent information
-- statement:
--   An operator on the separable Hilbert space $\ell^2(\iota)$ (orthonormal basis $|i\rangle$, $\iota$ finite or countably infinite, e.g. the Fock basis $\iota=\mathbb N$) is given by its matrix $A_{ij}=\langle i|A|j\rangle$.
--
--   - The **trace norm** $\|A\|_1\in[0,\infty]$ is the supremum over finite sets $s$ of the trace norms $\|P_sAP_s\|_1=\max_U|\operatorname{Tr}(UP_sAP_s)|$ of the finite compressions; for a trace-class operator it is $\operatorname{Tr}\sqrt{A^\dagger A}$ (unhalved).
--   - For a map $\Phi$ from operators on a finite-dimensional $\mathbb C^\kappa$ to operators on $\ell^2(\iota)$, the **ampliation** $(\mathrm{id}_R\otimes\Phi)(X)_{(r,i),(r',j)}=\sum_{k,k'}X_{(r,k),(r',k')}\,\Phi(|k\rangle\langle k'|)_{ij}$.
--   - A **state** on a finite-dimensional system is a positive semidefinite matrix of trace one; a **quantum channel** between finite-dimensional systems is a linear, trace-preserving, completely positive map ($\mathrm{id}_{\mathbb C^r}\otimes\Phi$ positive for every $r$).
--   - The **diamond norm** of a map with finite-dimensional input is $\|\Phi\|_\diamond=\sup_r\sup_{\|X\|_1\le1}\|(\mathrm{id}_{\mathbb C^r}\otimes\Phi)(X)\|_1\in[0,\infty]$ (unhalved).
--   - The **von Neumann entropy** $S(\rho)=-\operatorname{Tr}\rho\log_2\rho=\sum_i-\lambda_i\log_2\lambda_i\in[0,\infty]$ (bits), read off a spectral decomposition $\rho=\sum_i\lambda_i|e_i\rangle\langle e_i|$.
--   - The **coherent information** of $\rho=\operatorname{Tr}_R|\psi\rangle\langle\psi|$ through $\Phi$ is $I_c(\rho,\Phi)=S(B)-S(RB)$, $S(B)=S(\Phi(\rho))$, $S(RB)=S((\mathrm{id}_R\otimes\Phi)(|\psi\rangle\langle\psi|))$, evaluated on the purification $\psi$ (Eq. (I.10) and the remark after it).
--
--   **Formalization Note** Trace norm, diamond norm and entropy take values in $[0,\infty]$, so an unbounded supremum is $\infty$, never a junk $0$. `cohInfo` subtracts the real parts of the two entropies; every theorem that uses it with an infinite-dimensional output asserts that both entropies are finite. The reference system of the ampliation is the left factor.
-- source:
--   R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky, D. Leung, L. Schaeffer, G. Smith, A depolarizing choir sings in Gaussian harmony, arXiv:2609.39747v3, Preliminaries p. 2; Appendix I.2, Eq. (I.10), p. 9; Definition IV.1, p. 17

import Mathlib

set_option autoImplicit false

open scoped ENNReal ComplexConjugate ComplexOrder

/-!
# Operators, states, channels, trace norm, diamond norm and entropy

General operator layer of the mission *A depolarizing choir sings in Gaussian harmony*
(Ahmed, Bhalerao, Lee, Leditzky, Leung, Schaeffer, Smith, arXiv:2609.39747v3, Preliminaries p. 2,
Appendix I.2 p. 9, Definition IV.1 p. 17).

An operator on the separable Hilbert space `ℓ²(ι)` (orthonormal basis `|i⟩`, `i : ι`, `ι`
finite or countably infinite, e.g. the Fock basis `ι = ℕ`) is represented by its matrix
`A i j = ⟨i|A|j⟩ : Matrix ι ι ℂ`. Only entries are used for infinite `ι`.

* `compress s A = P_s A P_s` is the finite compression to the coordinates `s`.
* `finTraceNorm B = ‖B‖₁ = max_U |Tr(U B)|` (sum of singular values) of a finite matrix.
* `traceNorm A ∈ [0, ∞]` is the supremum of `‖P_s A P_s‖₁` over finite sets `s`; for a
  trace-class operator it is its trace norm (unhalved).
* `ampliate Φ X = (id_R ⊗ Φ)(X)`: for a linear map `Φ` with a finite input space `κ`, the
  ampliation to a reference system `R` (on the left): it acts on the blocks of `X`.
* `IsDensity`: positive semidefinite with trace one (finite input spaces).
* `IsCPTP`: linear, trace preserving and completely positive (finite matrix spaces).
* `diamondNorm Φ = sup_{r, ‖X‖₁ ≤ 1} ‖(id_{ℂ^r} ⊗ Φ)(X)‖₁ ∈ [0, ∞]`, the (unhalved) diamond
  norm of a linear map with finite-dimensional input and possibly infinite-dimensional output.
* `vnEntropy ρ = −Tr ρ log₂ ρ = ∑ᵢ −λᵢ log₂ λᵢ ∈ [0, ∞]` (bits) of a positive operator, read off
  a spectral decomposition.
* `cohInfo Φ ψ = S(B) − S(RB)`: the coherent information `I_c(ρ, Φ)` of `ρ = Tr_R |ψ⟩⟨ψ|`
  through `Φ`, computed from the purification `ψ` (p. 9: "Equivalently, I_c(ρ,N) = S(B) − S(RB)
  evaluated on (id_R ⊗ N)(ψ_RA) for any purification ψ_RA of ρ").
-/

noncomputable section

namespace DepolGaussian

attribute [local instance] Classical.propDecidable

/-- Finite compression `P_s A P_s` of `A` to the coordinates in the finite set `s`. -/
def compress {ι : Type*} (s : Finset ι) (A : Matrix ι ι ℂ) : Matrix s s ℂ :=
  fun i j => A i j

/-- Trace norm of a finite matrix: `‖B‖₁ = sup_{U unitary} |Tr(U B)|`, the sum of the singular
values of `B`. -/
def finTraceNorm {s : Type*} [Fintype s] [DecidableEq s] (B : Matrix s s ℂ) : ℝ≥0∞ :=
  ⨆ U ∈ Matrix.unitaryGroup s ℂ, ‖(U * B).trace‖ₑ

/-- Trace norm `‖A‖₁ ∈ [0, ∞]` of (the matrix of) an operator on `ℓ²(ι)`: the supremum of the
trace norms of its finite compressions `P_s A P_s`. For a trace-class operator this is
`Tr √(A†A)`; for finite `ι` it is the usual trace norm. Unhalved. -/
def traceNorm {ι : Type*} (A : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ s : Finset ι, finTraceNorm (compress s A)

/-- A density matrix (state) on a finite-dimensional system: positive semidefinite, trace one. -/
def IsDensity {κ : Type*} [Fintype κ] (ρ : Matrix κ κ ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A unit vector of `ℂ^κ`. -/
def IsUnitVec {κ : Type*} [Fintype κ] (ψ : κ → ℂ) : Prop :=
  ∑ i, ‖ψ i‖ ^ 2 = 1

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def pureState {κ : Type*} (ψ : κ → ℂ) : Matrix κ κ ℂ :=
  fun i j => ψ i * conj (ψ j)

/-- Partial trace over the reference system `R` (the left factor): `Tr_R X`. -/
def ptraceRef {R κ : Type*} [Fintype R] (X : Matrix (R × κ) (R × κ) ℂ) : Matrix κ κ ℂ :=
  fun i j => ∑ r, X (r, i) (r, j)

/-- Ampliation `(id_R ⊗ Φ)(X)` of a map `Φ : L(ℂ^κ) → L(ℓ²(ι))` with finite input space `κ`,
`R` the reference system (left factor):
`(id_R ⊗ Φ)(X)_{(r,i),(r',j)} = ∑_{k,k'} X_{(r,k),(r',k')} Φ(|k⟩⟨k'|)_{i,j}`.
For a linear `Φ` this is the tensor product map `id_R ⊗ Φ`. -/
def ampliate {R κ ι : Type*} [Fintype κ] [DecidableEq κ] (Φ : Matrix κ κ ℂ → Matrix ι ι ℂ)
    (X : Matrix (R × κ) (R × κ) ℂ) : Matrix (R × ι) (R × ι) ℂ :=
  fun p q => ∑ k, ∑ k', X (p.1, k) (q.1, k') * Φ (Matrix.single k k' 1) p.2 q.2

/-- A quantum channel between finite-dimensional systems: a linear, trace-preserving and
completely positive map (`id_{ℂ^r} ⊗ Φ` maps positive semidefinite matrices to positive
semidefinite matrices for every `r`). -/
def IsCPTP {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (Φ : Matrix κ κ ℂ → Matrix ι ι ℂ) : Prop :=
  (∀ X Y, Φ (X + Y) = Φ X + Φ Y) ∧ (∀ (c : ℂ) X, Φ (c • X) = c • Φ X) ∧
  (∀ X, (Φ X).trace = X.trace) ∧
  (∀ (r : ℕ) (X : Matrix (Fin r × κ) (Fin r × κ) ℂ), X.PosSemidef → (ampliate Φ X).PosSemidef)

/-- Diamond norm `‖Φ‖_⋄ = sup_r sup_{‖X‖₁ ≤ 1} ‖(id_{ℂ^r} ⊗ Φ)(X)‖₁ ∈ [0, ∞]` of a map with
finite-dimensional input space `κ` and output operators on `ℓ²(ι)` (`ι` possibly infinite);
trace norms unhalved. -/
def diamondNorm {κ ι : Type*} [Fintype κ] [DecidableEq κ] (Φ : Matrix κ κ ℂ → Matrix ι ι ℂ) :
    ℝ≥0∞ :=
  ⨆ (r : ℕ) (X : Matrix (Fin r × κ) (Fin r × κ) ℂ) (_ : finTraceNorm X ≤ 1),
    traceNorm (ampliate Φ X)

/-- `ρ = ∑ᵢ λᵢ |eᵢ⟩⟨eᵢ|` (entrywise convergent) with `λᵢ ≥ 0` and the vectors `eᵢ` with
`λᵢ ≠ 0` orthonormal in `ℓ²(ι)`: a spectral decomposition of the positive operator `ρ`. -/
def IsSpectralDecomp {ι : Type*} (ρ : Matrix ι ι ℂ) (lam : ℕ → ℝ) (e : ℕ → ι → ℂ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧
  (∀ i j, lam i ≠ 0 → lam j ≠ 0 → ∑' k, conj (e i k) * e j k = if i = j then 1 else 0) ∧
  (∀ k l, HasSum (fun i => (lam i : ℂ) * e i k * conj (e i l)) (ρ k l))

/-- Von Neumann entropy in bits `S(ρ) = −Tr ρ log₂ ρ = ∑ᵢ −λᵢ log₂ λᵢ ∈ [0, ∞]`, computed from a
spectral decomposition (the nonzero eigenvalues with multiplicities are determined by `ρ`, so
every decomposition gives the same value; `⊤` if there is none). -/
def vnEntropy {ι : Type*} (ρ : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨅ (lam : ℕ → ℝ) (e : ℕ → ι → ℂ) (_ : IsSpectralDecomp ρ lam e),
    ∑' i, ENNReal.ofReal (Real.negMulLog (lam i) / Real.log 2)

/-- Output entropy `S(B) = S(Φ(ρ))`, `ρ = Tr_R |ψ⟩⟨ψ|`. -/
def entropyB {R κ ι : Type*} [Fintype R] (Φ : Matrix κ κ ℂ → Matrix ι ι ℂ) (ψ : R × κ → ℂ) :
    ℝ≥0∞ :=
  vnEntropy (Φ (ptraceRef (pureState ψ)))

/-- Joint entropy `S(RB) = S((id_R ⊗ Φ)(|ψ⟩⟨ψ|))`. -/
def entropyRB {R κ ι : Type*} [Fintype κ] [DecidableEq κ] (Φ : Matrix κ κ ℂ → Matrix ι ι ℂ)
    (ψ : R × κ → ℂ) : ℝ≥0∞ :=
  vnEntropy (ampliate Φ (pureState ψ))

/-- Coherent information `I_c(ρ, Φ) = S(B) − S(RB)` (bits) of `ρ = Tr_R |ψ⟩⟨ψ|` through `Φ`,
evaluated on the purification `ψ` (Eq. (I.10) and the remark after it, p. 9). The entropies are
real numbers here (both are finite in every use; the theorems that use `cohInfo` with an
infinite-dimensional output assert their finiteness). -/
def cohInfo {R κ ι : Type*} [Fintype R] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix κ κ ℂ → Matrix ι ι ℂ) (ψ : R × κ → ℂ) : ℝ :=
  (entropyB Φ ψ).toReal - (entropyRB Φ ψ).toReal

end DepolGaussian


