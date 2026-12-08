-- Prove2me | Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
-- name    : SustainedComplexity_Spectral
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:34.884462+00:00
-- url     : https://prove2.me/theorems/c0e94695-86a4-5dfd-a44c-11e4b5c1ee1c
-- title:
--   Orthonormal eigenbases, the k-th no-resonance condition, spectral ergodicity, multiplicity vectors, the k-th spectral gap, effective dimension, the energy diagonal state and tensor-copy operators
-- statement:
--   Energy levels $E_1,\dots,E_{2^n}$ are listed with multiplicity as the eigenvalues of an orthonormal eigenbasis $\{|\mu\rangle\}$ of $H$ ($H|\mu\rangle=E_\mu|\mu\rangle$, $E_\mu\in\mathbb R$).
--
--   1. (Definition S3) $H$ satisfies the $k$-th no-resonance condition if $\sum_{i=1}^kE_{\mu_i}=\sum_{i=1}^kE_{\nu_i}$ iff $(\nu_1,\dots,\nu_k)$ is a permutation of $(\mu_1,\dots,\mu_k)$; spectral ergodicity is this for every $k>0$; non-degenerate spectral gaps is $k=2$.
--   2. (Proof of Lemma S1) A multiplicity vector of order $k$ is $m\in\mathbb Z^N$ with $\sum_\mu m_\mu=0$ and $0<\sum_\mu|m_\mu|\le2k$.
--   3. (Eq. (207)) $\Delta(k)=\min|\sum_\mu m_\mu E_\mu|$ over the multiplicity vectors of order $k$.
--   4. (Definition S4) $D^{\rm eff}_\psi=1/\sum_\mu|\langle\psi|\mu\rangle|^4$; $\psi$ is energy dispersed with constant $\gamma$ if $D^{\rm eff}_\psi\ge2^{\gamma n}$.
--   5. (Proposition S3) $\rho_d=\sum_\mu|\langle\mu|\psi\rangle|^2|\mu\rangle\langle\mu|$; $M^{\otimes k}$ on $k$ copies; $P_\pi$ permutes the $k$ copies according to $\pi\in S_k$.
--
--   **Formalization Note** The no-resonance conditions do not depend on how the spectrum is listed. $\Delta(k)$ is an infimum over a finite set, nonempty when there are at least two levels, so it is the minimum. $D^{\rm eff}$ and $\rho_d$ are taken for a given eigenbasis $u$; under non-degenerate spectrum the basis is unique up to phases and they do not depend on it.
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Definition S3, SM p. 5 (PDF 14); Definition S4, SM p. 14 (PDF 23); Eq. (207), SM p. 34 (PDF 43); SM p. 13 (PDF 22)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace SustainedComplexity

open Classical

/-!
# Eigenbases, no-resonance conditions, spectral ergodicity, the k-th spectral gap, effective
dimension and temporal-moment objects

arXiv:2609.26885v2, Definition S3 (SM p. 5, PDF 14); multiplicity vectors (proof of Lemma S1,
SM p. 6, PDF 15); Eq. (207) (SM p. 34, PDF 43); Definition S4 (SM p. 14, PDF 23);
Proposition S3 and the paragraph before it (SM p. 13, PDF 22).

The energy levels `E₁, …, E_{2ⁿ}` of a Hamiltonian, listed with multiplicity, are the eigenvalues
of an orthonormal eigenbasis `u` indexed by the computational-basis labels (`IsONEigenbasis`).
-/

/-- `u` is an orthonormal eigenbasis of `H` with real eigenvalues `E`:
`⟨u_μ|u_ν⟩ = δ_{μν}` and `H u_μ = E_μ u_μ`. (It exists exactly when `H` is Hermitian; `E` then lists
the energy levels with multiplicity.) -/
def IsONEigenbasis {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (u : ι → ι → ℂ) (E : ι → ℝ) :
    Prop :=
  (∀ μ ν, braket (u μ) (u ν) = if μ = ν then 1 else 0) ∧
    ∀ μ, H.mulVec (u μ) = (E μ : ℂ) • u μ

/-- The `k`-th no-resonance condition (Definition S3) for energy levels `E`: two `k`-tuples of
levels have equal sums iff their index tuples are permutations of each other. -/
def NoResonance {ι : Type*} [Fintype ι] (k : ℕ) (E : ι → ℝ) : Prop :=
  ∀ μ ν : Fin k → ι,
    (∑ i, E (μ i) = ∑ i, E (ν i)) ↔ ∃ σ : Equiv.Perm (Fin k), ν = μ ∘ σ

/-- Spectral ergodicity (Definition S3): the `k`-th no-resonance condition for every `k > 0`. -/
def SpectrallyErgodic {ι : Type*} [Fintype ι] (E : ι → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → NoResonance k E

/-- `H` satisfies the `k`-th no-resonance condition: its energy levels (listed with multiplicity by
an orthonormal eigenbasis) do. The condition does not depend on the listing. -/
def HasNoResonance {ι : Type*} [Fintype ι] (k : ℕ) (H : Matrix ι ι ℂ) : Prop :=
  ∃ u E, IsONEigenbasis H u E ∧ NoResonance k E

/-- `H` has spectral ergodicity (Definition S3). -/
def HasSpectralErgodicity {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) : Prop :=
  ∃ u E, IsONEigenbasis H u E ∧ SpectrallyErgodic E

/-- A multiplicity vector of order `k` (proof of Lemma S1, SM p. 6): `m ∈ ℤ^N` with
`∑_μ m_μ = 0` and `0 < ∑_μ |m_μ| ≤ 2k`. -/
def IsMultiplicityVector {ι : Type*} [Fintype ι] (k : ℕ) (m : ι → ℤ) : Prop :=
  ∑ μ, m μ = 0 ∧ 0 < ∑ μ, |m μ| ∧ ∑ μ, |m μ| ≤ 2 * (k : ℤ)

/-- The `k`-th spectral gap (Eq. (207)): `∆(k) = min_m |∑_μ m_μ E_μ|` over the multiplicity vectors
of order `k`. The set is finite, and nonempty when there are at least two levels; the infimum is
then the minimum. -/
def kGap {ι : Type*} [Fintype ι] (E : ι → ℝ) (k : ℕ) : ℝ :=
  sInf ((fun m : ι → ℤ => |∑ μ, (m μ : ℝ) * E μ|) '' {m | IsMultiplicityVector k m})

/-- Effective dimension (Definition S4): `D^eff_ψ = 1 / ∑_μ |⟨ψ|μ⟩|⁴` for the eigenbasis `u`. -/
def effDim {ι : Type*} [Fintype ι] (u : ι → ι → ℂ) (ψ : ι → ℂ) : ℝ :=
  1 / ∑ μ, ‖braket (u μ) ψ‖ ^ 4

/-- The energy diagonal state `ρ_d = ∑_μ |⟨μ|ψ⟩|² |μ⟩⟨μ|` (Proposition S3) for the eigenbasis `u`. -/
def diagState {ι : Type*} [Fintype ι] (u : ι → ι → ℂ) (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  ∑ μ, (((‖braket (u μ) ψ‖ ^ 2 : ℝ)) : ℂ) • ketbra (u μ)

/-- The `k`-fold tensor power `M^{⊗k}` on the `k`-copy space (basis `Fin k → ι`). -/
def tensorPow {ι : Type*} (M : Matrix ι ι ℂ) (k : ℕ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun x y => ∏ i, M (x i) (y i)

/-- The operator `P_π` permuting the `k` tensor copies according to `π ∈ S_k`. -/
def permOp {ι : Type*} (k : ℕ) (π : Equiv.Perm (Fin k)) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun x y => if x = y ∘ π then 1 else 0

end SustainedComplexity


