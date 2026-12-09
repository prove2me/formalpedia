-- Prove2me | Definitions.hex_8c.hex_8f.Def_DupuisDecoupling_SideInfo_Basic
-- name    : DupuisDecoupling_SideInfo_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T12:51:28.890003+00:00
-- url     : https://prove2.me/theorems/8c8ffdf5-ae0e-5c3e-a0cc-fe40eae99229
-- title:
--   States, marginals, superoperators, Stinespring dilations and von Neumann quantities (bits)
-- statement:
--   Finite-dimensional systems are finite types; operators on $A$ are complex matrices, on $AB$ matrices indexed by $A\times B$.
--
--   - `proj ψ` is $|\psi\rangle\langle\psi|$; `IsUnitVector ψ` says $\sum_i|\psi_i|^2=1$ (pure state).
--   - `pmarg f g ρ` is the partial trace keeping the coordinates read off by $f$ and tracing those read off by $g$ (a coordinate split).
--   - `vnEntropy ρ` $=H(A)_\rho=-\mathrm{Tr}\,\rho\log_2\rho$ (Definition 2.4, $0\log 0=0$); `condEntropy` $H(A|B)=H(AB)-H(B)$ (Def. 2.5); `mutualInfo` $I(A;B)=H(A)+H(B)-H(AB)$ (Def. 2.6); `coherentInfo` $I(A\rangle B)=-H(A|B)$ (Def. 2.8); `mutualInfoSplit f g ρ` is $I(K;M)$ for a split of the subsystems into groups $K$, $M$.
--   - `applySecond N X` is $(\mathrm{id}\otimes N)(X)$; `IsCP N`: $N\otimes\mathrm{id}_{\mathbb C^k}$ is positive for every $k$ (superoperator, p. 7); `IsCPTP N`: CP and trace preserving (p. 8).
--   - `IsPartialIsometry V`: $V^\dagger V$ and $VV^\dagger$ are projectors (p. 7); `IsStinespringDilation U N`: $U$ a partial isometry with $N(X)=\mathrm{Tr}_E[UXU^\dagger]$ for all $X$ (p. 10).
--   - `maxEnt m` is $\Phi=|\Phi\rangle\langle\Phi|$, $|\Phi\rangle=m^{-1/2}\sum_i|i\rangle|i\rangle$ (p. 9).
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Notation pp. ix–xi, §2.1–2.2 pp. 6–10, Definitions 2.4–2.8 pp. 13–15

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_6a.hex_e7.Def_DupuisDecoupling_Decoupling_Basic
import Definitions.hex_e4.hex_96.Def_DupuisDecoupling_Coding_Entropy

open Matrix
open scoped Kronecker ComplexOrder

set_option autoImplicit false

namespace DupuisDecoupling.SideInfo

/-!
# States, marginals, superoperators and von Neumann quantities

Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
Notation (pp. ix–xi), §2.1–2.2 (pp. 6–10), Definitions 2.4–2.8 (pp. 13–15).

* All Hilbert spaces are complex and finite-dimensional (p. 6). A system is a finite type `A`;
  operators on it are `Matrix A A ℂ`; an operator on the composite system `AB` is a
  `Matrix (A × B) (A × B) ℂ`, and a linear map `M^{A→B}` is a `Matrix B A ℂ`.
* A density operator is the published `WildeQIT.IsDensityOperator` (`ρ ⪰ 0`, `Tr ρ = 1`);
  a pure state `|ψ⟩` is a unit vector `ψ : A → ℂ`, with density operator `ψ = |ψ⟩⟨ψ|` (`proj`).
* A **superoperator** `N^{A→B}` (p. 7) is a completely positive `ℂ`-linear map `L(A) → L(B)`;
  a CPTP map (channel) is in addition trace preserving (p. 8). `N` acting on one factor of a
  composite system is the published tensor product of maps `QFairEx.kronMap` with the identity
  on the other factor ("implicit identities omitted", p. 7).
* A Stinespring dilation of `N^{A→B}` is a partial isometry `U^{A→BE}` with
  `N(X) = Tr_E[U X U†]` for every `X` (p. 10).
* Logarithms are base 2 (p. ix): `H(A)_ρ = −Tr ρ log ρ` in bits, `0 log 0 = 0` (Definition 2.4).
-/

/-- A pure state `|ψ⟩ ∈ A`: a vector of norm one (p. 8). -/
def IsUnitVector {A : Type} [Fintype A] (ψ : A → ℂ) : Prop :=
  ∑ i, Complex.normSq (ψ i) = 1

/-- **Marginal (partial trace) along a coordinate split.** For an operator `ρ` on a system whose
basis index `ι` is split into the coordinates kept, `f : ι → K`, and the coordinates traced out,
`g : ι → M` (in every use below `i ↦ (f i, g i)` is a bijection `ι ≃ K × M`, i.e. `f`, `g` read
off complementary groups of tensor factors), this is `ρ^K = Tr_M ρ`:
`(ρ^K)_{k k'} = Σ_{i, i' : f i = k, f i' = k', g i = g i'} ρ_{i i'}`. -/
def pmarg {ι K M : Type} [Fintype ι] [DecidableEq K] [DecidableEq M] (f : ι → K) (g : ι → M)
    (ρ : Matrix ι ι ℂ) : Matrix K K ℂ :=
  Matrix.of fun k k' => ∑ i, ∑ i', if f i = k ∧ f i' = k' ∧ g i = g i' then ρ i i' else 0

/-- **von Neumann entropy** (Definition 2.4, p. 13) in bits:
`H(A)_ρ = −Tr[ρ log ρ] = Σ_λ −λ log₂ λ` over the eigenvalues of `ρ`, with `0 log 0 = 0`
(`Real.negMulLog x = −x ln x`, computed by the continuous functional calculus, divided by
`ln 2`). Only applied to positive semidefinite operators. -/
noncomputable def vnEntropy {A : Type} [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ) : ℝ :=
  (cfc Real.negMulLog ρ).trace.re / Real.log 2

/-- **Conditional von Neumann entropy** (Definition 2.5, p. 14):
`H(A|B)_ρ = H(AB)_ρ − H(B)_ρ` for `ρ^{AB}` on `A × B`. -/
noncomputable def condEntropy {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  vnEntropy ρ - vnEntropy (QFairEx.ptraceLeft ρ)

/-- **Quantum mutual information** (Definition 2.6, p. 14):
`I(A;B)_ρ = H(A)_ρ + H(B)_ρ − H(AB)_ρ` for `ρ^{AB}` on `A × B`. -/
noncomputable def mutualInfo {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  vnEntropy (QFairEx.ptraceRight ρ) + vnEntropy (QFairEx.ptraceLeft ρ) - vnEntropy ρ

/-- **Mutual information between two complementary groups of subsystems**
(Definition 2.6, p. 14): for `ρ` on a system whose basis index is split by `f : ι → K` and
`g : ι → M` into the two groups `K` and `M` (with `i ↦ (f i, g i)` a bijection
`ι ≃ K × M`), `I(K;M)_ρ = H(K)_ρ + H(M)_ρ − H(KM)_ρ`. -/
noncomputable def mutualInfoSplit {ι K M : Type} [Fintype ι] [DecidableEq ι] [Fintype K]
    [DecidableEq K] [Fintype M] [DecidableEq M] (f : ι → K) (g : ι → M)
    (ρ : Matrix ι ι ℂ) : ℝ :=
  vnEntropy (pmarg f g ρ) + vnEntropy (pmarg g f ρ) - vnEntropy ρ

/-- `I^K ⊗ N`: the map `N^{A→B}` applied to the second factor of an operator on `K ⊗ A`
(the identity acts on `K`), through the published `QFairEx.kronMap`. -/
noncomputable def applySecond {K A B : Type} [Fintype K] [DecidableEq K] [Fintype A]
    [DecidableEq A] (N : Matrix A A ℂ → Matrix B B ℂ) (X : Matrix (K × A) (K × A) ℂ) :
    Matrix (K × B) (K × B) ℂ :=
  QFairEx.kronMap id N X

/-- **CPTP map** (quantum channel, p. 8): a completely positive linear map that preserves the
trace, `Tr[N(M)] = Tr[M]` for all `M`. -/
def IsCPTP {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  DupuisDecoupling.Decoupling.IsCP N ∧ ∀ X : Matrix A A ℂ, (N X).trace = X.trace

/-- **Partial isometry** (p. 7): `V^{A→B}` such that `V†V` and `VV†` are projectors. -/
def IsPartialIsometry {A B : Type} [Fintype A] [Fintype B] (V : Matrix B A ℂ) : Prop :=
  IsIdempotentElem (Vᴴ * V) ∧ IsIdempotentElem (V * Vᴴ)

/-- **Stinespring dilation** (p. 10): a partial isometry `U^{A→BE}` such that
`N(X) = Tr_E[U · X] = Tr_E[U X U†]` for every `X ∈ L(A)`. -/
def IsStinespringDilation {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (U : Matrix (B × E) A ℂ) (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  IsPartialIsometry U ∧ ∀ X : Matrix A A ℂ, N X = QFairEx.ptraceRight (U * X * Uᴴ)

/-- The maximally entangled state `Φ^{AA'} = |Φ⟩⟨Φ|`,
`|Φ⟩ = |A|^{-1/2} Σ_i |i⟩^A ⊗ |i⟩^{A'}` with `A' ≅ A` (p. 9), here on `Fin m × Fin m`. -/
noncomputable def maxEnt (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ((m : ℂ))⁻¹ else 0

end DupuisDecoupling.SideInfo


