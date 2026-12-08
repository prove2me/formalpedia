-- Prove2me | Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations
-- name    : LogNegMonotone_Operations
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:17.860346+00:00
-- url     : https://prove2.me/theorems/146d3276-c4b2-522b-8553-cf14ae4385ba
-- title:
--   Positive, completely positive and CP-PPT maps; trace-preserving CP-PPT instruments; selective average; local ancilla operations
-- statement:
--   Operators on a finite-dimensional bipartite space $A\otimes B$ are complex matrices indexed by $A\times B$ in a fixed product basis, party $A$ first. $\Gamma$ is the partial transpose on party $A$, $(X^\Gamma)_{(a,b),(a',b')}=X_{(a',b),(a,b')}$, and $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$.
--
--   - $|X|=\sqrt{X^\dagger X}$ (`matAbs`).
--   - For a map $\Psi$ from operators on $A\otimes B$ to operators on $A'\otimes B'$, $\Psi^\Gamma=\Gamma\circ\Psi\circ\Gamma$ (`conjPT`).
--   - $\Psi$ is **positive** if it maps positive semidefinite matrices to positive semidefinite matrices; **completely positive** if $\mathrm{id}_k\otimes\Psi$ is positive for every $k\in\mathbb N$; **trace preserving** if $\operatorname{tr}\Psi(X)=\operatorname{tr}X$ for all $X$.
--   - $\Psi$ is a **CP-PPT map** (Rains) if $\Psi$ and $\Psi^\Gamma$ are completely positive. No trace condition is imposed.
--   - A finite family $(\Psi_i)_{i\in I}$ of $\mathbb C$-linear maps is a **trace-preserving CP-PPT operation** (instrument) if every $\Psi_i$ is a CP-PPT map and $\sum_i\Psi_i$ is trace preserving. Input and output dimensions may differ.
--   - The **selective average** of a function $E$ over subnormalized outcomes $X_i$ is $\sum_{i:\,p_i>0}p_i\,E(X_i/p_i)$ with $p_i=\operatorname{Re}\operatorname{tr}X_i$ (`instrumentAverage`). This is the right side of Eq. (1) for $X_i=\Psi_i(\rho)$, $p_i=\operatorname{tr}\Psi_i(\rho)$, $\rho_i=\Psi_i(\rho)/p_i$.
--   - The local operations of Ref. [39]: appending an ancilla $C$ in the pure state $|\varphi\rangle$ on Alice's side ($|\varphi\rangle\langle\varphi|\otimes\rho$ on $(C\otimes A)\otimes B$) or on Bob's side ($\rho\otimes|\varphi\rangle\langle\varphi|$ on $A\otimes(B\otimes C)$), and the partial trace $\operatorname{tr}_C$ over such an ancilla.
--
--   **Formalization Note** The PPT class is Rains's, as used in the proof on p. 3 (each $\Psi_i$ and $\Psi_i^\Gamma$ completely positive). The introduction's informal description ("map the set of PPT states into itself") is a larger class on which the negativity is not monotone. An outcome with $p_i=0$ has no post-measurement state and contributes $0$, as in the published `P07.selectiveAverage`. That definition takes a list over `Fin c × Fin d` matrices; this one takes a finite index type and arbitrary finite index types. Complete positivity is stated directly (positivity of $\mathrm{id}_k\otimes\Psi$), not through the published `IsCPPTChannel` of Extend50 P16, because that bundles trace preservation into each map and would collapse the instrument.
-- source:
--   arXiv:quant-ph/0505071v2, Eq. (1) (p. 1), Eqs. (2)-(3) (p. 2), proof of the Lemma and Eqs. (7)-(8) (p. 3), Ref. [39] (p. 4)

import Mathlib
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_34.hex_6b.Def_QAlgorithms_Defs_EntanglementNegativity
import Definitions.hex_77.hex_a1.Def_QAlgorithms_Papers_Independent_Independent1_P07_Model

open scoped Matrix ComplexOrder

noncomputable section

namespace LogNegMonotone

/-!
# Positive, completely positive and CP-PPT maps; trace-preserving CP-PPT instruments

M. B. Plenio, *The logarithmic negativity: A full entanglement monotone that is not convex*,
arXiv:quant-ph/0505071v2, p. 1 (Eq. (1), PPT-operations [12]), p. 2 (Eqs. (2)-(3)),
p. 3 (proof of the Lemma, Eqs. (7)-(8)).

Matrices are indexed by finite types in a fixed product basis; a bipartite operator on
`A ⊗ B` is a `Matrix (A × B) (A × B) ℂ`, party `A` first. The partial transpose `Γ` on party `A`
is the published `QAlgorithms.Entanglement.partialTransposeFirst`
(`(X^Γ)_{(a,b),(a',b')} = X_{(a',b),(a,b')}`), the trace norm `‖X‖₁ = Re tr √(X†X)` is the
published `QAlgorithms.traceNorm`, the negativity `N(ρ) = (‖ρ^Γ‖₁ − 1)/2` is the published
`QAlgorithms.Entanglement.negativity`, and the logarithmic negativity `LN(ρ) = log₂ ‖ρ^Γ‖₁` is the
published `QAlgorithms.Papers.Independent.Independent1.P07.logNeg`.
-/

open QAlgorithms QAlgorithms.Entanglement

/-- The operator absolute value `|X| = √(X†X)` (p. 2: `‖A‖₁ = tr|A| = tr √(A†A)`). -/
def matAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.sqrt (Xᴴ * X)

/-- The partial-transpose conjugate `Ψ^Γ = Γ ∘ Ψ ∘ Γ` of a map between bipartite matrix spaces
(p. 3, Eq. (8): `tr|(Ψ_i(ρ))^Γ| = tr|Ψ_i^Γ(ρ^Γ)|`). -/
def conjPT {A B A' B' : Type*}
    (Ψ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ) :
    Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ :=
  fun X => partialTransposeFirst (Ψ (partialTransposeFirst X))

/-- A map is positive if it sends positive semidefinite matrices to positive semidefinite
matrices (p. 3, before Eq. (7): "Ψ maps positive states to positive states"). Linearity is
supplied separately (the maps of the mission are `ℂ`-linear maps). -/
def IsPositiveMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  ∀ X : Matrix ι ι ℂ, X.PosSemidef → (Ψ X).PosSemidef

/-- A map is completely positive if `id_k ⊗ Ψ` is positive for every finite ancilla dimension
`k` (the published `QAlgorithms.idTensorSuperop` applies `Ψ` to every block of a matrix on
`Fin k × ι`). -/
def IsCompletelyPositive {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  ∀ k : ℕ, IsPositiveMap (idTensorSuperop (R := Fin k) Ψ)

/-- A map is trace preserving if `tr Ψ(X) = tr X` for every matrix `X`. -/
def IsTracePreserving {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ψ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  ∀ X : Matrix ι ι ℂ, (Ψ X).trace = X.trace

/-- A CP-PPT map in the sense of Rains (Ref. [12], used on p. 3): `Ψ` and its partial-transpose
conjugate `Γ ∘ Ψ ∘ Γ` are both completely positive. No trace condition is imposed on `Ψ`. -/
def IsCPPTMap {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (Ψ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ) : Prop :=
  IsCompletelyPositive Ψ ∧ IsCompletelyPositive (conjPT Ψ)

/-- A general trace-preserving CP-PPT operation with outcomes in a finite set `ι` (p. 3:
"a general CP-PPT operation that maps ρ to ρ_i = Ψ_i(ρ)/tr Ψ_i(ρ) with probability
p_i = tr Ψ_i(ρ) such that all the Ψ_i are CP-PPT maps and Σ_i Ψ_i is trace preserving").
Each `Ψ i` is a `ℂ`-linear map from operators on `A ⊗ B` to operators on `A' ⊗ B'`; the input
and output dimensions may differ, and only the sum is trace preserving. -/
def IsCPPTInstrument {A B A' B' ι : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [Fintype ι]
    (Ψ : ι → Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ) : Prop :=
  (∀ i, IsCPPTMap (Ψ i)) ∧ IsTracePreserving (fun X => ∑ i, Ψ i X)

/-- The selective average `Σ_i p_i E(ρ_i)` of Eq. (1) over the subnormalized outcomes `X i`
(`X i = Ψ_i(ρ)`): `p_i = Re tr X_i`, `ρ_i = X_i / p_i`; an outcome with `p_i = 0` has no
post-measurement state and contributes `0` (the convention of the published
`P07.selectiveAverage`, here over a finite index type). -/
def instrumentAverage {ι κ : Type*} [Fintype ι] [Fintype κ] (E : Matrix κ κ ℂ → ℝ)
    (X : ι → Matrix κ κ ℂ) : ℝ :=
  ∑ i, if 0 < (X i).trace.re then (X i).trace.re * E (((X i).trace.re : ℂ)⁻¹ • X i) else 0

/-- Appending a local ancilla `C` in the pure state `|φ⟩` on Alice's side (Ref. [39] i), p. 4):
`|φ⟩⟨φ| ⊗ ρ` on `(C ⊗ A) ⊗ B`. -/
def appendAncillaA {C A B : Type*} (φ : C → ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix ((C × A) × B) ((C × A) × B) ℂ :=
  Matrix.of fun p q => φ p.1.1 * star (φ q.1.1) * ρ (p.1.2, p.2) (q.1.2, q.2)

/-- Appending a local ancilla `C` in the pure state `|φ⟩` on Bob's side (Ref. [39] i), p. 4):
`ρ ⊗ |φ⟩⟨φ|` on `A ⊗ (B ⊗ C)`. -/
def appendAncillaB {A B C : Type*} (φ : C → ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.of fun p q => ρ (p.1, p.2.1) (q.1, q.2.1) * φ p.2.2 * star (φ q.2.2)

/-- Tracing out an ancilla `C` held by Alice (Ref. [39] iv), p. 4): `tr_C` of an operator on
`(C ⊗ A) ⊗ B`. -/
def traceOutAncillaA {C A B : Type*} [Fintype C] (ρ : Matrix ((C × A) × B) ((C × A) × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => ∑ c : C, ρ ((c, p.1), p.2) ((c, q.1), q.2)

/-- Tracing out an ancilla `C` held by Bob (Ref. [39] iv), p. 4): `tr_C` of an operator on
`A ⊗ (B ⊗ C)`. -/
def traceOutAncillaB {A B C : Type*} [Fintype C] (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => ∑ c : C, ρ (p.1, (p.2, c)) (q.1, (q.2, c))

/-- The selective average of the identity instrument with one outcome is `E(ρ)` on a state. -/
example {κ : Type*} [Fintype κ] (E : Matrix κ κ ℂ → ℝ) (ρ : Matrix κ κ ℂ)
    (hρ : ρ.trace = 1) : instrumentAverage E (fun _ : Unit => ρ) = E ρ := by
  simp [instrumentAverage, hρ]

end LogNegMonotone


