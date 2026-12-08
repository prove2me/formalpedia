-- Prove2me | Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
-- name    : FullNonlocality_QuantumBehaviour
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:27.826942+00:00
-- url     : https://prove2.me/theorems/8176e002-03a5-5ffe-bf3e-66a7efe43d28
-- title:
--   Density matrices, POVMs, projective measurements, the Born-rule distribution (6) and fully nonlocal states (Sec. II A, p. 3)
-- statement:
--   Alice's and Bob's systems are $\mathbb C^{\iota_A}$, $\mathbb C^{\iota_B}$ for finite index sets $\iota_A,\iota_B$ (e.g. $\mathbb C^{d}$ with $\iota=\{0,\dots,d-1\}$); operators are complex matrices and the bipartite system has the index set $\iota_A\times\iota_B$.
--
--   - A **state** (density matrix) is a positive semidefinite $\rho$ with $\operatorname{Tr}\rho=1$.
--   - A **POVM** with outcomes $[m]$ is a family $\{E_a\}_{a\in[m]}$ of positive semidefinite matrices with $\sum_aE_a=\mathbb 1$ (elements may be $0$). It is **projective** if every $E_a$ is Hermitian with $E_a^2=E_a$.
--   - A **unit vector** $\psi$ has $\sum_i|\psi_i|^2=1$; its pure state is $|\psi\rangle\langle\psi|$, with entries $\psi_i\overline{\psi_j}$.
--   - For a state $\rho_{AB}$ and POVMs $\{A_{a|x}\}_a$ ($x\in[n]$) of Alice and $\{B_{b|y}\}_b$ ($y\in[n']$) of Bob, the **quantum distribution** is $p_Q(a,b|x,y)=\operatorname{Tr}[(A_{a|x}\otimes B_{b|y})\rho_{AB}]$ (Eq. (6)), $\otimes$ the Kronecker product.
--   - A state $\rho_{AB}$ is **fully nonlocal** if there are finitely many inputs $n,n'$ and outputs $m_A,m_B$ and POVMs $A_{\cdot|x}$, $B_{\cdot|y}$ such that $p_Q$ is fully nonlocal.
--
--   **Formalization Note** $p_Q$ is the real part of the trace (the trace is real and nonnegative for a state and POVMs). Full nonlocality of a state is over **finite** Bell scenarios only (p. 3: some states are fully nonlocal only with infinitely many settings; those are not fully nonlocal in this sense). `IsFullyNonlocalState` does not itself require $\rho$ to be a state; the theorems assume it where needed (pure states of unit vectors are states).
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. II A, Eq. (6), p. 3

import Mathlib
import Definitions.hex_4b.hex_86.Def_FullNonlocality_LocalContent

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

/-!
Quantum correlations and fully nonlocal states (Renner, Lobo, Konderak, Augusiak, Acín,
arXiv:2604.26605v1, Sec. II A, Eq. (6), p. 3).

Alice's and Bob's systems are finite-dimensional, with orthonormal bases indexed by finite types
`ιA`, `ιB` (`ℂ^{dA}` is `ιA = Fin dA`). Operators are complex matrices; the bipartite system is
indexed by `ιA × ιB` and `A ⊗ B` is the Kronecker product.
-/

namespace FullNonlocality

/-- A density matrix (state): positive semidefinite with trace `1`. -/
def IsDensityMatrix {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A POVM with outcomes `Fin m`: positive semidefinite elements summing to the identity
(an element may be `0`). -/
def IsPOVM {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (E : Fin m → Matrix ι ι ℂ) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

/-- A projective measurement with outcomes `Fin m`: Hermitian idempotent elements (projectors of
any rank, possibly `0`) summing to the identity. -/
def IsProjectiveMeas {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (E : Fin m → Matrix ι ι ℂ) : Prop :=
  (∀ a, (E a).IsHermitian ∧ E a * E a = E a) ∧ ∑ a, E a = 1

/-- A unit vector: `∑ i, |ψ i|² = 1`. -/
def IsUnitVec {ι : Type} [Fintype ι] (ψ : ι → ℂ) : Prop :=
  ∑ i, ‖ψ i‖ ^ 2 = 1

/-- The pure state `|ψ⟩⟨ψ|`, with entries `ψ i * conj (ψ j)`. -/
def pureState {ι : Type} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  vecMulVec ψ (star ψ)

/-- The quantum distribution of Eq. (6), p. 3:
`p_Q(a, b|x, y) = Tr[(A_{a|x} ⊗ B_{b|y}) ρ_AB]` (real part; the trace is real for a state and
POVMs), with Alice's measurements `A x : Fin mA → Matrix ιA ιA ℂ` and Bob's
`B y : Fin mB → Matrix ιB ιB ℂ`. -/
noncomputable def quantumBehaviour {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
    {n n' mA mB : ℕ} (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (A : Fin n → Fin mA → Matrix ιA ιA ℂ) (B : Fin n' → Fin mB → Matrix ιB ιB ℂ) :
    Fin mA → Fin mB → Fin n → Fin n' → ℝ :=
  fun a b x y => (((A x a) ⊗ₖ (B y b)) * ρ).trace.re

/-- A bipartite state is fully nonlocal (p. 3) if some local POVMs in a finite Bell scenario
(finitely many inputs `n`, `n'` and outputs `mA`, `mB`) produce a fully nonlocal distribution. -/
def IsFullyNonlocalState {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Prop :=
  ∃ (n n' mA mB : ℕ) (A : Fin n → Fin mA → Matrix ιA ιA ℂ) (B : Fin n' → Fin mB → Matrix ιB ιB ℂ),
    (∀ x, IsPOVM (A x)) ∧ (∀ y, IsPOVM (B y)) ∧ IsFullyNonlocal (quantumBehaviour ρ A B)

end FullNonlocality


