-- Prove2me | Definitions.hex_5d.hex_f2.Def_FBConverseQC_Operators
-- name    : FBConverseQC_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:34.040499+00:00
-- url     : https://prove2.me/theorems/5df21af6-1c3b-5fac-acde-51446618ed34
-- title:
--   Finite-dimensional operators: states, tests, POVMs, square root and logarithm, $\Phi_{\tilde QQ}$, the canonical purification $\rho_{\tilde AA}$, entropy, binary entropy, $-\log$
-- statement:
--   A finite-dimensional system $Q$ is a finite index type $q$ (its **classical basis** $|i\rangle$); operators on $H_Q$ are complex $q\times q$ matrices and the composite system $QR$ is $q\times r$ with the product basis ($X_Q\otimes Y_R$ is the Kronecker product). All logarithms are base two (bits, as in Fig. 4).
--
--   * **States** $\mathrm{states}(Q)$: positive semidefinite matrices of trace one. A **test** (POVM element) is $0\le T\le 1$; a **POVM** with finitely many outcomes is a family of positive semidefinite matrices summing to $1$.
--   * $X^{1/2}$ and $\log X$ are taken by the continuous functional calculus; since $\log_2 0=0$ in Lean, $\log X$ is the logarithm on the support, which is what $-\mathrm{Tr}\,\rho\log\rho$ needs ($0\log 0=0$).
--   * $\|A\|_\infty$ for positive semidefinite $A$ is written as in (95): $\min\{\lambda:\lambda 1\ge A\}$.
--   * **Definition 12**: $\Phi_{\tilde QQ}=\sum_{i,j}|i\rangle_{\tilde Q}|i\rangle_Q\langle j|_{\tilde Q}\langle j|_Q$ (unnormalised; $\tilde Q$ written first).
--   * **Definition 14**: the canonical purification $\rho_{\tilde AA}=\rho_A^{1/2}\Phi_{\tilde AA}\rho_A^{1/2}=(1_{\tilde A}\otimes\rho^{1/2})\Phi(1_{\tilde A}\otimes\rho^{1/2})$; its marginal on $\tilde A$ is $\rho_{\tilde A}=\rho_A^{T}$ (Remark 15), written $\rho^T$ in the statements.
--   * von Neumann entropy $S(\rho)=-\mathrm{Tr}\,\rho\log\rho$; binary entropy $h(p)=-(1-p)\log(1-p)-p\log p$.
--   * $-\log\beta$ as an extended real: $+\infty$ when $\beta\le 0$ (Eq. (22) with $-\log 0=+\infty$).
--
--   **Formalization Note** No published definition is reused: the platform's `QuantumInfo` states/entropies use their own bundled API and natural logarithms, and the paper-bundle definitions found by the search carry other conventions. The positive-semidefinite square root is used for every state, including rank-deficient ones; no inverse of $\rho$ is ever taken.
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Section II, pp. 1-2; Definitions 12 and 14 with Remarks 13 and 15, p. 5; Eqs. (128)-(129), p. 11

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace FBConverseQC

/-!
# Operators on finite-dimensional systems

Matthews, Wehner, *Finite blocklength converse bounds for quantum channels*, arXiv:1210.4722v2,
Section II (pp. 1-2), Definitions 12 and 14 with Remarks 13 and 15 (p. 5), and Eqs. (128)-(129)
(p. 11).

A finite-dimensional system `Q` is a finite index type `q` (its classical basis `|i⟩`, `i : q`);
operators on `H_Q` are complex matrices `Matrix q q ℂ`; the composite system `QR` is the index
type `q × r` with the product (Kronecker) basis, so `X_Q ⊗ Y_R` is `X ⊗ₖ Y`.

All logarithms are base two (`Real.logb 2`), the unit of Fig. 4 (bits); every statement of the
paper is invariant under a common change of base of `log M`, `h`, `S`, `D` and `I`.
-/

variable {q : Type} [Fintype q] [DecidableEq q]

/-- `states(Q)`: a state (density operator) is positive semidefinite with trace one (p. 1). -/
def IsState (ρ : Matrix q q ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A POVM element (a *test*): `0 ≤ T ≤ 1` in the Loewner order (p. 2, p. 4). -/
def IsTest (T : Matrix q q ℂ) : Prop :=
  T.PosSemidef ∧ (1 - T).PosSemidef

/-- A POVM with finitely many outcomes `w : ι`: positive semidefinite elements summing to the
identity (p. 2). -/
def IsPOVM {ι : Type} [Fintype ι] (D : ι → Matrix q q ℂ) : Prop :=
  (∀ w, (D w).PosSemidef) ∧ ∑ w, D w = 1

/-- The positive semidefinite square root `X^{1/2}` of a positive semidefinite matrix, by the
continuous functional calculus. -/
def msqrt (X : Matrix q q ℂ) : Matrix q q ℂ :=
  cfc Real.sqrt X

/-- The base-two matrix logarithm `log X` of a Hermitian matrix by the continuous functional
calculus; since `Real.logb 2 0 = 0` it is the logarithm on the support (used only inside
`ρ log ρ`, where the kernel contributes `0 log 0 = 0`). -/
def mlog2 (X : Matrix q q ℂ) : Matrix q q ℂ :=
  cfc (Real.logb 2) X

/-- `‖A‖_∞` for a positive semidefinite `A`, written as in Eq. (95):
`min {λ : λ 1 ≥ A}` (its largest eigenvalue). -/
def lambdaMax (A : Matrix q q ℂ) : ℝ :=
  sInf {l : ℝ | (l • (1 : Matrix q q ℂ) - A).PosSemidef}

/-- Definition 12: the unnormalised maximally entangled operator on `Q̃Q` (Q̃ a copy of `Q`, written
first), `Φ_{Q̃Q} = Σ_{i,j} |i⟩_{Q̃}|i⟩_Q ⟨j|_{Q̃}⟨j|_Q`. -/
def maxEnt (q : Type) [Fintype q] [DecidableEq q] : Matrix (q × q) (q × q) ℂ :=
  Matrix.of fun u v => if u.1 = u.2 ∧ v.1 = v.2 then 1 else 0

/-- Definition 14: the canonical purification of `ρ_A` on `ÃA` (`Ã` written first),
`ρ_{ÃA} := ρ_A^{1/2} Φ_{ÃA} ρ_A^{1/2} = (1_Ã ⊗ ρ^{1/2}) Φ (1_Ã ⊗ ρ^{1/2})`. Its marginal on `Ã` is
`ρ_Ã = ρ_Aᵀ` (Remark 15), written `ρᵀ` below. -/
def purif (ρ : Matrix q q ℂ) : Matrix (q × q) (q × q) ℂ :=
  ((1 : Matrix q q ℂ) ⊗ₖ msqrt ρ) * maxEnt q * ((1 : Matrix q q ℂ) ⊗ₖ msqrt ρ)

/-- The von Neumann entropy in bits, `S(ρ) = −Tr ρ log ρ`. -/
def vnEntropy (ρ : Matrix q q ℂ) : ℝ :=
  -(ρ * mlog2 ρ).trace.re

/-- The binary entropy in bits (p. 11), `h(p) = −(1 − p) log(1 − p) − p log p`, with
`0 log 0 = 0` (`Real.logb 2 0 = 0`). -/
def binEnt (p : ℝ) : ℝ :=
  -(1 - p) * Real.logb 2 (1 - p) - p * Real.logb 2 p

open Classical in
/-- `−log β` as an extended real (Eq. (22)): `+∞` when `β ≤ 0`, so `−log 0 = +∞` (no use of the
junk value `Real.logb 2 0 = 0`). -/
def negLog2 (β : ℝ) : EReal :=
  if β ≤ 0 then ⊤ else ((-Real.logb 2 β : ℝ) : EReal)

end FBConverseQC


