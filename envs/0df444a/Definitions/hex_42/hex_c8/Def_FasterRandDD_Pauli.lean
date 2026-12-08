-- Prove2me | Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
-- name    : FasterRandDD_Pauli
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:18.567028+00:00
-- url     : https://prove2.me/theorems/42c8758a-0a9c-5f85-b560-e3c2a3c2010b
-- title:
--   n-qubit Pauli strings, the 1-local system–bath coupling and its strength J, and Pauli coefficients E_P
-- statement:
--   The system of $n$ qubits has the computational basis $\{0,1\}^n$; operators on $\mathcal H_S\otimes\mathcal H_B$ are matrices indexed by (system basis) $\times$ (bath basis), norms are operator norms.
--
--   - **Pauli matrices** $\sigma_0=I,\ \sigma_1=X,\ \sigma_2=Y,\ \sigma_3=Z$; **Pauli strings** $P_a=\sigma_{a_1}\otimes\cdots\otimes\sigma_{a_n}$ for $a\in\{0,1,2,3\}^n$; the identity string $I^{\otimes n}$; $\sigma_\alpha$ on qubit $j$ ($X_j,Y_j,Z_j$); global pulses $\sigma_\alpha^{\otimes n}$.
--   - **1-local coupling** (p. 3, Example): $H_{SB}=\sum_{j=1}^n (X_j\otimes B_{X,j}+Y_j\otimes B_{Y,j}+Z_j\otimes B_{Z,j})$ and its strength $J=\sum_{j=1}^n(\|B_{X,j}\|+\|B_{Y,j}\|+\|B_{Z,j}\|)$.
--   - **Pauli coefficients** (p. 4, Eq. (S136)): $E_P=2^{-n}\operatorname{tr}_S((P\otimes I_B)D)$, so that $D=\sum_P P\otimes E_P$ over all $4^n$ strings.
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, p. 3 (Example before Eq. (11)), p. 4 (expansion before Eq. (13)), Eq. (S136), pp. 3-4 and SM p. 15 (PDF pp. 3, 4, 22)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

/-!
n-qubit Pauli strings, the 1-local system–bath coupling, its strength `J`, and the Pauli
coefficients `E_P` of an operator on system ⊗ bath — Yi, Kim, Marvian, *Faster Randomized
Dynamical Decoupling*, arXiv:2409.18369v2, main text p. 3 (Example before Eq. (11)), p. 4
(expansion `D = Σ_P P ⊗ E_P` before Eq. (13)), SM p. 15, Eq. (S136) (PDF pp. 3, 4, 22).

The system of `n` qubits has basis `Qubits n = Fin n → Fin 2`; an operator on system ⊗ bath is a
matrix indexed by `Qubits n × b` (Mathlib's Kronecker convention `⊗ₖ`). Operator norms are the
`L²` operator norms.
-/

noncomputable section

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace FasterRandDD

/-- The basis of `n` qubits. -/
abbrev Qubits (n : ℕ) := Fin n → Fin 2

/-- The Pauli matrices `σ₀ = I`, `σ₁ = X`, `σ₂ = Y`, `σ₃ = Z`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- The `n`-qubit Pauli string `σ_{a₁} ⊗ ⋯ ⊗ σ_{aₙ}`. -/
def pauliString {n : ℕ} (a : Fin n → Fin 4) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun i j => ∏ k, pauli (a k) (i k) (j k)

/-- The identity string `I^{⊗n}`. -/
def idString (n : ℕ) : Fin n → Fin 4 := fun _ => 0

/-- `σ_α` acting on qubit `j` only (`X_j`, `Y_j`, `Z_j` for `α = 1, 2, 3`). -/
def localPauli (n : ℕ) (j : Fin n) (α : Fin 4) : Matrix (Qubits n) (Qubits n) ℂ :=
  pauliString (Pi.single j α)

/-- The global pulse `σ_α^{⊗n}` (`I^{⊗n}, X^{⊗n}, Y^{⊗n}, Z^{⊗n}` for `α = 0, 1, 2, 3`). -/
def globalPauli (n : ℕ) (α : Fin 4) : Matrix (Qubits n) (Qubits n) ℂ :=
  pauliString (fun _ => α)

/-- The 1-local system–bath interaction
`H_SB = Σ_{j=1}^n (X_j ⊗ B_{X,j} + Y_j ⊗ B_{Y,j} + Z_j ⊗ B_{Z,j})`, with
`B j 0, B j 1, B j 2 = B_{X,j}, B_{Y,j}, B_{Z,j}`. -/
def localCoupling {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (B : Fin n → Fin 3 → Matrix b b ℂ) : Matrix (Qubits n × b) (Qubits n × b) ℂ :=
  ∑ j, ∑ α : Fin 3, localPauli n j α.succ ⊗ₖ B j α

/-- The coupling strength `J = Σ_{j=1}^n (‖B_{X,j}‖ + ‖B_{Y,j}‖ + ‖B_{Z,j}‖)` (operator norms). -/
def couplingStrength {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (B : Fin n → Fin 3 → Matrix b b ℂ) : ℝ :=
  ∑ j, ∑ α : Fin 3, ‖B j α‖

/-- The Pauli coefficient `E_P = 2^{-n} tr_S((P ⊗ I_B) D)` of an operator `D` on system ⊗ bath,
so that `D = Σ_P P ⊗ E_P` over all `4ⁿ` Pauli strings `P`. -/
def pauliCoeff {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (D : Matrix (Qubits n × b) (Qubits n × b) ℂ) (a : Fin n → Fin 4) : Matrix b b ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • WildeQIT.partialTraceLeft ((pauliString a ⊗ₖ (1 : Matrix b b ℂ)) * D)

end FasterRandDD


