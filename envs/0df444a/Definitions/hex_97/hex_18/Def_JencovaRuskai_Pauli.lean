-- Prove2me | Definitions.hex_97.hex_18.Def_JencovaRuskai_Pauli
-- name    : JencovaRuskai_Pauli
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:17.822341+00:00
-- url     : https://prove2.me/theorems/9718b5bb-a6aa-522a-ae98-9a9270b3d7bd
-- title:
--   Generalized Pauli operators and the block matrix $A_{123}$ of Eq. (61)
-- statement:
--   On $\mathbb C^d$ with standard basis $e_0,\dots,e_{d-1}$: the shift $X e_k=e_{k+1}$ (indices mod $d$), the clock $Ze_k=e^{2\pi ik/d}e_k$, and the $d^2$ generalized Pauli operators $W_{(j,k)}=X^jZ^k$, $j,k\in\{0,\dots,d-1\}$ (the paper's $j,k=1,\dots,d$ give the same set since $X^d=Z^d=I$).
--
--   For $A_{12}$ on $\mathcal H_1\otimes\mathbb C^d$, Eq. (61): $A_{123}=\sum_\nu (I_1\otimes W_\nu)A_{12}(I_1\otimes W_\nu)^*\otimes|e_\nu\rangle\langle e_\nu|$, the block diagonal matrix on $\mathcal H_1\otimes\mathbb C^d\otimes\mathbb C^{d^2}$ whose blocks are $(I_1\otimes W_\nu)A_{12}(I_1\otimes W_\nu)^*$, $\nu$ running over the $d^2$ Pauli operators.
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Section 2.3, p. 9, and Eq. (61), p. 18

import Mathlib

set_option autoImplicit false

/-!
# Generalized Pauli operators and the block matrix `A_123` of Eq. (61)

Jenčová and Ruskai, arXiv:0903.2895v4, Section 2.3 (p. 9) and Eq. (61) (p. 18).
-/

noncomputable section

namespace JencovaRuskai

open Matrix
open scoped Kronecker

/-- The shift `X|e_k⟩ = |e_{k+1}⟩` (indices mod `d`) on `ℂ^d` (Section 2.3, p. 9). -/
def shiftX (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if (i : ℕ) = ((j : ℕ) + 1) % d then 1 else 0

/-- The clock `Z|e_k⟩ = e^{2πik/d}|e_k⟩` on `ℂ^d` (Section 2.3, p. 9; basis labelled
`k = 0, …, d − 1`). -/
def clockZ (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / d)

/-- The `d²` generalized Pauli operators `W_{(j,k)} = X^j Z^k`, `j, k ∈ {0, …, d − 1}`
(Section 2.3, p. 9; the paper's `j, k = 1, …, d` give the same set since `X^d = Z^d = I`). -/
def pauliW (d : ℕ) (jk : Fin d × Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  shiftX d ^ (jk.1 : ℕ) * clockZ d ^ (jk.2 : ℕ)

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Eq. (61), p. 18: for `A_12` on `H_1 ⊗ ℂ^d`,
`A_123 = Σ_ν (I_1 ⊗ W_ν) A_12 (I_1 ⊗ W_ν)* ⊗ |e_ν⟩⟨e_ν|`, the block diagonal matrix on
`H_1 ⊗ ℂ^d ⊗ ℂ^{d²}` (indexed by `m × (Fin d × (Fin d × Fin d))`) with blocks
`(I_1 ⊗ W_ν) A_12 (I_1 ⊗ W_ν)*`, `ν` ranging over the `d²` generalized Pauli operators. -/
def blockPauli {d : ℕ} (A : Matrix (m × Fin d) (m × Fin d) ℂ) :
    Matrix (m × (Fin d × (Fin d × Fin d))) (m × (Fin d × (Fin d × Fin d))) ℂ :=
  fun a a' =>
    if a.2.2 = a'.2.2 then
      (((1 : Matrix m m ℂ) ⊗ₖ pauliW d a.2.2) * A * ((1 : Matrix m m ℂ) ⊗ₖ pauliW d a.2.2)ᴴ)
        (a.1, a.2.1) (a'.1, a'.2.1)
    else 0

end JencovaRuskai


