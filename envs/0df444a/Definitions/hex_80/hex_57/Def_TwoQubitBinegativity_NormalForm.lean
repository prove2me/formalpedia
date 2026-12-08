-- Prove2me | Definitions.hex_80.hex_57.Def_TwoQubitBinegativity_NormalForm
-- name    : TwoQubitBinegativity_NormalForm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:01.026832+00:00
-- url     : https://prove2.me/theorems/8057de70-8e53-558a-aa85-27774840bb9a
-- title:
--   Bell basis $(|\psi^-\rangle,|\psi^+\rangle,|\phi^-\rangle,|\phi^+\rangle)$ and the normal form of Eq. (2)
-- statement:
--   On $\mathbb C^2\otimes\mathbb C^2$ with product basis $|ab\rangle$ (Alice's qubit first), the Bell vectors are $|\psi^\pm\rangle=(|01\rangle\pm|10\rangle)/\sqrt2$ and $|\phi^\pm\rangle=(|00\rangle\pm|11\rangle)/\sqrt2$, ordered as $(|e_0\rangle,|e_1\rangle,|e_2\rangle,|e_3\rangle)=(|\psi^-\rangle,|\psi^+\rangle,|\phi^-\rangle,|\phi^+\rangle)$.
--
--   A $4\times4$ matrix $P$ is **in the normal form of Eq. (2)** if
--   $$P=\frac1N\sum_{i=0}^{3}p_i\,(A\otimes B)|e_i\rangle\langle e_i|(A^\dagger\otimes B^\dagger)$$
--   for some $N>0$, weights $p_i\ge0$ with $\sum_ip_i=1$, $p_0$ the largest and $p_3$ the smallest of the $p_i$, and complex $2\times2$ matrices $A,B$ with $\det A=\det B=1$.
--
--   **Formalization Note** All conventions the paper fixes "without loss of generality" on p. 1 (Bell basis order, $p_0$ largest, $p_3$ smallest, $\det A=\det B=1$; footnote [9]) are part of the definition. $A\otimes B$ is the Kronecker product with $A$ on the first qubit. The Bell vectors are the published `BBPSSW.Distill.bellVec`, listed in this paper's order.
-- source:
--   S. Ishizaka, Binegativity and geometry of entangled states in two qubits, arXiv:quant-ph/0308056v3, Eqs. (1)-(3), p. 1 (and footnote [9], p. 4)

import Mathlib
import Definitions.hex_d6.hex_64.Def_BBPSSW_Distill_BellLabel
import Definitions.hex_f9.hex_42.Def_BBPSSW_Distill_bellVec

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace TwoQubitBinegativity

open BBPSSW.Distill (BellLabel bellVec)

/-!
# Bell basis and the normal form of Eq. (2)

Ishizaka, *Binegativity and geometry of entangled states in two qubits*,
arXiv:quant-ph/0308056v3, Eqs. (1)-(3) and footnote [9], p. 1 (and p. 4 for [9]).

Two-qubit vectors are functions `Fin 2 × Fin 2 → ℂ`; the pair `(a, b)` is the product basis
vector `|a⟩ ⊗ |b⟩ = |ab⟩`, Alice's (first) qubit first. Local operators act through the
Kronecker product `A ⊗ₖ B`, with `(A ⊗ₖ B) (a, b) (a', b') = A a a' * B b b'`.
-/

/-- The Bell basis in the paper's fixed order
`(|e₀⟩, |e₁⟩, |e₂⟩, |e₃⟩) = (|ψ⁻⟩, |ψ⁺⟩, |φ⁻⟩, |φ⁺⟩)` (p. 1), with
`|ψ±⟩ = (|01⟩ ± |10⟩)/√2` and `|φ±⟩ = (|00⟩ ± |11⟩)/√2`: the published Bell vectors
`BBPSSW.Distill.bellVec` (same vectors, same `Fin 2 × Fin 2` indexing, Alice first), read as
plain functions `Fin 2 × Fin 2 → ℂ` and listed in this paper's order. -/
def bell : Fin 4 → Fin 2 × Fin 2 → ℂ :=
  fun i => WithLp.ofLp (bellVec (![BellLabel.psiMinus, BellLabel.psiPlus, BellLabel.phiMinus,
    BellLabel.phiPlus] i))

/-- **Normal form of Eq. (2)** (p. 1): `P` is in the normal form of Eq. (2) when
`P = (1/N) Σ_{i=0}^{3} pᵢ (A ⊗ B)|eᵢ⟩⟨eᵢ|(A† ⊗ B†)` with
* `N > 0` (the normalization),
* `pᵢ ≥ 0` and `Σᵢ pᵢ = 1` (Bell-diagonal weights),
* the Bell basis fixed as `|eᵢ⟩ = {|ψ⁻⟩, |ψ⁺⟩, |φ⁻⟩, |φ⁺⟩}`,
* `p₀` the largest and `p₃` the smallest of the `pᵢ`,
* `A`, `B` complex `2 × 2` matrices with `det A = det B = 1`.
These are the conventions the paper fixes "without loss of generality" on p. 1 (and footnote
[9]); they are part of the definition here. -/
def IsNormalForm2 (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ N : ℝ, 0 < N ∧ ∃ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, p i ≤ p 0) ∧ (∀ i, p 3 ≤ p i) ∧
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 ∧ B.det = 1 ∧
      P = ((1 / N : ℝ) : ℂ) • ∑ i, ((p i : ℝ) : ℂ) •
        ((A ⊗ₖ B) * Matrix.vecMulVec (bell i) (star (bell i)) * (A ⊗ₖ B)ᴴ)

-- sanity: the published vectors in this paper's order
example : bell 0 (0, 1) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧ bell 0 (1, 0) = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
    bell 2 (1, 1) = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧ bell 3 (1, 1) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [bell, bellVec]

end TwoQubitBinegativity


