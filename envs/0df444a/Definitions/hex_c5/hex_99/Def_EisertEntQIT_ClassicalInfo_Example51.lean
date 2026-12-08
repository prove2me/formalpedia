-- Prove2me | Definitions.hex_c5.hex_99.Def_EisertEntQIT_ClassicalInfo_Example51
-- name    : EisertEntQIT_ClassicalInfo_Example51
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:37.551007+00:00
-- url     : https://prove2.me/theorems/c599ad00-db19-5bc8-b9b1-4323e6a8ae83
-- title:
--   The state vectors $|\psi\rangle$ (5.3) and $|\varphi\rangle$ (5.4) of Example 5.1
-- statement:
--   Alice holds qubits $A_1,A_2$ and Bob $B_1,B_2$; $\mathcal H_A=\mathcal H_{A_1}\otimes\mathcal H_{A_2}$, $\mathcal H_B=\mathcal H_{B_1}\otimes\mathcal H_{B_2}$ (5.2).
--
--   * $|\psi\rangle=(|0000\rangle+|0011\rangle+|1100\rangle+|1111\rangle)_{A_1B_1A_2B_2}/2$ (5.3): two Bell pairs $A_1B_1$ and $A_2B_2$.
--   * $|\varphi\rangle=(|0000\rangle+|0110\rangle+|1001\rangle+|1111\rangle)_{A_1B_1A_2B_2}/2$ (5.4): the roles of $B_1$ and $B_2$ interchanged.
--
--   **Formalization Note** A basis label of $\mathcal H_A\otimes\mathcal H_B$ is $((a_1,a_2),(b_1,b_2))$; $|\psi\rangle$ has amplitude $1/2$ where $a_1=b_1$ and $a_2=b_2$, $|\varphi\rangle$ where $a_1=b_2$ and $a_2=b_1$.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 5.1, Eqs. (5.1)–(5.4), p. 88

import Mathlib

/-!
# The two state vectors of Example 5.1 (Eqs. (5.1)–(5.4), p. 88, PDF 98)

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, Example 5.1.
Alice holds qubits `A1, A2`, Bob holds `B1, B2`; `H_A = H_{A1} ⊗ H_{A2}`, `H_B = H_{B1} ⊗ H_{B2}`
(5.2), so a basis label of `H_A ⊗ H_B` is `((a₁, a₂), (b₁, b₂))`.
-/

namespace EisertEntQIT.ClassicalInfo

/-- `|ψ⟩ = (|00⟩_{A1B1} + |11⟩_{A1B1}) ⊗ (|00⟩_{A2B2} + |11⟩_{A2B2})/2` (Eqs. (5.1), (5.3)), as a vector
of `H_A ⊗ H_B`, `H_A = H_{A1} ⊗ H_{A2}`, `H_B = H_{B1} ⊗ H_{B2}` (5.2): the label is
`((a₁, a₂), (b₁, b₂))`. -/
noncomputable def ex51Psi : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ :=
  fun x => if x.1.1 = x.2.1 ∧ x.1.2 = x.2.2 then (1 / 2 : ℂ) else 0

/-- `|φ⟩ = (|0000⟩ + |0110⟩ + |1001⟩ + |1111⟩)_{A1B1A2B2}/2` (Eq. (5.4)): the roles of `B1` and `B2`
interchanged. -/
noncomputable def ex51Phi : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ :=
  fun x => if x.1.1 = x.2.2 ∧ x.1.2 = x.2.1 then (1 / 2 : ℂ) else 0

end EisertEntQIT.ClassicalInfo


