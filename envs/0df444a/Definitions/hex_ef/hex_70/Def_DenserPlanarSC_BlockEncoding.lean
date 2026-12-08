-- Prove2me | Definitions.hex_ef.hex_70.Def_DenserPlanarSC_BlockEncoding
-- name    : DenserPlanarSC_BlockEncoding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:16.326333+00:00
-- url     : https://prove2.me/theorems/ef70aa78-645b-57bc-97c7-c7c98328a0a5
-- title:
--   Block-encoding: $(\langle0|\otimes I)U(|0\rangle\otimes I)=A$ (eq. (4.7))
-- statement:
--   A matrix $U$ on an $m$-qubit ancilla (compute) register $C$ and an $n$-qubit register $S$ **block-encodes** an $n$-qubit operator $A$ if its block on the all-zero ancilla string is $A$:
--   $$(\langle0\cdots0|_C\otimes I_S)\,U\,(|0\cdots0\rangle_C\otimes I_S)=A\qquad\text{(4.7)}.$$
--   In Theorem 1, $A=H/\|\alpha\|_1$ and the ancilla register is the whole compute register. Unitarity of $U$ is not part of this predicate; in Theorem 1 it holds because $U$ is the unitary of a protocol.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Section IV C, eq. (4.7), p. 32

import Mathlib
import Definitions.hex_a2.hex_83.Def_DenserPlanarSC_QubitGates

set_option autoImplicit false

noncomputable section

open Matrix

namespace DenserPlanarSC

/-!
# Block-encoding (eq. (4.7))

arXiv:2605.30455v1, Section IV C, eq. (4.7), p. 32.

A unitary `U` on an `m`-qubit ancilla register `C` and an `n`-qubit register `S` (basis
`QBasis m × QBasis n`, the ancilla first) block-encodes the `n`-qubit matrix `A` if its block on
the all-zero ancilla string is `A`:
`(⟨0…0|_C ⊗ I_S) U (|0…0⟩_C ⊗ I_S) = A`, i.e. `U (0, s) (0, s') = A s s'` for all `s, s'`.
In Theorem 1, `A = H/λ` and the ancilla register is the whole compute register.
-/

/-- `U` block-encodes `A`: the entries of `U` with both ancilla indices `|0…0⟩` are those of `A`
(eq. (4.7)). Unitarity of `U` is stated separately where it is required. -/
def IsBlockEncoding {m n : ℕ} (U : Matrix (QBasis m × QBasis n) (QBasis m × QBasis n) ℂ)
    (A : Op n) : Prop :=
  ∀ s s' : QBasis n, U (zeroString m, s) (zeroString m, s') = A s s'

end DenserPlanarSC


