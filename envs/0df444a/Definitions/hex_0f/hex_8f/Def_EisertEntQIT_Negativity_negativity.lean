-- Prove2me | Definitions.hex_0f.hex_8f.Def_EisertEntQIT_Negativity_negativity
-- name    : EisertEntQIT_Negativity_negativity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:05:52.406542+00:00
-- url     : https://prove2.me/theorems/0f8faedf-8cce-5b3a-a3dc-a14d5f936e80
-- title:
--   The negativity $E_N(\sigma)=\|\sigma^{T_B}\|-1$
-- statement:
--   For an operator $\sigma$ on $\mathbb C^m\otimes\mathbb C^n$, the **negativity** is $E_N(\sigma)=\|\sigma^{T_B}\|-1$ (Eq. (2.15), p. 24), with $\|\cdot\|$ the trace norm and $T_B$ the partial transpose with respect to Bob.
--
--   **Formalization Note** This is the book's normalization, twice the Vidal–Werner negativity $(\|\sigma^{T_B}\|-1)/2$ used by the platform's `QAlgorithms.Entanglement.negativity`, which is therefore not reused.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.1, Eq. (2.15), p. 24

import Mathlib
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic

set_option autoImplicit false

/-!
# The negativity `E_N(σ) = ‖σ^{T_B}‖ − 1`

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, Eq. (2.15),
p. 24. The trace norm is `‖A‖ = tr √(A†A)` (footnote 1, p. 21) and the partial transpose is
taken with respect to `B` (Eq. (1.27), p. 16). This is the book's normalization, twice the
Vidal–Werner negativity `(‖σ^{T_B}‖ − 1)/2`.
-/

namespace EisertEntQIT.Negativity

open Matrix

/-- The negativity `E_N(σ) = ‖σ^{T_B}‖ − 1` (Eq. (2.15), p. 24). -/
noncomputable def negativity {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (σ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  traceNorm (partialTransposeB σ) - 1

end EisertEntQIT.Negativity


