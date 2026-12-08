-- Prove2me | Definitions.hex_8d.hex_30.Def_ZSZLPCodes_TransitionSet
-- name    : ZSZLPCodes_TransitionSet
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:03.501307+00:00
-- url     : https://prove2.me/theorems/8d305af8-d83f-561e-bc4c-c0f13fc20b3d
-- title:
--   The transition set $T=\{a_ia_j^{-1}\}\cup\{b_ib_j^{-1}\}$ of eq. (75)
-- statement:
--   For $a=a_1+a_2+a_3$ and $b=b_1+b_2+b_3$ in $\mathbb F_2[G]$ written as sums of distinct group elements,
--   $$T=\{a_ia_j^{-1}: i\neq j\}\cup\{b_ib_j^{-1}: i\neq j\}\subseteq G\setminus\{1\}.$$
--   In Lean the terms $a_i$ are the elements of the support of $a$, so $T$ is defined for every $a,b$ and is the paper's set for trinomials.
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Appendix C.3, eq. (75), p. 53

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra

namespace ZSZLPCodes

/-!
# The transition set `T` (eq. (75))

arXiv:2607.27644v1, Appendix C.3, eq. (75) (p. 53).

For `a = a₁ + a₂ + a₃`, `b = b₁ + b₂ + b₃` written as sums of distinct group elements,
`T = {a_i a_j⁻¹ : i ≠ j} ∪ {b_i b_j⁻¹ : i ≠ j}`; the terms `a_i` are the support of `a`.
-/

variable {G : Type*} [Group G]

/-- The transition set `T` of eq. (75): ratios `a_i a_j⁻¹` of two distinct terms of `a` and
`b_i b_j⁻¹` of two distinct terms of `b`. -/
def transitions (a b : GA G) : Set G :=
  {s | ∃ i ∈ a.coeff.support, ∃ j ∈ a.coeff.support, i ≠ j ∧ s = i * j⁻¹} ∪
  {s | ∃ i ∈ b.coeff.support, ∃ j ∈ b.coeff.support, i ≠ j ∧ s = i * j⁻¹}

end ZSZLPCodes


