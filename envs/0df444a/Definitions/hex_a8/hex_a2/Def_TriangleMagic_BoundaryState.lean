-- Prove2me | Definitions.hex_a8.hex_a2.Def_TriangleMagic_BoundaryState
-- name    : TriangleMagic_BoundaryState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:29:47.540237+00:00
-- url     : https://prove2.me/theorems/a8a2c71b-68ea-5b19-b55d-2975b9cec6ea
-- title:
--   The boundary state $\rho^*$ of Appendix C, Eq. (C1)
-- statement:
--   For $n\ge1$ and $d=2^n$,
--   $$\rho^*=\frac{1/2}{d-1/2}\big(|0\rangle\langle0|+|+\rangle\langle+|+|{+i}\rangle\langle{+i}|\big)\otimes|0^{n-1}\rangle\langle0^{n-1}|+\frac{1}{d-1/2}\sum_{z\in\{0,1\}^n\setminus\{0^n,10^{n-1}\}}|z\rangle\langle z|,\qquad(C1)$$
--   where the single-qubit factor acts on the first qubit, so $z\notin\{0^n,10^{n-1}\}$ means that some qubit other than the first is $1$.
--
--   **Formalization Note** Defined by (C1); the equality with the form (C2) is a clause of the theorem `eq_C1_C3`.
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Appendix C, Eq. (C1), p. 12

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

/-!
# The boundary state `ρ*` of Appendix C, Eq. (C1)

arXiv:2512.16777v2, Appendix C, Eq. (C1), p. 12 (equivalently Eq. (C2), and Eq. (4), p. 4).
-/

namespace TriangleMagic

/-- Eq. (C1), with `d = 2ⁿ`:
`ρ* = (1/2)/(d − 1/2) (|0⟩⟨0| + |+⟩⟨+| + |+i⟩⟨+i|) ⊗ |0^{n−1}⟩⟨0^{n−1}|
      + 1/(d − 1/2) ∑_{z ∈ {0,1}ⁿ ∖ {0ⁿ, 10^{n−1}}} |z⟩⟨z|`;
the single-qubit factor acts on the first qubit (qubit `0`), and `z ∉ {0ⁿ, 10^{n−1}}` means that
some qubit other than the first is `1`. -/
noncomputable def rhoStar (n : ℕ) [NeZero n] : Mat n :=
  open Classical in
  (((1 / 2 : ℝ) / ((2 : ℝ) ^ n - 1 / 2) : ℝ) : ℂ) •
      embedFirst (proj ket0 + proj ketPlus + proj ketPlusI) +
    (((1 : ℝ) / ((2 : ℝ) ^ n - 1 / 2) : ℝ) : ℂ) •
      Matrix.diagonal (fun z : Fin n → Bool =>
        if ∀ i : Fin n, i ≠ 0 → z i = false then (0 : ℂ) else 1)

end TriangleMagic


