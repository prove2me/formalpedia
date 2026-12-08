-- Prove2me | Definitions.hex_fc.hex_4d.Def_AmortChanDiv_TraceClass
-- name    : AmortChanDiv_TraceClass
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:03.204716+00:00
-- url     : https://prove2.me/theorems/fc4dda2e-9341-5b87-8a32-f00b2abf838f
-- title:
--   Trace-class operators and the trace norm on a Hilbert space
-- statement:
--   Operators on a complex Hilbert space $H$ (possibly infinite-dimensional) are bounded operators `H →L[ℂ] H`; "positive semi-definite" is $0\le A$ in the Loewner order; $A^{1/2}$ is the continuous-functional-calculus square root.
--
--   * `posTrace T` $\in[0,\infty]$ is the supremum over finite orthonormal families $(v_i)$ of $\sum_i\operatorname{Re}\langle v_i,Tv_i\rangle$; for positive $T$ this is $\operatorname{Tr}T$.
--   * `opAbs T` $=|T|=(T^\dagger T)^{1/2}$, `traceNorm T` $=\|T\|_1=\operatorname{Tr}|T|$ ((2) with $p=1$), and `IsTraceClass T` means $\|T\|_1<\infty$.
--
--   **Formalization Note.** Mathlib has no trace class. The trace of a positive operator is the supremum of $\operatorname{Tr}[PTP]$ over finite-rank projections, which equals $\sum_i\langle e_i,Te_i\rangle$ in any orthonormal basis, so this definition is basis-free and agrees with the usual one.
-- source:
--   arXiv:1808.01498v2, (2) p. 5; Appendix B, Lemma 46, p. 49

import Mathlib

set_option autoImplicit false

open scoped ENNReal InnerProductSpace

noncomputable section

/-!
# Trace-class operators and the trace norm on a Hilbert space (Appendix B)

Wilde–Berta–Hirche–Kaur, arXiv:1808.01498v2, Appendix B, Lemma 46 (p. 49), and the Schatten
norms (2) (p. 5): `‖L‖₁ = Tr |L|`.

Operators on a complex Hilbert space `H` (possibly infinite-dimensional) are bounded operators
`H →L[ℂ] H`; positive semidefinite means `0 ≤ A` in the Loewner order (Mathlib's
`ContinuousLinearMap` star order: self-adjoint with `⟨x, A x⟩ ≥ 0`). `A^{1/2}` is the continuous
functional calculus square root `CFC.sqrt A`, and `|T| = (T† T)^{1/2}`.

* `posTrace T ∈ [0, ∞]` is the supremum over finite orthonormal families `v_1, …, v_m` of
  `Σ_i Re⟨v_i, T v_i⟩`; for a positive operator this is its trace `Tr T` (the supremum of
  `Tr[P T P]` over finite-rank projections, equal to `Σ_i ⟨e_i, T e_i⟩` in any orthonormal basis).
* `traceNorm T = posTrace |T| = Tr |T| ∈ [0, ∞]`, and `T` is trace class iff `‖T‖₁ < ∞`.
-/

namespace AmortChanDiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trace `Tr T ∈ [0, ∞]` of a positive operator: supremum over finite orthonormal families
`(v_i)` of `Σ_i Re⟨v_i, T v_i⟩`. -/
def posTrace (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (v : Fin m → H) (_ : Orthonormal ℂ v),
    ENNReal.ofReal (∑ i, RCLike.re ⟪v i, T (v i)⟫_ℂ)

/-- The absolute value `|T| = (T† T)^{1/2}`. -/
def opAbs (T : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt (star T * T)

/-- The trace norm `‖T‖₁ = Tr |T| ∈ [0, ∞]` ((2) with `p = 1`). -/
def traceNorm (T : H →L[ℂ] H) : ℝ≥0∞ :=
  posTrace (opAbs T)

/-- `T` is trace class: `‖T‖₁ < ∞`. -/
def IsTraceClass (T : H →L[ℂ] H) : Prop :=
  traceNorm T < ∞

end AmortChanDiv


