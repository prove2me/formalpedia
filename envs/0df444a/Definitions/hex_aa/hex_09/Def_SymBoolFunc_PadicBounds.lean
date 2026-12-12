-- Prove2me | Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
-- name    : SymBoolFunc_PadicBounds
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:27:52.183291+00:00
-- url     : https://prove2.me/theorems/aa094126-bec9-5cbb-9298-54b3e3c3254f
-- title:
--   The $p$-adic absolute value on the algebraic closure $\overline{\mathbb Q_p}$
-- statement:
--   - **`padicClosureValue p`**: for a prime $p$, the absolute value $|\cdot|_p$ on the algebraic closure $\overline{\mathbb Q_p}$ obtained as the spectral norm, i.e. the unique multiplicative extension of the $p$-adic norm of $\mathbb Q_p$. The `@[simp]` lemmas state that on rationals and on integers it agrees with the usual $p$-adic norm $\|q\|_p$.
--
--   Lemma 5.4 (*Arithmetic of a bounded block*, Section 5.3) proves integrality of the recurrence coefficients $p$-adically. If a characteristic coefficient were nonintegral, some product of $j$ roots would have $p$-adic absolute value at least $p$, "even over an extension containing the roots". The absolute value on $\overline{\mathbb Q_p}$ supplies such an extension in the formalization.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.3, proof of Lemma 5.4 (p-adic integrality argument). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/PadicBounds.lean

import Mathlib

namespace SymBoolFunc

variable (p : ℕ) [hp : Fact p.Prime]

/-- The multiplicative extension of the p-adic norm to its algebraic closure. -/
noncomputable def padicClosureValue : AbsoluteValue (AlgebraicClosure ℚ_[p]) ℝ where
  toFun := (spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])).toMulRingNorm
  map_mul' := map_mul _
  nonneg' := apply_nonneg _
  eq_zero' _ := map_eq_zero_iff_eq_zero _
  add_le' := map_add_le_add _

@[simp]
theorem padicClosureValue_rat (q : ℚ) :
    padicClosureValue p (q : AlgebraicClosure ℚ_[p]) = ‖(q : ℚ_[p])‖ := by
  change spectralNorm ℚ_[p] (AlgebraicClosure ℚ_[p])
    (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (q : ℚ_[p])) = _
  exact spectralNorm_extends _

@[simp]
theorem padicClosureValue_int (z : ℤ) :
    padicClosureValue p (z : AlgebraicClosure ℚ_[p]) = ‖(z : ℚ_[p])‖ := by
  simpa using padicClosureValue_rat p (z : ℚ)

end SymBoolFunc


