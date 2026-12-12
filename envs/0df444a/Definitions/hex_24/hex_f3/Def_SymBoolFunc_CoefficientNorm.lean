-- Prove2me | Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
-- name    : SymBoolFunc_CoefficientNorm
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:26:53.552035+00:00
-- url     : https://prove2.me/theorems/24f38d54-b9b7-53d9-a997-341e7bc24de1
-- title:
--   The coefficient norm $\|g\|_1=\sum_j|g_j|$ of a complex polynomial
-- statement:
--   - **`coeffL1Norm P`** $=\|P\|_1=\sum_j|[z^j]P|$ for $P\in\mathbb C[z]$ (notation of Section 3.1).
--
--   The `@[simp]` lemmas: $\|0\|_1=0$, $\|cz^j\|_1=|c|$, $\|c\|_1=|c|$, $\|1\|_1=1$, $\|cP\|_1=|c|\,\|P\|_1$ and $\|-P\|_1=\|P\|_1$.
--
--   The norm $\|A\|_1=H_A\le8d^2$ bounds the short integer annihilator (Lemma 5.1, eq. (5.1)). The heights $h=\max(1,\log\|\widehat A\|_1)$ of Lemma 6.1 and Proposition 6.6, and $h_A$ of Proposition 5.8, are built from it.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.1 (Conventions: $\|g\|_1$); used in Lemma 5.1, Proposition 5.8, Lemma 6.1, Proposition 6.6. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CoefficientNorm.lean

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion

namespace SymBoolFunc

open Polynomial Finset

/-- The coefficient `ℓ¹` norm of a complex polynomial. -/
noncomputable def coeffL1Norm (P : ℂ[X]) : ℝ := P.sum (fun _ c ↦ ‖c‖)

@[simp] theorem coeffL1Norm_zero : coeffL1Norm 0 = 0 := by simp [coeffL1Norm]

@[simp] theorem coeffL1Norm_monomial (j : ℕ) (c : ℂ) :
    coeffL1Norm (monomial j c) = ‖c‖ := by simp [coeffL1Norm]

@[simp] theorem coeffL1Norm_C (c : ℂ) : coeffL1Norm (C c) = ‖c‖ := by
  simp [coeffL1Norm]

@[simp] theorem coeffL1Norm_one : coeffL1Norm 1 = 1 := by
  simpa using coeffL1Norm_C 1

theorem coeffL1Norm_C_mul (c : ℂ) (P : ℂ[X]) :
    coeffL1Norm (C c * P) = ‖c‖ * coeffL1Norm P := by
  rw [← smul_eq_C_mul, coeffL1Norm, sum_smul_index _ _ _ (fun _ ↦ norm_zero)]
  simp only [norm_mul, coeffL1Norm, sum_def, mul_sum]

@[simp] theorem coeffL1Norm_neg (P : ℂ[X]) : coeffL1Norm (-P) = coeffL1Norm P := by
  simpa using coeffL1Norm_C_mul (-1) P

end SymBoolFunc


