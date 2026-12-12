-- Prove2me | Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
-- name    : SymBoolFunc_SequencePolynomial
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:21:53.457651+00:00
-- url     : https://prove2.me/theorems/97af3707-d2ac-557e-b1c3-fb2ea5e9d03c
-- title:
--   The forward shift $\mathsf S$ on two-sided sequences
-- statement:
--   - **`sequenceShift`**: the $K$-linear operator $\mathsf S$ on two-sided sequences $y:\mathbb Z\to K$, $(\mathsf Sy)_k=y_{k+1}$.
--
--   Section 3.1 fixes this notation, together with $(g(\mathsf S)y)_k=\sum_jg_jy_{k+j}$. Polynomials act on sequences through $\mathsf S$ (Mathlib's `aeval`), which defines components of recurrences, the retained recurrence $v$ of Lemma 6.3, and the relations $A(\mathsf S)y=0$, $\mathcal D(\mathsf S)\omega=0$ used throughout Sections 5–9.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.1 (Conventions: the shift $\mathsf S$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/SequencePolynomial.lean

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- The forward shift on two-sided sequences. -/
def sequenceShift : Module.End K (ℤ → K) where
  toFun y k := y (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SymBoolFunc


