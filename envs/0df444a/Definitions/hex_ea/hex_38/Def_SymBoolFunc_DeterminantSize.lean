-- Prove2me | Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
-- name    : SymBoolFunc_DeterminantSize
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:23:43.559942+00:00
-- url     : https://prove2.me/theorems/ea387682-81fe-5029-bbff-7211ae01c3ea
-- title:
--   The Hankel determinant size $D=4+\lceil 32\varepsilon^{-2}\log(8W)\rceil$
-- statement:
--   - **`arcDeterminantSize W ε`**: the integer
--   $$D=4+\Bigl\lceil\frac{32}{\varepsilon^2}\log(8W)\Bigr\rceil .$$
--
--   This is the choice (4.13) in the proof of Theorem 4.1 (Section 4.6). It makes the second condition $\varepsilon^2D\ge32\log(8W)$ of (4.10) in Lemma 4.3 hold automatically, so that all $D\times D$ integer Hankel determinants of a polynomial with a deep enough hole on the small arc vanish.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.6, eq. (4.13); condition (4.10) of Lemma 4.3. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/DeterminantSize.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial

namespace SymBoolFunc

/-- The integer size in equation `eq:hankel-size-choice`. -/
noncomputable def arcDeterminantSize (W ε : ℝ) : ℕ :=
  4 + ⌈32 / ε ^ 2 * Real.log (8 * W)⌉₊

end SymBoolFunc


