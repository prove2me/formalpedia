-- Prove2me | Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
-- name    : SymBoolFunc_ModelSpace
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:30:50.878654+00:00
-- url     : https://prove2.me/theorems/d8a96956-72da-52bf-9d31-8ced74815283
-- title:
--   The circle norm $\int_{\mathbb T}|f|^2\,d\mu$ with normalized Haar measure
-- statement:
--   - **`circleNormSq f`** $=\displaystyle\int_{\mathbb R/\mathbb Z}\bigl|f(e^{2\pi it})\bigr|^2\,dt=\int_{\mathbb T}|f|^2\,\frac{d\theta}{2\pi}$, for $f:\mathbb C\to\mathbb C$, integrated against the Haar probability measure.
--
--   For $f$ holomorphic on a neighbourhood of the closed disk this is $\|f\|_2^2=\sum_j|[z^j]f|^2$, the norm of Section 3.1 for power series. Lemma 6.4 (*Model-space tail*) bounds the weighted coefficient sums of $f=\varrho_1/\mathcal D_1$ by $16^K\|f\|_2^2$. Lemma 6.3(a) and Proposition 6.6 use the same norm.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.3, Lemma 6.4 (Model-space tail); also Lemma 6.3(a). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ModelSpace.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace

namespace SymBoolFunc

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

/-- `∫_𝕋 |f|²` for the Haar probability measure. -/
noncomputable def circleNormSq (f : ℂ → ℂ) : ℝ :=
  ∫ t, ‖f (unitCircleParam t)‖ ^ 2 ∂AddCircle.haarAddCircle

end SymBoolFunc


