-- Prove2me | Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
-- name    : SymBoolFunc_RationalCoeff
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:29:37.609239+00:00
-- url     : https://prove2.me/theorems/20b5d43e-bff8-57ef-ba27-7440a34d3948
-- title:
--   Power-series coefficients $[z^j](N/D)$ of a rational function, and $\mathcal D_1(z)=\prod_j(1-\overline{a_j}z)$
-- statement:
--   - **`rationalCoeff N D j`** $=[z^j]\bigl(N(z)/D(z)\bigr)$, the $j$-th coefficient of the formal power series $N\cdot D^{-1}$ for $N,D\in\mathbb C[z]$.
--   - **`modelDen a`** $=\mathcal D_1(z)=\prod_{j=1}^K(1-\overline{a_j}z)$ for $a_1,\ldots,a_K\in\mathbb C$ (Lemma 6.4).
--
--   The coefficients $\phi_j$ of the filter ratio $\mathcal C/\mathcal D$ (Definition 6.2) and the Taylor coefficients $\mathsf g_j$ of $A(\lambda(x))/Q(x)$ (Section 9.3) are of this form. The polynomial $\mathcal D_1$ is the denominator of the model space in Lemmas 6.4–6.5.
--
--   **Formalization Note.** Mathlib's inverse of a power series with zero constant term is $0$, so `rationalCoeff` has its intended meaning only when $D(0)\neq0$, as in all applications.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.2 (Definition 6.2, coefficients $\phi_j$), Section 6.3 (Lemma 6.4), Section 9.3 (coefficients $\mathsf g_j$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RationalCoeff.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

/-- The coefficient `[z^j](N/D)` of the power series of a quotient of polynomials. -/
noncomputable def rationalCoeff (N D : ℂ[X]) (j : ℕ) : ℂ :=
  PowerSeries.coeff j ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹)

/-- The polynomial `𝒟₁(z) = ∏_j (1 - \bar{a_j} z)` of Lemma `lem:model-space-tail`. -/
noncomputable def modelDen {K : ℕ} (a : Fin K → ℂ) : ℂ[X] :=
  ∏ j, (1 - C (conj (a j)) * X)

end SymBoolFunc


