-- Prove2me | Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
-- name    : SymBoolFunc_ElementaryEndpointTest
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:38:24.755818+00:00
-- url     : https://prove2.me/theorems/ae1815e1-6dae-53ac-838a-a71314c12653
-- title:
--   The elementary endpoint test $\varphi(i)=\psi_{L,q_0}(t-i)\bigl(1+(t-i)/u\bigr)^{L+1}$, $q_0=129/130$
-- statement:
--   Objects of the long-agreement case, Section 10.2 (*An elementary endpoint test*).
--
--   - **`qZero`** $=q_0=129/130$.
--   - **`Lend`** $=L=2000$, the fixed degree parameter. The paper only requires $L$ with $q_0^{(L+2)/2}/(1-q_0)<1/16$.
--   - **`endTestPoly t u`**: the polynomial in $i$
--   $$\varphi(i)=\psi_{L,q_0}(t-i)\Bigl(1+\frac{t-i}{u}\Bigr)^{L+1},$$
--   of degree $2L+1$ with $\varphi(t)=1$, where $\psi_{L,q_0}$ is the geometric-tail polynomial.
--
--   In Section 10.2 it is used with $u=u_*=N-2t$ for the period difference $Z'_i=Z_{i+Q_0}-Z_i$ on the grid $0,\ldots,N$. Both binomial tails are bounded by powers of $q_0$, so the moment $\sum_i(-1)^i\binom Ni\varphi(i)Z'_i$ is dominated by the term at $i=t$ and is nonzero. This contradicts the vanishing moments of $Z'$ and excludes long agreement with a defect.
--
--   **Formalization Note.** `Lend` is marked irreducible so that the numeral $2000$ is not unfolded during elaboration.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 10.2 (Long agreement), paragraph 'An elementary endpoint test'. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ElementaryEndpointTest.lean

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
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails

namespace SymBoolFunc

open Polynomial Finset

/-- `q₀ = 129/130`. -/
noncomputable def qZero : ℝ := 129 / 130

/-- The degree parameter `L` of the elementary endpoint test. -/
@[irreducible] def Lend : ℕ := 2000

/-- `φ(i) = ψ_L(t - i) (1 + (t-i)/u)^{L+1}` (Section 10.2). -/
noncomputable def endTestPoly (t u : ℕ) : ℂ[X] :=
  (geomTailPoly Lend qZero).comp (C (t : ℂ) - X) *
    (1 + (C (t : ℂ) - X) * C ((u : ℂ)⁻¹)) ^ (Lend + 1)

end SymBoolFunc


