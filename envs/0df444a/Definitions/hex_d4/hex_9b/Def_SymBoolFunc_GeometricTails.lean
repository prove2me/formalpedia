-- Prove2me | Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
-- name    : SymBoolFunc_GeometricTails
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:31:20.401333+00:00
-- url     : https://prove2.me/theorems/d49bd815-cb1f-5cf7-9abf-f74bc117a05a
-- title:
--   The geometric-tail (Meixner) polynomial $\psi_{m,q}(j)$
-- statement:
--   - **`geomTailPoly m q`**: for $m\ge0$ and real $q$, the polynomial in $j$
--   $$\psi_{m,q}(j)=\sum_{a=0}^{m}(-1)^a\binom ma q^{m-a}(1-q)^a\binom{j-1}a,\qquad \binom{j-1}a=\frac{(j-1)^{\underline a}}{a!},$$
--   as a complex polynomial; $(j-1)^{\underline a}$ is the falling factorial.
--
--   This is the polynomial of Section 9.2. It has degree $m$, satisfies $\psi_{m,q}(0)=1$, and is a normalized Meixner polynomial, $\psi_{m,q}(j)=q^mM_m(j-1;1,q)$. By Lemma 9.1 (*Geometric tails*), $\sum_{j\ge1}q^j|\psi_{m,q}(j)|\le q^{(m+2)/2}/(1-q)$, with a bound on complex disks. With $q=q_t$ it gives the weights that equal $\binom nt$ at the defect and are tiny to its left (Section 9). With $q=q_0=129/130$ it gives the elementary endpoint test of Section 10.2.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.2 (definition of $\psi_{m',q}$, Lemma 9.1); also Section 10.2. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/GeometricTails.lean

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

namespace SymBoolFunc

open Polynomial Finset Metric
open scoped ComplexConjugate

/-- The geometric-tail polynomial `ψ_{m,q}` as a complex polynomial in `j`; here
`C(j-1, a) = (j-1)^{\underline a}/a!`. -/
noncomputable def geomTailPoly (m : ℕ) (q : ℝ) : ℂ[X] :=
  ∑ a ∈ range (m + 1),
    C ((-1 : ℂ) ^ a * (m.choose a : ℂ) * (q : ℂ) ^ (m - a) * (1 - (q : ℂ)) ^ a /
      (a.factorial : ℂ)) * (descPochhammer ℂ a).comp (X - 1)

end SymBoolFunc


