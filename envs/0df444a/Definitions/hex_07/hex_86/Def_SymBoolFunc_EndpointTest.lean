-- Prove2me | Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
-- name    : SymBoolFunc_EndpointTest
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:31:44.044001+00:00
-- url     : https://prove2.me/theorems/0786e5ab-88fe-5985-ba0d-523f100f3dd9
-- title:
--   The endpoint test $f(x)=\psi_{m,q}\bigl((x-u)/2\bigr)$
-- statement:
--   - **`endpointTest m q u`**: the polynomial
--   $$f(x)=\psi_{m,q}\Bigl(\frac{x-u}2\Bigr),$$
--   where $\psi_{m,q}$ is the geometric-tail polynomial.
--
--   In Section 9.2 it is used with $q=q_t=t/(n-t)$, $u=n-2t$ and $m=\lfloor r/\sqrt\Lambda\rfloor$. Then $f(n-2k)=\psi(t-k)$, so the test has coefficient weights $\gamma_k=(-1)^k\binom nk\psi(t-k)$, equal to $(-1)^t\binom nt$ at $k=t$ and small to the left of $t$ (eq. (9.3)). Its transform $H_\psi=\mathcal Bf$ is bounded on the disk $|x|\le16u$ by (9.4). Multiplied by the approximant $G_A$, it gives the test $f_A$ of the endpoint comparison (Theorem 9.2).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.2 (the test $f(x)=\psi((x-u)/2)$, eqs. (9.3)–(9.4)). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointTest.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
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

open Polynomial Finset Metric

/-- The endpoint test `f(x) = ψ_{m,q}((x - u)/2)`. -/
noncomputable def endpointTest (m : ℕ) (q u : ℝ) : ℂ[X] :=
  (geomTailPoly m q).comp (C (1 / 2 : ℂ) * (X - C (u : ℂ)))

end SymBoolFunc


