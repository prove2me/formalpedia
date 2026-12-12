-- Prove2me | Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
-- name    : SymBoolFunc_Prediction
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:32:44.292971+00:00
-- url     : https://prove2.me/theorems/4fec287d-62d3-5da8-9520-468b60dd2a02
-- title:
--   The height $h=\max(1,\log\|\widehat A\|_1)$ and the prediction bound $V\sqrt{ab}\,e^{h+\eta b+2\sqrt{2hb}}$
-- statement:
--   - **`intHeight A`** $=h=\max\bigl(1,\log\|\widehat A\|_1\bigr)$ for an integer polynomial $\widehat A$, where $\|\cdot\|_1$ is the coefficient $\ell^1$ norm.
--   - **`predictionBound V a b h η`**: the right-hand side of (6.1),
--   $$V\sqrt{ab}\,\exp\bigl(h+\eta b+2\sqrt{2hb}\bigr).$$
--
--   Lemma 6.1 (*Prediction*, Section 6.1) says the following. Let $v$ be a two-sided sequence whose minimal polynomial has all roots in $e^{-\eta}\le|\lambda|\le e^\eta$, and suppose it satisfies an integer polynomial of degree $a$ and height $h$. If $|v|\le V$ on $a$ consecutive integers, then $|v_k|$ obeys this bound at distance $b$ from them. It controls the retained recurrence outside the observed interval in Propositions 6.6–6.7.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.1, Lemma 6.1, eq. (6.1). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Prediction.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace

namespace SymBoolFunc

open Polynomial Metric Finset
open scoped ComplexConjugate

/-- The height `h = max(1, log ‖Â‖₁)` of an integer polynomial. -/
noncomputable def intHeight (A : ℤ[X]) : ℝ :=
  max 1 (Real.log (coeffL1Norm (A.map (Int.castRingHom ℂ))))

/-- The prediction bound `V √(ab) exp(h + ηb + 2√(2hb))` of `eq:prediction-bound`. -/
noncomputable def predictionBound (V : ℝ) (a b : ℕ) (h η : ℝ) : ℝ :=
  V * Real.sqrt (a * b) * Real.exp (h + η * b + 2 * Real.sqrt (2 * h * b))

end SymBoolFunc


