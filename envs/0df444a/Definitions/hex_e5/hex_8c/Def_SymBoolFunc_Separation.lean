-- Prove2me | Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
-- name    : SymBoolFunc_Separation
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:34:53.464043+00:00
-- url     : https://prove2.me/theorems/e58ce9ef-4b80-5149-8b14-0512865a51ff
-- title:
--   Proposition 6.6 quantities: completion degree $N$, bound $V$, prediction envelope $G(b)$, and distance to a block
-- statement:
--   - **`separationN K B H σ`**: the completion degree of Proposition 6.6 (*Separation*),
--   $$N=\Bigl\lceil\frac{4K\log4+2\log(2B)+4\log(12H)+12}{\sigma}\Bigr\rceil .$$
--   - **`separationV H h a N σ`**: the bound
--   $$V=2He^h\sqrt{a(N+2)}\exp\Bigl(\frac{\sigma(N+1)}8+\frac{64h}\sigma\Bigr).$$
--   - **`predEnvelope V a h η b`** $=G(b)=V\sqrt{a(b+1)}\exp\bigl(h+\eta b+2\sqrt{2hb}\bigr)$, the prediction envelope used in the proof of Proposition 6.6 for the sequence $\Theta(\mathsf S)v$ at distance $b$ from the observed block.
--   - **`blockDist U m`** $=(1-m)_++(m-U)_+$, the distance of an integer $m$ from the block $1,\ldots,U$.
--
--   Proposition 6.6 (Section 6.4) separates an observed sequence $Y=v+\omega$ on $1,\ldots,B$, with $|Y|\le H$, into a slowly varying recurrence $v$ with $|v_k|\le V$ and outward modes $\omega$ with $|\omega_k|\le2V\sqrt{2B}\,4^Ke^{-\sigma(B-k)/2}$. It is applied in Proposition 6.7 to the filtered word on $I$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.4, Proposition 6.6 and its proof. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Separation.lean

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
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

/-- The completion degree `N = ⌈(4K log 4 + 2 log(2B) + 4 log(12H) + 12)/σ⌉` of
Proposition `prop:boundary-mode-separation`. -/
noncomputable def separationN (K B : ℕ) (H σ : ℝ) : ℕ :=
  ⌈(4 * K * Real.log 4 + 2 * Real.log (2 * B) + 4 * Real.log (12 * H) + 12) / σ⌉₊

/-- The bound `V = 2 H e^h √(a(N+2)) exp(σ(N+1)/8 + 64h/σ)` of
Proposition `prop:boundary-mode-separation`. -/
noncomputable def separationV (H h : ℝ) (a N : ℕ) (σ : ℝ) : ℝ :=
  2 * H * Real.exp h * Real.sqrt (a * (N + 2)) * Real.exp (σ * (N + 1) / 8 + 64 * h / σ)

/-- `G(b) = V √(a(b+1)) exp(h + ηb + 2√(2hb))`. -/
noncomputable def predEnvelope (V a h η : ℝ) (b : ℕ) : ℝ :=
  V * Real.sqrt (a * (b + 1)) * Real.exp (h + η * b + 2 * Real.sqrt (2 * h * b))

/-- The distance of `m` from the block `1, …, U`. -/
def blockDist (U : ℕ) (m : ℤ) : ℕ := (1 - m).toNat + (m - U).toNat

end SymBoolFunc


