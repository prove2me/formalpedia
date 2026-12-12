-- Prove2me | Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
-- name    : SymBoolFunc_AveragedRays
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:36:45.035001+00:00
-- url     : https://prove2.me/theorems/d46e7760-05bc-568a-aa71-39d65f3a7765
-- title:
--   The Green-type term $g(z,b)$ and the circular distance to $2\pi\mathbb Z$
-- statement:
--   - **`greenTerm R₀ z b`**: the term of Lemma 7.3 (*Averaged rays*),
--   $$g(z,b)=\log\Bigl|\frac{R_0^2-\overline bz}{R_0(z-b)}\Bigr| .$$
--   - **`angDist x`** $=|\arg e^{ix}|\in[0,\pi]$, the distance from $x\in\mathbb R$ to $2\pi\mathbb Z$.
--
--   With $R_0=e^{2\tau}$, $G(z)=\sum_jg(z,b_j)$ is the logarithmic potential of the poles $b_j$ (the reciprocals of the retained roots). Multiplying $R_v$ by the corresponding Blaschke product gives $|R_v|\le e^{C_EM\ell+G}$. Lemma 7.3 picks a ray angle $\alpha$ in a given interval of length $4\tau$ along which $G=O(A\tau+B)$, which bounds $R_v$ on the boundary of the far sector in Lemma 7.4.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.3, Lemma 7.3 (Averaged rays). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AveragedRays.lean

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
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights

namespace SymBoolFunc

open Finset
open scoped ComplexConjugate Real

/-- The Green-type term `g(z, b) = log |(R₀² - \bar b z)/(R₀(z - b))|` of Lemma
`lem:averaged-rays`. -/
noncomputable def greenTerm (R₀ : ℝ) (z b : ℂ) : ℝ :=
  Real.log ‖((R₀ : ℂ) ^ 2 - conj b * z) / (R₀ * (z - b))‖

/-- The circular distance `|arg e^{ix}|` of `x` to `2πℤ`. -/
noncomputable def angDist (x : ℝ) : ℝ := |Complex.arg (Complex.exp (x * Complex.I))|

open MeasureTheory

end SymBoolFunc


