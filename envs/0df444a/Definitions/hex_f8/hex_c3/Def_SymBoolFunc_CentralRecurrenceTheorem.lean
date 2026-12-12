-- Prove2me | Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
-- name    : SymBoolFunc_CentralRecurrenceTheorem
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:25:25.49509+00:00
-- url     : https://prove2.me/theorems/f8c387d7-1ecb-5a31-ad43-2485d384ce3e
-- title:
--   Theorem 4.1 data: constants $c_1$, $C_d$, length $u_0=c_1M^2R$, and the structure `CentralData`
-- statement:
--   Objects of Theorem 4.1 (*Central recurrence*, Section 4.2).
--
--   - **`cOne`** $=c_1=e^{-3/2}/32=c_0/32$.
--   - **`CDeg`** $=C_d=4\cdot$`centralDegreeConstant` $=4(10+224e^3)$.
--   - **`uZero Λ_* n`** $=u_0=c_1M^2R$, the guaranteed agreement length.
--   - **`CentralData S`**: for a standing datum $S$ (profile $F$ with sign word $Z$), the conclusion of Theorem 4.1. It consists of
--     1. a two-sided rational sequence $y:\mathbb Z\to\mathbb Q$ and $P\in\mathbb Q[z]$ with $P$ the minimal polynomial of $y$;
--     2. the degree bound $1\le d:=\deg P\le C_dM^2\ell$;
--     3. a block $a,\ldots,a+L-1$ that is centered, $2a+L=n+1$, with $L\ge u_0$;
--     4. agreement $y_k=Z_k$ for all $a\le k<a+L$.
--   - **`CentralData.d`** $=\deg P$, **`CentralData.Pc`** $=P$ viewed in $\mathbb C[z]$, **`CentralData.yc`** $=y$ viewed as a complex sequence.
--
--   $$1\le d\le C_dM^2\ell,\qquad y_k=Z_k\ \text{ on a centered block of length }\ \ge u_0=c_1M^2R .$$
--
--   All later sections (5–10) work with a fixed `CentralData`: its roots, total drift, short annihilator, filter and agreement interval.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.2, Theorem 4.1 (Central recurrence); constants $c_1=c_0/32$ from Section 4.6. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CentralRecurrenceTheorem.lean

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

namespace SymBoolFunc

open Filter Polynomial

/-- The constant `c₁` of Theorem `thm:central-recurrence`. -/
noncomputable def cOne : ℝ := Real.exp (-(3 / 2 : ℝ)) / 32

/-- The constant `C_d` of Theorem `thm:central-recurrence`. -/
noncomputable def CDeg : ℝ := 4 * centralDegreeConstant

/-- The block length `u₀ = c₁ M² R` of Theorem `thm:central-recurrence`. -/
noncomputable def uZero (Λs : ℝ) (n : ℕ) : ℝ := cOne * (scaleM Λs n : ℝ) ^ 2 * scaleR Λs n

/-- The conclusion of Theorem `thm:central-recurrence`: a two-sided rational sequence `y` with
minimal polynomial `P` of degree `1 ≤ d ≤ C_d M² ℓ`, equal to `Z` on a centered block
`start, …, start + len - 1` of length at least `u₀`. -/
structure CentralData {Λs : ℝ} {n : ℕ} (S : Standing Λs n) where
  y : ℤ → ℚ
  P : ℚ[X]
  minimal : IsMinimalPolynomial y P
  degree_pos : 1 ≤ P.natDegree
  degree_le : (P.natDegree : ℝ) ≤ CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n
  start : ℕ
  len : ℕ
  centered : 2 * start + len = n + 1
  len_ge : uZero Λs n ≤ len
  agree : ∀ k : ℕ, start ≤ k → k < start + len → (y k : ℂ) = S.Z k

/-- The degree `d` of the minimal polynomial. -/
noncomputable def CentralData.d {Λs : ℝ} {n : ℕ} {S : Standing Λs n} (C : CentralData S) : ℕ :=
  C.P.natDegree

/-- The complex minimal polynomial `P`. -/
noncomputable def CentralData.Pc {Λs : ℝ} {n : ℕ} {S : Standing Λs n} (C : CentralData S) :
    ℂ[X] :=
  C.P.map (algebraMap ℚ ℂ)

/-- The complex two-sided sequence `y`. -/
noncomputable def CentralData.yc {Λs : ℝ} {n : ℕ} {S : Standing Λs n} (C : CentralData S)
    (k : ℤ) : ℂ :=
  (C.y k : ℂ)

end SymBoolFunc


