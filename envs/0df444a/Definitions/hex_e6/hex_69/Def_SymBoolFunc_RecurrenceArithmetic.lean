-- Prove2me | Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
-- name    : SymBoolFunc_RecurrenceArithmetic
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:28:29.071122+00:00
-- url     : https://prove2.me/theorems/e669f8dd-5111-58cd-88eb-47cad2a8d140
-- title:
--   Short integer annihilator $A$, the Hankel-count constant $C_H$, and the total drift $T$
-- statement:
--   Objects of Section 5 for a standing datum with central data $(y,P)$, $d=\deg P$.
--
--   - **`ShortAnnihilator C`**: a short integer annihilator as in (5.1), i.e. $A\in\mathbb Z[z]$ with
--   $$P\mid A\ \text{(in }\mathbb Q[z]),\qquad \deg A<2d,\qquad A(0)\neq0,\qquad \|A\|_1\le8d^2 .$$
--   Lemma 5.1 shows one exists, and then $A(\mathsf S)y=0$.
--   - **`ShortAnnihilator.Ac`**: $A$ viewed in $\mathbb C[z]$.
--   - **`CHank`**: a constant $C_H$ such that $C_H>0$ and, for large $\Lambda$ (eventually in $\Lambda_*$, then eventually in $n$), every standing datum and every central data satisfy
--   $$d\log(4\sqrt d)\le C_HM^2\ell^2 \qquad\text{(eq. (5.2))}.$$
--   It is chosen by Hilbert's $\varepsilon$-operator; the corresponding existence theorem guarantees that this property holds.
--   - **`totalDrift P`**: the total drift (5.5) of a complex polynomial,
--   $$T=\sum_i\bigl|\log|\lambda_i|\bigr|,$$
--   over its roots $\lambda_i$ counted with multiplicity.
--
--   The annihilator turns the defect into a nonzero integer $A_0\mathfrak e$ (Corollary 5.2), drives prediction and separation in Section 6, and is convolved with the test in Section 9. The constant $C_H$ quantifies Corollary 5.3, which bounds the number of roots in small components. That bound is used in Lemma 8.1. The total drift is bounded in Corollary 5.5 and Proposition 5.8(b), and it bounds the number of roots removed by the filter.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.1 (Lemma 5.1, eq. (5.1)), Section 5.2 (Corollary 5.3, eq. (5.2)), Section 5.3 (eq. (5.5)). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RecurrenceArithmetic.lean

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

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

/-- A short integer annihilator `A` as in `eq:short-annihilator`. -/
structure ShortAnnihilator (C : CentralData S) where
  A : ℤ[X]
  dvd : C.P ∣ A.map (Int.castRingHom ℚ)
  natDegree_lt : A.natDegree < 2 * C.d
  coeff_zero_ne : A.coeff 0 ≠ 0
  norm_le : coeffL1Norm (A.map (Int.castRingHom ℂ)) ≤ 8 * (C.d : ℝ) ^ 2

/-- The complex annihilator `A`. -/
noncomputable def ShortAnnihilator.Ac {C : CentralData S} (A : ShortAnnihilator C) : ℂ[X] :=
  A.A.map (Int.castRingHom ℂ)

/-- The absolute constant `C_H` of `eq:hankel-count`. -/
noncomputable def CHank : ℝ :=
  @Classical.epsilon ℝ ⟨0⟩ fun CH : ℝ =>
    0 < CH ∧ ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n)
      (C : CentralData S),
      (C.d : ℝ) * Real.log (4 * Real.sqrt C.d) ≤ CH * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2

/-- The total drift `T = ∑_i |log |λ_i||` of the roots of `P`, with multiplicity
(`eq:total-drift`). -/
noncomputable def totalDrift (P : ℂ[X]) : ℝ := (P.roots.map rootDrift).sum

end SymBoolFunc


