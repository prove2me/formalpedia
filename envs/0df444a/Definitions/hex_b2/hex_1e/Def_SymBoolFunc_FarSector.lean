-- Prove2me | Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
-- name    : SymBoolFunc_FarSector
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:38:08.731814+00:00
-- url     : https://prove2.me/theorems/b21e2661-ac42-538d-b993-de03f7da2b83
-- title:
--   Lemma 7.4 (Far sector): near component $v_{\rm near}$, the far-angle property, and the constant $C_F$
-- statement:
--   Objects of Section 7.4, for a filter at threshold $\eta$ with retained recurrence $v$ and retained factor $P_{\rm ret}$.
--
--   - **`FilterData.vNear F α`** $=v_{\rm near}$, the component of $v$ on the retained roots of angle below $\alpha$.
--   - **`IsFarAngle C_F F τ α₁ α`**: the conclusion of Lemma 7.4 for the angle $\alpha$, with constant $C_F$:
--     1. $\alpha\in[\alpha_1,\alpha_1+4\tau]$;
--     2. no retained root (root of $P_{\rm ret}$) has angle exactly $\alpha$;
--     3. every test $f$ with $\deg f\le n\alpha_1^2/2$ satisfies, with $x_0=\tfrac43n\alpha$,
--   $$\bigl|\langle f,v\rangle-\langle f,v_{\rm near}\rangle\bigr|\le(2\cos(\alpha/2))^n\,\|\mathcal Bf\|_{x_0}\,e^{n\tau^2/2+C_FM^2\ell\tau} .$$
--   - **`farConst`**: a constant $C_F$ such that $C_F>0$ and, for large $\Lambda$ (eventually in $\Lambda_*$, then in $n$), every standing datum, central data, working block, admissible threshold $\eta$, filter at threshold $\eta$, and reals $\tau,\alpha_1$ with $4\eta\le\tau$, $4\tau\le\alpha_1$, $\alpha_1+4\tau\le1/16$ admit an angle $\alpha$ satisfying `IsFarAngle` $C_F$. It is chosen by Hilbert's $\varepsilon$-operator; the corresponding existence theorem (Lemma 7.4) guarantees that this property holds.
--
--   Lemma 7.4 reduces the pairing of a test with the retained recurrence to the near roots, up to an error controlled by the binomial weight $(2\cos(\alpha/2))^n$ of the sector boundary. It is the contour bound used in the root count (Lemma 8.1) and in Step 3 of the endpoint comparison (Theorem 9.2).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.4, Lemma 7.4 (Far sector), eq. (7.5). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/FarSector.lean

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
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped Real Interval ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

/-- The component of the retained recurrence on the retained roots of angle below `α`. -/
noncomputable def FilterData.vNear (F : FilterData C W η) (α : ℝ) : ℤ → ℂ :=
  seqComponent F.Pret (F.Pret.roots.toFinset.filter (fun a ↦ rootAngle a < α)) F.v

/-- The conclusion of Lemma `lem:far-sector` for the angle `α`, with constant `C_F`:
`α ∈ [α₁, α₁ + 4τ]`, no retained root has angle `α`, and every test `f` of degree
`D ≤ n α₁²/2` satisfies `eq:far-sector-expansion` with `x₀ = (4/3) n α`. -/
def IsFarAngle (CF : ℝ) (F : FilterData C W η) (τ α₁ α : ℝ) : Prop :=
  α ∈ Set.Icc α₁ (α₁ + 4 * τ) ∧ (∀ a ∈ F.Pret.roots, rootAngle a ≠ α) ∧
    ∀ f : ℂ[X], (f.natDegree : ℝ) ≤ n * α₁ ^ 2 / 2 →
      ‖testPairing n f F.v - testPairing n f (F.vNear α)‖ ≤
        (2 * Real.cos (α / 2)) ^ n * polyDiskNorm (binTransform n f) (4 / 3 * n * α) *
          Real.exp (n * τ ^ 2 / 2 + CF * (scaleM Λs n : ℝ) ^ 2 * ellOf n * τ)

/-- The constant `C_F` of Lemma `lem:far-sector`, fixed once. -/
noncomputable def farConst : ℝ :=
  @Classical.epsilon ℝ ⟨0⟩ fun CF : ℝ =>
    0 < CF ∧ ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n)
      (C : CentralData S) (W : WorkingBlock C) (η : ℝ), W.Admissible η →
      ∀ (F : FilterData C W η) (τ α₁ : ℝ), 4 * η ≤ τ → 4 * τ ≤ α₁ → α₁ + 4 * τ ≤ 1 / 16 →
        ∃ α, IsFarAngle CF F τ α₁ α

end SymBoolFunc


