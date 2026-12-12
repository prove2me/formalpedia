-- Prove2me | Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
-- name    : SymBoolFunc_RectangleResidues
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:40:31.028157+00:00
-- url     : https://prove2.me/theorems/6c28356d-00cc-5bb6-9607-6e53136d974d
-- title:
--   Rectangle contour integrals, pulled-back contours $\Gamma=\varphi(\partial R)$, interior points, and $\Omega_s(\xi)$
-- statement:
--   Contour tools of Section 8.1 (proof of Lemma 8.1). Here $z,w\in\mathbb C$ are opposite corners of a rectangle $R$.
--
--   - **`rectIntegral f z w`**: the integral of $f$ over $\partial R$, positively oriented when $\operatorname{Re}z<\operatorname{Re}w$ and $\operatorname{Im}z<\operatorname{Im}w$. It is the sum of the four edge integrals (bottom minus top, then $i$ times right minus left).
--   - **`rectBdry z w`**: the boundary $\partial R$ as a set.
--   - **`rectSet z w`**: the closed rectangle $[\operatorname{Re}z,\operatorname{Re}w]\times[\operatorname{Im}z,\operatorname{Im}w]$.
--   - **`InRect z w ζ`**: $\zeta$ lies in the open rectangle.
--   - **`pullIntegral φ F z w`** $=\oint_{\partial R}F(\varphi(\zeta))\varphi'(\zeta)\,d\zeta$, the integral $\oint_\Gamma F(\xi)\,d\xi$ over the image contour $\Gamma=\varphi(\partial R)$.
--   - **`IsInsidePt φ z w c`**: the point $c$ is "inside" $\Gamma$. That is, $c=\varphi(\zeta_c)$ for some $\zeta_c$ in the open rectangle with $\varphi'(\zeta_c)\neq0$, and $\varphi$ takes the value $c$ at no other point of the closed rectangle.
--   - **`rootProd s`** $=\Omega_s(\xi)=\prod_{c\in s}(\xi-c)$ for a multiset $s$.
--
--   In Lemma 8.1, $\Gamma$ is the image of the rectangle $\Gamma_\zeta=\{|\operatorname{Re}\zeta|\le\eta_\Gamma,\ |\operatorname{Im}\zeta|\le\theta_\Gamma\}$ under the coordinate map $\zeta\mapsto-n\tanh(\zeta/2)$. The inner coordinates lie inside it. Hermite's formula (3.12) over $\Gamma$, with $\Omega=\Omega_{\rm in}\Omega_{\rm out}$, gives the interpolant $G_j$ and its exterior representation (8.8).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.6 (Hermite's formula (3.12)) and Section 8.1 (contour $\Gamma$ in Step 0, eq. (8.8)). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RectangleResidues.lean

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

open Complex Set intervalIntegral

open scoped Interval Real

/-- The integral of `f` over the boundary of the rectangle with corners `z` and `w`, positively
oriented when `z.re < w.re` and `z.im < w.im`. -/
noncomputable def rectIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I * (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I * (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-- The boundary of the rectangle with corners `z` and `w`. -/
def rectBdry (z w : ℂ) : Set ℂ :=
  {ζ | ((ζ.im = z.im ∨ ζ.im = w.im) ∧ ζ.re ∈ [[z.re, w.re]]) ∨
    ((ζ.re = z.re ∨ ζ.re = w.re) ∧ ζ.im ∈ [[z.im, w.im]])}

/-- The closed rectangle. -/
def rectSet (z w : ℂ) : Set ℂ := [[z.re, w.re]] ×ℂ [[z.im, w.im]]

/-- The point `ζ` lies in the open rectangle. -/
def InRect (z w ζ : ℂ) : Prop := z.re < ζ.re ∧ ζ.re < w.re ∧ z.im < ζ.im ∧ ζ.im < w.im

/-- The pulled-back integral `∮_Γ F(ξ) dξ` with `Γ = φ(∂R)`. -/
noncomputable def pullIntegral (φ F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  rectIntegral (fun ζ ↦ F (φ ζ) * deriv φ ζ) z w

/-- A root `c = φ(ζ_c)` inside the contour: `ζ_c` in the open rectangle, `φ'(ζ_c) ≠ 0`, and `φ`
takes the value `c` nowhere else on the closed rectangle. -/
def IsInsidePt (φ : ℂ → ℂ) (z w c : ℂ) : Prop :=
  ∃ ζc, InRect z w ζc ∧ φ ζc = c ∧ deriv φ ζc ≠ 0 ∧ ∀ ζ ∈ rectSet z w, ζ ≠ ζc → φ ζ ≠ c

open Polynomial in
/-- `Ω_s(ξ) = ∏_{c ∈ s} (ξ - c)`. -/
noncomputable def rootProd (s : Multiset ℂ) : ℂ[X] := (s.map fun c ↦ X - C c).prod

end SymBoolFunc


