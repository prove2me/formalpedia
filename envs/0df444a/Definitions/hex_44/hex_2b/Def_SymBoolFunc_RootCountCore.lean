-- Prove2me | Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
-- name    : SymBoolFunc_RootCountCore
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:44:04.654952+00:00
-- url     : https://prove2.me/theorems/442bc49b-9906-5106-ba80-0d0fb35b76b1
-- title:
--   Near and inner retained roots: angle below $\alpha$, and $\log(-\lambda)$ inside a centered rectangle
-- statement:
--   For a filter at threshold $\eta$ with retained factor $P_{\rm ret}$ (Definition 6.2):
--
--   - **`zoneNear F α`**: the distinct retained roots (roots of $P_{\rm ret}$) of angle below $\alpha$.
--   - **`zoneIn F α θ`**: those near roots $\lambda$ whose logarithmic coordinate $\zeta=\log(-\lambda)$ lies in the open rectangle $|\operatorname{Re}\zeta|<\eta$, $|\operatorname{Im}\zeta|<\theta$, where $\eta$ is the threshold of the filter.
--   - **`nearRoots F α`**: the roots of $P$ (in $\mathbb C$) lying in `zoneNear F α`, counted with their multiplicity.
--
--   In Lemma 8.1 the filter threshold is $\eta_\Gamma$ and the rectangle is $\Gamma_\zeta$ with half-height $\theta_\Gamma$. The zones are the *inner* roots, inside $\Gamma_\zeta$ and recovered by Hermite interpolation, and the near roots of angle below the ray angle $\alpha$ (inner plus outer zone), cancelled by exact zeros of the test's transform (Figure 1). The roots of angle at least $\alpha$ are handled by the far-sector Lemma 7.4.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 8.1, Step 0 of the proof of Lemma 8.1 (inner and outer zone roots, Figure 1). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RootCountCore.lean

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
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

/-- The distinct retained roots of angle below `α`. -/
noncomputable def zoneNear (F : FilterData C W η) (α : ℝ) : Finset ℂ :=
  F.Pret.roots.toFinset.filter (fun a ↦ rootAngle a < α)

open Classical in
/-- The inner roots: the retained roots of angle below `α` inside the rectangle
`|Re ζ| < η`, `|Im ζ| < θ`. -/
noncomputable def zoneIn (F : FilterData C W η) (α θ : ℝ) : Finset ℂ :=
  (zoneNear F α).filter (fun a ↦ InRect ⟨-η, -θ⟩ ⟨η, θ⟩ (rootZeta a))

/-- The retained roots of angle below `α`, with multiplicity. -/
noncomputable def nearRoots (F : FilterData C W η) (α : ℝ) : Multiset ℂ :=
  C.Pc.roots.filter (fun a ↦ a ∈ zoneNear F α)

end SymBoolFunc


