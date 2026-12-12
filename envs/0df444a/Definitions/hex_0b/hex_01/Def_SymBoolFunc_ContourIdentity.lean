-- Prove2me | Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
-- name    : SymBoolFunc_ContourIdentity
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:36:14.064359+00:00
-- url     : https://prove2.me/theorems/0b0108f9-7bbb-56fe-ac43-6e88101b7e26
-- title:
--   The reflected Laurent polynomial $\widetilde{\mathcal S}_f(z)=z^{\bar n}\mathcal S_f(1/z)$
-- statement:
--   - **`testGFTilde n f z`** $=\widetilde{\mathcal S}_f(z)=\sum_{k=0}^n\gamma_k\,z^{\bar n-k}=z^{\bar n}\mathcal S_f(1/z)$, where $\gamma_k=[z^k]\mathcal S_f=(-1)^k\binom nkf(n-2k)$ and $\bar n=\lfloor n/2\rfloor$. It is a Laurent polynomial in $z$.
--
--   In Lemma 7.2 (*Contour identity*, Section 7.2), $\Phi(z)=R_v(z)\widetilde{\mathcal S}_f(z)/z$, and the pairing $\langle f,v\rangle$ is the difference of the integrals of $\Phi$ over $|z|=e^{-\tau}$ and $|z|=e^\tau$. The far-sector Lemma 7.4 deforms this contour.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.2 (definition before Lemma 7.2). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ContourIdentity.lean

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

namespace SymBoolFunc

open Polynomial Finset

/-- The Laurent polynomial `S̃_f(z) = z^{n̄} S_f(1/z) = ∑_k γ_k z^{n̄-k}`. -/
noncomputable def testGFTilde (n : ℕ) (f : ℂ[X]) (z : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), (testGF n f).coeff k * z ^ ((n / 2 : ℕ) - (k : ℤ))

end SymBoolFunc


