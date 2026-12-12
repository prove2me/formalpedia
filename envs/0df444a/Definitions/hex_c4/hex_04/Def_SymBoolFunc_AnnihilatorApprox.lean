-- Prove2me | Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
-- name    : SymBoolFunc_AnnihilatorApprox
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:37:25.021179+00:00
-- url     : https://prove2.me/theorems/c40470de-0adb-5433-a693-455665e9fb29
-- title:
--   Section 9.3: the zero polynomial $Q$, $A(\lambda(x))$ as $\widetilde A(x)/(x+n)^d$, and the Taylor approximant $G_A$
-- statement:
--   Objects of Section 9.3 (*Approximating the annihilator with prescribed zeros*). Here $A\in\mathbb C[z]$ with $d=\deg A$, $u\in\mathbb C$, $\mathcal Z$ a finite multiset of complex numbers and $N_T\in\mathbb N$.
--
--   - **`normRootPoly u Z`** $=Q(x)=\prod_{\zeta\in\mathcal Z}\dfrac{x-\zeta}{u-\zeta}$, the monic-up-to-normalization polynomial with zeros $\mathcal Z$ and $Q(u)=1$.
--   - **`lamPoly A n`** $=\widetilde A(x)=\sum_{i=0}^dA_i(x-n)^i(x+n)^{d-i}$, so that $A(\lambda(x))=\widetilde A(x)/(x+n)^d$ with $\lambda(x)=(x-n)/(x+n)$.
--   - **`annNum A n u`** $=\widetilde A(u+w)$ and **`annDen A n u Z`** $=(u+w+n)^dQ(u+w)$, as polynomials in $w$. Their quotient is $A(\lambda(u+w))/Q(u+w)$.
--   - **`annApprox A n u Z N_T`**:
--   $$G_A(x)=Q(x)\sum_{j=0}^{N_T}\mathsf g_j(x-u)^j,$$
--   where $\mathsf g_j=[w^j]\bigl(\widetilde A(u+w)/((u+w+n)^dQ(u+w))\bigr)$ are the Taylor coefficients at $u$ of $A(\lambda(x))/Q(x)$.
--
--   In Section 9.3 one takes $u=n-2t$, $N_T=16m$, and for $\mathcal Z$ the point $-u$ with multiplicity $\beta=4m$, the near-sector coordinates and the coordinates of the moved poles (see `endpointZeros`). Then $Q$ is the polynomial $((x+u)/(2u))^\beta Q_c\mathcal D^\sharp/(Q_c(u)\mathcal D^\sharp(u))$ of the paper. The polynomial $G_A$ matches $A(\lambda(x))$ to high order at $x=u$ and vanishes at the prescribed zeros, so $G_AH_\psi$ is the transform of the test $f_A$ in Theorem 9.2.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.3 (definitions of $Q$, $\mathsf g_j$, $G_A$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AnnihilatorApprox.lean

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

namespace SymBoolFunc

open Polynomial Finset Metric

/-- `Q(x) = ∏_{ζ ∈ Z} (x - ζ)/(u - ζ)`. -/
noncomputable def normRootPoly (u : ℂ) (Z : Multiset ℂ) : ℂ[X] :=
  (Z.map fun ζ ↦ C (u - ζ)⁻¹ * (X - C ζ)).prod

/-- `Ã(x) = ∑_i A_i (x - n)^i (x + n)^{d - i}`, so that `A(λ(x)) = Ã(x)/(x + n)^d`. -/
noncomputable def lamPoly (A : ℂ[X]) (n : ℕ) : ℂ[X] :=
  ∑ i ∈ range (A.natDegree + 1), C (A.coeff i) * (X - C (n : ℂ)) ^ i *
    (X + C (n : ℂ)) ^ (A.natDegree - i)

/-- The numerator `Ã(u + w)` of `A(λ(u + w))/Q(u + w)`. -/
noncomputable def annNum (A : ℂ[X]) (n : ℕ) (u : ℂ) : ℂ[X] := (lamPoly A n).comp (X + C u)

/-- The denominator `(u + w + n)^d Q(u + w)`. -/
noncomputable def annDen (A : ℂ[X]) (n : ℕ) (u : ℂ) (Z : Multiset ℂ) : ℂ[X] :=
  ((X + C (n : ℂ)) ^ A.natDegree * normRootPoly u Z).comp (X + C u)

/-- `G_A(x) = Q(x) ∑_{j ≤ N_T} g_j (x - u)^j`, with `g_j` the Taylor coefficients at `u` of
`A(λ(x))/Q(x)`. -/
noncomputable def annApprox (A : ℂ[X]) (n : ℕ) (u : ℂ) (Z : Multiset ℂ) (NT : ℕ) : ℂ[X] :=
  normRootPoly u Z * ∑ j ∈ range (NT + 1),
    C (rationalCoeff (annNum A n u) (annDen A n u Z) j) * (X - C u) ^ j

end SymBoolFunc


