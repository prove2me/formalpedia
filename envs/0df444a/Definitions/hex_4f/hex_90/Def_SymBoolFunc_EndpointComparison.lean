-- Prove2me | Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
-- name    : SymBoolFunc_EndpointComparison
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:39:47.002711+00:00
-- url     : https://prove2.me/theorems/4f90f124-6a4e-5288-a10f-cadecc533472
-- title:
--   Endpoint parameters $m$, $\epsilon_w$, $\tau_s$, $\eta_s$, $\alpha_1$, the bound $V_H$, and the zero multiset of $Q$
-- statement:
--   Parameters of Sections 9.1–9.3 for a working block $t$ ($u=n-2t$, $w=u/u_0$).
--
--   - **`mEnd Λ_* n`** $=m=\lfloor r/\sqrt\Lambda\rfloor$, the endpoint test degree (eq. (9.1)).
--   - **`WorkingBlock.epsW`** $=\epsilon_w=1/(10w)$ (eq. (9.1)).
--   - **`WorkingBlock.tauS`** $=\tau_s=\epsilon_w\alpha_t/4$, with $\alpha_t$ the defect angle.
--   - **`WorkingBlock.etaS`** $=\eta_s=\tau_s/4$, the threshold of the endpoint filter.
--   - **`WorkingBlock.alphaOne`** $=\alpha_1=\alpha_t(1+\epsilon_w)$. The far-sector Lemma 7.4 with this $\alpha_1$ yields the angle $\alpha_s\in[\alpha_t(1+\epsilon_w),\alpha_t(1+2\epsilon_w)]$.
--   - **`endVH m q u`** $=\bigl(24(1+(1-q)\cdot\tfrac{17}2u/m)\bigr)^m$, the local bound $V_H$ on the transform $H_\psi$ of the endpoint test over $|x|\le16u$. This is $(24(1+gV_0/m))^m$ with $g=1-q$, $V_0=8.5u$.
--   - **`endpointZeros F α m`**: the multiset of prescribed zeros of $Q$ in Section 9.3: the point $-u$ with multiplicity $\beta=4m$, the coordinates $x_\lambda$ of the retained roots of angle below $\alpha$ (with multiplicity), and the coordinates $x_{\mu_i}$ of the moved poles.
--
--   With these parameters Theorem 9.2 (*Endpoint comparison*) shows that, under (W), (D) and $u\le n/128$, the number $N_s$ of near-sector roots exceeds $m$. Section 10.1 contradicts this using Lemma 8.2.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.1 (eq. (9.1), definitions of $\tau_s,\eta_s,\alpha_s$), Section 9.2 (bound on $V_H$), Section 9.3 (zeros of $Q$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointComparison.lean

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

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

/-- The endpoint test degree `m = ⌊r/√Λ⌋` (`eq:endpoint-parameters`). -/
noncomputable def mEnd (Λs : ℝ) (n : ℕ) : ℕ :=
  ⌊(deficitScale Λs n : ℝ) / Real.sqrt (scaleLam Λs n)⌋₊

/-- `ε_w = 1/(10w)` (`eq:endpoint-parameters`). -/
noncomputable def WorkingBlock.epsW (W : WorkingBlock C) : ℝ := 1 / (10 * W.w)

/-- `τ_s = ε_w α_t/4`. -/
noncomputable def WorkingBlock.tauS (W : WorkingBlock C) : ℝ :=
  W.epsW * defectAngle n W.t / 4

/-- The threshold `η_s = τ_s/4` of the endpoint filter. -/
noncomputable def WorkingBlock.etaS (W : WorkingBlock C) : ℝ := W.tauS / 4

/-- `α₁ = α_t (1 + ε_w)`, used for the far-sector angle `α_s`. -/
noncomputable def WorkingBlock.alphaOne (W : WorkingBlock C) : ℝ :=
  defectAngle n W.t * (1 + W.epsW)

variable {W : WorkingBlock C} {η : ℝ}

/-- The local bound `V_H` of the transform of the endpoint test. -/
noncomputable def endVH (m : ℕ) (q u : ℝ) : ℝ := (24 * (1 + (1 - q) * (17 / 2 * u) / m)) ^ m

/-- The zeros of `Q`: `-u` with multiplicity `β = 4m`, the near-sector coordinates, and the
coordinates of the moved poles. -/
noncomputable def endpointZeros (F : FilterData C W η) (α : ℝ) (m : ℕ) : Multiset ℂ :=
  Multiset.replicate (4 * m) (-((((n - 2 * W.t : ℕ) : ℝ)) : ℂ)) +
    (F.Pret.roots.filter (fun a ↦ rootAngle a < α)).map (xCoord n) +
    Finset.univ.val.map (fun i ↦ xCoord n (F.mu i))

end SymBoolFunc


