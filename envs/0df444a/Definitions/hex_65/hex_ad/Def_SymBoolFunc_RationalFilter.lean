-- Prove2me | Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
-- name    : SymBoolFunc_RationalFilter
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:33:47.604046+00:00
-- url     : https://prove2.me/theorems/65ada9d0-b80f-553c-9e0a-67fca3639990
-- title:
--   Definition 6.2: rational filter $\mathcal C/\mathcal D$, filtered word $X$, retained recurrence $v$, defects $E$
-- statement:
--   Objects of Section 6.2 (*The rational filter*), for a standing datum with central data $(y,P)$ and a working block $t$ ($u=n-2t$, $\kappa=u/n$).
--
--   - **`WorkingBlock.sigma`** $=\sigma=128\kappa=128u/n$, the filter scale (6.2).
--   - **`FilterData C W η`**: Definition 6.2, the filter at threshold $\eta$. It records:
--     1. $u\le n/128$ and $0<\eta\le\sigma/8$;
--     2. the *removed* roots $\lambda_1,\ldots,\lambda_K$: the roots of $P$ (in $\mathbb C$) of drift $|\log|\lambda||>\eta$, listed with multiplicity;
--     3. reals $\tau_i$ with $\max(2|\rho_i|,\sigma)\le\tau_i\le2\max(2|\rho_i|,\sigma)$, where $|\rho_i|$ is the drift of $\lambda_i$ (eq. (6.3));
--     4. the moved poles $\mu_i=-e^{\tau_i+i\theta_i}$ ($\theta_i=\operatorname{Im}\log(-\lambda_i)$), which are pairwise distinct.
--   - **`mu`** $=\mu_i$; **`Cf`** $=\mathcal C(z)=\prod_i(1-z/\lambda_i)$; **`Df`** $=\mathcal D(z)=\prod_i(1-z/\mu_i)$.
--   - **`phi j`** $=\phi_j=[z^j](\mathcal C/\mathcal D)$.
--   - **`X k`**: the *filtered word* $X_k=\sum_{j=0}^{n}\phi_jZ_{k+j}$, with $Z=0$ outside $0,\ldots,n$. For $0\le k\le n$ this is the paper's $\sum_{j=0}^{n-k}\phi_jZ_{k+j}$.
--   - **`Csharp`**, **`Dsharp`** $=\mathcal C^\sharp,\mathcal D^\sharp$ of Lemma 3.3(d).
--   - **`retained`**: the distinct roots of $P$ of drift at most $\eta$. **`Pret`** $=\prod_{\text{retained }\lambda}(z-\lambda)^{m_\lambda}$, the retained factor of $P$. **`yret`** $=y_{\rm ret}$, the component of $y$ on the retained roots.
--   - **`hermite`**: a polynomial $R$ with $P_{\rm ret}\mid\mathcal D R-\mathcal C$, i.e. $R\equiv\mathcal C/\mathcal D$ modulo the retained factor. It is chosen by Hilbert's $\varepsilon$-operator; the corresponding existence theorem (`hermite_spec`, using that $\mathcal D$ has no retained root) guarantees that this property holds.
--   - **`v`** $=R(\mathsf S)\,y_{\rm ret}$, the *retained recurrence*. On solutions of the retained factor, $R(\mathsf S)$ acts as $\sum_{j\ge0}\phi_j\mathsf S^j$, so $v_k=\sum_{j\ge0}\phi_jy_{{\rm ret},k+j}$ as in Lemma 6.3(c).
--   - **`E k`** $=E_k=X_k-v_k$, the *filtered defects*.
--
--   The filter moves the roots of large drift radially outward. The filtered word still pairs to zero with every test of degree below $r$ whose transform is divisible by $\mathcal D^\sharp$ (Lemma 6.3(b)). On $I$ it splits as $X=v+\omega$ with outward modes $\omega$. These objects are the input of Propositions 6.6–6.7 and Sections 7–9.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.2: eq. (6.2), Definition 6.2, eq. (6.3), Lemma 6.3(c); Section 6.5 (definition of $E_k$). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RationalFilter.lean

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
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

/-- The filter scale `σ = 128 κ = 128 u/n` (`eq:filter-scale`). -/
noncomputable def WorkingBlock.sigma (W : WorkingBlock C) : ℝ := 128 * W.kappa

/-- Definition `def:rational-filter`: the filter at threshold `η`, for `u ≤ n/128` and
`0 < η ≤ σ/8`. The removed roots `λ_i = -e^{ρ_i + iθ_i}`, `i < K`, are the roots of `P` of drift
`|ρ_i| > η`, listed with multiplicity; each is moved to `μ_i = -e^{τ_i + iθ_i}` with
`max(2|ρ_i|, σ) ≤ τ_i ≤ 2 max(2|ρ_i|, σ)` (`eq:moved-poles`), the `μ_i` pairwise distinct. -/
structure FilterData (C : CentralData S) (W : WorkingBlock C) (η : ℝ) where
  u_le : (W.u : ℝ) ≤ n / 128
  eta_pos : 0 < η
  eta_le : η ≤ W.sigma / 8
  K : ℕ
  lam : Fin K → ℂ
  lam_spec : Multiset.map lam univ.val = C.Pc.roots.filter (fun a ↦ η < rootDrift a)
  tau : Fin K → ℝ
  tau_lower : ∀ i, max (2 * rootDrift (lam i)) W.sigma ≤ tau i
  tau_upper : ∀ i, tau i ≤ 2 * max (2 * rootDrift (lam i)) W.sigma
  mu_injective : Function.Injective
    fun i ↦ -Complex.exp (tau i + (rootZeta (lam i)).im * Complex.I)

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

/-- The moved poles `μ_i = -e^{τ_i + iθ_i}`. -/
noncomputable def mu (i : Fin F.K) : ℂ :=
  -Complex.exp (F.tau i + (rootZeta (F.lam i)).im * Complex.I)

/-- `𝒞(z) = ∏_i (1 - z/λ_i)`. -/
noncomputable def Cf : ℂ[X] := filterPoly F.lam

/-- `𝒟(z) = ∏_i (1 - z/μ_i)`. -/
noncomputable def Df : ℂ[X] := filterPoly F.mu

/-- The coefficients `φ_j` of `𝒞/𝒟 = ∑_j φ_j z^j`. -/
noncomputable def phi (j : ℕ) : ℂ := rationalCoeff F.Cf F.Df j

/-- The filtered word `X_k = ∑_{j=0}^{n-k} φ_j Z_{k+j}` (here `Z = 0` beyond `n`). -/
noncomputable def X (k : ℤ) : ℂ := ∑ j ∈ range (n + 1), F.phi j * S.Z (k + j)

/-- `𝒞♯` of Lemma `lem:binomial-transform`(d). -/
noncomputable def Csharp : ℂ[X] := sharpPoly n F.lam

/-- `𝒟♯` of Lemma `lem:binomial-transform`(d). -/
noncomputable def Dsharp : ℂ[X] := sharpPoly n F.mu

/-- The retained roots: the distinct roots of `P` of drift at most `η`. -/
noncomputable def retained (_ : FilterData C W η) : Finset ℂ :=
  C.Pc.roots.toFinset.filter (fun a ↦ rootDrift a ≤ η)

/-- The component `y_ret` of `y` on the retained roots. -/
noncomputable def yret : ℤ → ℂ := seqComponent C.Pc F.retained C.yc

/-- The retained factor `∏_{retained λ} (z - λ)^{m_λ}` of `P`. -/
noncomputable def Pret : ℂ[X] := rootPart C.Pc F.retained

/-- A polynomial `R` with `R ≡ 𝒞/𝒟` modulo the retained factor (it exists because `𝒟` has no
retained root, `hermite_spec`). -/
noncomputable def hermite : ℂ[X] :=
  Classical.epsilon (fun R : ℂ[X] ↦ F.Pret ∣ F.Df * R - F.Cf)

/-- The retained recurrence `v = R(S) y_ret`. On solutions of the retained factor the operator
`R(S)` is the operator `∑_{j ≥ 0} φ_j S^j` of the manuscript (`v_k = ∑_j φ_j y_{ret,k+j}`), since
`R ≡ 𝒞/𝒟` to the multiplicity of every retained root; see `FilterData.v_eq_tsum`. -/
noncomputable def v : ℤ → ℂ := aeval sequenceShift F.hermite F.yret

/-- The filtered defects `E_k = X_k - v_k`. -/
noncomputable def E (k : ℤ) : ℂ := F.X k - F.v k

end FilterData

end SymBoolFunc


