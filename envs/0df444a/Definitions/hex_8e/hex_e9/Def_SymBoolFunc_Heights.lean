-- Prove2me | Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
-- name    : SymBoolFunc_Heights
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:35:22.724282+00:00
-- url     : https://prove2.me/theorems/8ee9ac0b-34e4-5341-a104-c677dece377f
-- title:
--   Proposition 6.7 (Heights): admissible thresholds, retained generating function, $q_t$, and constants $C_K$, $C_E$
-- statement:
--   Objects of Section 6.5 (*Heights on a short agreement interval*).
--
--   - **`cEta`** $=c_\eta=\min(1,c_1)/400$.
--   - **`WorkingBlock.Admissible η`**: $\eta$ is *admissible*, $c_\eta/M\le\eta\le\kappa/8$ (eq. (6.6)).
--   - **`gfInner v n z`** $=\sum_{j\ge0}v_{\bar n+j}z^j$ and **`gfOuter v n z`** $=-\sum_{j\ge1}v_{\bar n-j}z^{-j}$, the two series of the retained generating function $R_v$ in (6.7), with $\bar n=\lfloor n/2\rfloor$.
--   - **`WorkingBlock.qt`** $=q_t=t/(n-t)$.
--   - **`HeightsHold C_K C_E`**: the statement of Proposition 6.7 for given constants, with $H_0=C_EM\ell/w$. For large $\Lambda$ (eventually in $\Lambda_*$, then in $n$), for every standing datum, central data, working block, admissible $\eta$ and filter at threshold $\eta$:
--     1. (a) $K\le T/\eta\le C_KM\ell/(\Lambda w)$, $K+1<u$, and $|X_k|\le e^\ell$ for $0\le k\le n$;
--     2. (b) $|v_k|\le e^{H_0}$ for $t\le k\le n-t-1$;
--     3. (c) $|E_{n-t-s}|\le e^{H_0-64\kappa s}$ for $1\le s<u$, and $|E_{t-s}|,|E_{n-t+s}|\le e^{H_0+\kappa s/2}$ for $0\le s\le t$ (eq. (6.8));
--     4. (d) each of $\sum_{k=0}^tq_t^{t-k}|E_k|$, $\sum_{k=n-t}^nq_t^{k-(n-t)}|E_k|$ and $\sum_{t<k<n-t}q_t^{-(n-t-k)}|E_k|$ is at most $e^{H_0}/\kappa$, and $q_t\le e^{-2\kappa}$, $q_t^{-1}\le e^{2.01\kappa}$ (eq. (6.9));
--     5. (e) under (D), there is a two-sided $\omega$ with $\mathcal D(\mathsf S)\omega=0$, $E_k=\omega_k$ for $t<k<n-t$, $E_t=\mathfrak e+\omega_t$ and $|\omega_t|\le e^{H_0-64S}$;
--     6. (f) for $4\eta\le\tau\le1/16$ and $|z|=e^{2\tau}$, the outer series converges and $|R_v(z)|\le e^{C_EM\ell}$.
--   - **`hgtCK`** $=C_K=C_T/(c_\eta c_1)$.
--   - **`hgtC1`** $=C_1=(\log(4C_d)+10+C_h)\cdot\frac4{c_1}+C_K+\frac{2C_h}{c_1}$, **`hgtC2`** $=C_1+\frac{16}{c_1}+2C_K$, **`hgtC3`** $=C_1+(\log(16C_d/c_1+1)+5+C_h)\frac4{c_1}+\frac{64C_h}{c_1}$, **`hgtCf`** $=C_1+\log(2C_d)+5+C_h+C_h/c_\eta+\log\frac1{4c_\eta^2}$: auxiliary explicit constants of the proof. Here $C_T,C_h$ are the constants `standingConsts` of Proposition 5.8.
--   - **`hgtCE`** $=C_E=C_2+C_3+4/c_1+C_f$.
--
--   Proposition 6.7 shows that all heights are $O(M\ell)$. These bounds feed the far-sector Lemma 7.4, the root count of Section 8 and the endpoint comparison of Section 9.
--
--   **Formalization Note.** The two series are Mathlib `tsum`s, which are $0$ when not summable; part (f) asserts summability of the outer series explicitly. The quantifier over filters ranges over the structure `FilterData`, which includes $u\le n/128$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.5: eqs. (6.6)–(6.9) and Proposition 6.7 (Heights). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Heights.lean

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

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

/-- `c_η = min(1, c₁)/400`. -/
noncomputable def cEta : ℝ := min 1 cOne / 400

/-- An admissible threshold: `c_η/M ≤ η ≤ κ/8` (`eq:admissible-threshold`). -/
def WorkingBlock.Admissible (W : WorkingBlock C) (η : ℝ) : Prop :=
  cEta / scaleM Λs n ≤ η ∧ η ≤ W.kappa / 8

/-- The first series of `eq:retained-generating-function`: `∑_{j ≥ 0} v_{n̄+j} z^j`. -/
noncomputable def gfInner (v : ℤ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, v ((n / 2 : ℕ) + j) * z ^ j

/-- The second series of `eq:retained-generating-function`: `-∑_{j ≥ 1} v_{n̄-j} z^{-j}`. -/
noncomputable def gfOuter (v : ℤ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  -∑' j : ℕ, v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)

/-- `q_t = t/(n-t)`. -/
noncomputable def WorkingBlock.qt (W : WorkingBlock C) : ℝ := (W.t : ℝ) / (n - W.t)

/-- The conclusions of Proposition `prop:filtered-defect-heights` for given constants `C_K, C_E`,
with `H₀ = C_E M ℓ / w`. -/
def HeightsHold (CK CE : ℝ) : Prop :=
  ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
    (W : WorkingBlock C) (η : ℝ), W.Admissible η →
    ∀ F : FilterData C W η,
    -- (a)
    ((F.K : ℝ) ≤ totalDrift C.Pc / η ∧
      totalDrift C.Pc / η ≤ CK * scaleM Λs n * ellOf n / (scaleLam Λs n * W.w) ∧
      F.K + 1 < W.u ∧ ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp (ellOf n)) ∧
    -- (b)
    (∀ k : ℤ, (W.t : ℤ) ≤ k → k ≤ (n : ℤ) - W.t - 1 →
      ‖F.v k‖ ≤ Real.exp (CE * scaleM Λs n * ellOf n / W.w)) ∧
    -- (c), equation `eq:defect-envelopes`
    ((∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖F.E ((n : ℤ) - W.t - s)‖ ≤
        Real.exp (CE * scaleM Λs n * ellOf n / W.w - 64 * W.kappa * s)) ∧
     (∀ s : ℕ, s ≤ W.t →
      ‖F.E ((W.t : ℤ) - s)‖ ≤ Real.exp (CE * scaleM Λs n * ellOf n / W.w + W.kappa * s / 2) ∧
      ‖F.E ((n : ℤ) - W.t + s)‖ ≤
        Real.exp (CE * scaleM Λs n * ellOf n / W.w + W.kappa * s / 2))) ∧
    -- (d), equation `eq:defect-weighted-sums`
    (∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖F.E k‖ ≤
        Real.exp (CE * scaleM Λs n * ellOf n / W.w) / W.kappa ∧
      ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ ≤
        Real.exp (CE * scaleM Λs n * ellOf n / W.w) / W.kappa ∧
      ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖ ≤
        Real.exp (CE * scaleM Λs n * ellOf n / W.w) / W.kappa ∧
      W.qt ≤ Real.exp (-2 * W.kappa) ∧ W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa)) ∧
    -- (e)
    (W.HasDefect → ∃ ω : ℤ → ℂ, TwoSidedPolynomialRecurrence ω F.Df ∧
      (∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → F.E k = ω k) ∧
      F.E W.t = W.e + ω W.t ∧
      ‖ω W.t‖ ≤ Real.exp (CE * scaleM Λs n * ellOf n / W.w - 64 * W.bigS)) ∧
    -- (f)
    (∀ τ : ℝ, 4 * η ≤ τ → τ ≤ 1 / 16 → ∀ z : ℂ, ‖z‖ = Real.exp (2 * τ) →
      Summable (fun j : ℕ ↦ F.v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)) ∧
      ‖gfOuter F.v n z‖ ≤ Real.exp (CE * scaleM Λs n * ellOf n))

/-- `C_K = C_T/(c_η c₁)`. -/
noncomputable def hgtCK : ℝ := standingConsts.CT / (cEta * cOne)

/-- `C₁` of the bound `V ≤ e^{C₁ M ℓ/w}`. -/
noncomputable def hgtC1 : ℝ :=
  (Real.log (4 * CDeg) + 10 + standingConsts.Ch) * (4 / cOne) + hgtCK +
    2 * standingConsts.Ch / cOne

/-- `C₂` of `2V √(2B) 4^K e^{σ/2} ≤ e^{C₂ L}`. -/
noncomputable def hgtC2 : ℝ := hgtC1 + 16 / cOne + 2 * hgtCK

/-- `C₃` of `V √(2d_A/κ) e^{h + 16h/κ + 3κ/4} ≤ e^{C₃ L}`. -/
noncomputable def hgtC3 : ℝ :=
  hgtC1 + (Real.log (16 * CDeg / cOne + 1) + 5 + standingConsts.Ch) * (4 / cOne) +
    64 * standingConsts.Ch / cOne

/-- `C_f` of part (f). -/
noncomputable def hgtCf : ℝ :=
  hgtC1 + Real.log (2 * CDeg) + 5 + standingConsts.Ch + standingConsts.Ch / cEta +
    Real.log (1 / (4 * cEta ^ 2))

/-- `C_E` of Proposition `prop:filtered-defect-heights`. -/
noncomputable def hgtCE : ℝ := hgtC2 + hgtC3 + 4 / cOne + hgtCf

end SymBoolFunc


