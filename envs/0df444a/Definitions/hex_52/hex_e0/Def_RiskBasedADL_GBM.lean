-- Prove2me | Definitions.hex_52.hex_e0.Def_RiskBasedADL_GBM
-- name    : RiskBasedADL_GBM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:17.175934+00:00
-- url     : https://prove2.me/theorems/52e00bf6-c878-5630-88a0-c8a70c07eea5
-- title:
--   GBM terminal price (52), $\Phi$, $z_\beta$, $p_\beta$ (53), $\mu_{\mathrm{tail}}$, conditional tail expectation, $d_1,d_2$ (60)
-- statement:
--   **Section A.6 (p. 59).**
--   - $p_T=p_\tau\exp((\mu-\sigma^2/2)\Delta+\sigma\sqrt\Delta Z)$ with $Z\sim N(0,1)$ (52).
--   - $\Phi$ is the standard normal cdf and $z_\beta=\Phi^{-1}(\beta)$.
--   - $p_\beta=p_\tau\exp((\mu-\sigma^2/2)\Delta+\sigma\sqrt\Delta z_\beta)$ (53).
--   - $\mu_{\mathrm{tail}}=\mathbb E[p_T\mathbf 1\{p_T\ge p_\beta\}]/(1-\beta)$.
--   - $\mathbb E[Y\mid A]=\mathbb E[Y\mathbf 1_A]/P(A)$.
--   - $d_1(K)=(\log(p_\tau/K)+(\mu+\sigma^2/2)\Delta)/(\sigma\sqrt\Delta)$ and $d_2=d_1-\sigma\sqrt\Delta$ (60).
--
--   **Formalization Note** $\Phi$ is the cdf of Mathlib's `gaussianReal 0 1`. $z_\beta$ is the left quantile $\inf\{z:\Phi(z)\ge\beta\}$, which equals $\Phi^{-1}(\beta)$ because $\Phi$ is continuous and strictly increasing.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Section A.6, eqs. (52)–(54), (59)–(60), pp. 59–60

import Mathlib

open MeasureTheory ProbabilityTheory

namespace RiskBasedADL

/-- The standard normal cdf `Φ` (arXiv:2603.15963v2, Section A.6, p. 59), i.e. the cdf of
Mathlib's `gaussianReal 0 1`. -/
noncomputable def stdNormalCdf (z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z

/-- `z_β = Φ⁻¹(β)` (p. 59).

**Formalization Note** Written as the left quantile `inf {z : Φ(z) ≥ β}`; since `Φ` is continuous
and strictly increasing, for `β ∈ (0, 1)` this is the unique `z` with `Φ(z) = β`. -/
noncomputable def stdNormalQuantile (β : ℝ) : ℝ :=
  sInf {z : ℝ | β ≤ stdNormalCdf z}

/-- **Geometric Brownian motion terminal price** (eq. (52), p. 59): `Z` is a standard normal
random variable on `(Ω, P)` and `p_T = pτ exp((µ − σ²/2)∆ + σ √∆ Z)` pointwise. -/
def IsGBM {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT Z : Ω → ℝ)
    (pτ mu σ Δ : ℝ) : Prop :=
  Measurable Z ∧ P.map Z = gaussianReal 0 1 ∧
    ∀ ω, pT ω = pτ * Real.exp ((mu - σ ^ 2 / 2) * Δ + σ * Real.sqrt Δ * Z ω)

/-- The GBM price quantile `p_β = pτ exp((µ − σ²/2)∆ + σ √∆ z_β)` (eq. (53), p. 59). -/
noncomputable def gbmPBeta (pτ mu σ Δ β : ℝ) : ℝ :=
  pτ * Real.exp ((mu - σ ^ 2 / 2) * Δ + σ * Real.sqrt Δ * stdNormalQuantile β)

/-- The tail mean `µ_tail = E[p_T 1{p_T ≥ p_β}]/(1 − β)` (p. 59, the right-hand expression of the
definition `µ_tail = E[p_T | p_T ≥ p_β] = E[p_T 1{p_T ≥ p_β}]/(1 − β)`). -/
noncomputable def tailMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ)
    (pβ β : ℝ) : ℝ :=
  (∫ ω, Set.indicator {ω | pβ ≤ pT ω} pT ω ∂P) / (1 - β)

/-- Elementary conditional expectation of `Y` given an event `A`:
`E[Y | A] = E[Y 1_A] / P(A)` (used in Lemma A.21, p. 59). -/
noncomputable def condExpOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (A : Set Ω) : ℝ :=
  (∫ ω, Set.indicator A Y ω ∂P) / P.real A

/-- `d₁(K) = (log(pτ/K) + (µ + σ²/2)∆)/(σ√∆)` (eq. (60), p. 60). -/
noncomputable def bsD1 (pτ mu σ Δ K : ℝ) : ℝ :=
  (Real.log (pτ / K) + (mu + σ ^ 2 / 2) * Δ) / (σ * Real.sqrt Δ)

/-- `d₂(K) = d₁(K) − σ√∆` (eq. (60), p. 60). -/
noncomputable def bsD2 (pτ mu σ Δ K : ℝ) : ℝ :=
  bsD1 pτ mu σ Δ K - σ * Real.sqrt Δ

end RiskBasedADL


