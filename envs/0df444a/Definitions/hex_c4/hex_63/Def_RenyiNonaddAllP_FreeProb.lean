-- Prove2me | Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
-- name    : RenyiNonaddAllP_FreeProb
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:43.437951+00:00
-- url     : https://prove2.me/theorems/c463fb4d-f720-54f1-a58c-2826006dfc2f
-- title:
--   Cauchy transform, R-transform, free additive convolution $\boxplus$, $b_t$, $D_c$, $\mu_{a,t}$ (75), $\mu_X$ (93), $F(X)$ (94), $\max\operatorname{supp}$, $c_0,c_1$ (95)
-- statement:
--   Appendix A, pp. 13-17.
--
--   - $G_\mu(z)=\int(z-x)^{-1}d\mu(x)$; $R$ is an **R-transform** of $\mu$ if it is analytic near $0$ and $G_\mu(1/w+R(w))=w$ for small $w\ne0$ (so $K_\mu(w)=1/w+R(w)$ is the inverse branch of $G_\mu$ at $\infty$).
--   - **Free additive convolution** $\mu\boxplus\nu$: the compactly supported probability measure whose R-transform is $R_\mu+R_\nu$ near $0$ (74); $\mu^{\boxplus r}$ ($\mu^{\boxplus0}=\delta_0$); $D_c\mu$ the push-forward under $x\mapsto cx$; $b_t=(1-t)\delta_0+t\delta_1$.
--   - $\mu_{a,t}=\boxplus_{i=1}^k(D_{a_i/k}b_t)^{\boxplus k}$; $\mu_X$ the same with the eigenvalues of $X$; $F(X)=\int\log x\,d\mu_X(x)$; $\max\operatorname{supp}\mu$.
--   - $c_1=-k(1-t)/(k^4t-2k^2t+1)$, $c_0=(-1-kc_1)/k^2$.
--
--   **Formalization Note** The paper defines $\boxplus$ through free random variables in a tracial C*-probability space; here it is defined by the linearization $R_{\mu\boxplus\nu}=R_\mu+R_\nu$ (74), an equivalent characterization for compactly supported measures (the R-transform determines such a measure). Mathlib has no free probability.
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Section II-VI and Appendices A-C (see the module header)

import Mathlib
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic

/-!
# Free additive convolution and the laws `µ_{a,t}`, `µ_X`

arXiv:2607.15210v2, Appendix A-A b)-d), pp. 13-14, (74)-(75); Appendix A-B, (77)-(78), p. 15;
Appendix A-C, (93)-(95), p. 17.

* the Cauchy transform `G_µ(z) = ∫ (z − x)⁻¹ dµ(x)`;
* the R-transform: `R` analytic near `0` with `G_µ(1/w + R(w)) = w` for small `w ≠ 0`, i.e.
  `K_µ(w) = 1/w + R(w)` is the inverse branch of `G_µ` at `∞` (p. 14);
* free additive convolution `µ ⊞ ν` of compactly supported probability measures: the compactly
  supported probability measure whose R-transform is `R_µ + R_ν` near `0` ((74)); `µ^{⊞r}`, the
  dilation `D_cµ` (push-forward under `x ↦ cx`), `b_t = (1−t)δ₀ + tδ₁`;
* `µ_{a,t} = ⊞_{i=1}^k (D_{a_i/k} b_t)^{⊞k}` (75), `µ_X` for a Hermitian `X` with eigenvalues
  `a_1, …, a_k` (93), `F(X) = ∫ log x dµ_X(x)` (94), and the right edge `max supp µ`;
* the constants `c_1 = −k(1−t)/D_{k,t}`, `c_0 = (−1 − k c_1)/k²` with `D_{k,t} = k⁴t − 2k²t + 1`
  (95) (Appendix A-C notation).
-/

noncomputable section

namespace RenyiNonaddAllP

open MeasureTheory Classical

/-- The Cauchy transform `G_µ(z) = ∫ (z − x)⁻¹ dµ(x)` (p. 14). -/
def cauchyTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x, (z - (x : ℂ))⁻¹ ∂μ

/-- `µ` is a compactly supported probability measure on `ℝ`. -/
def IsCompactProb (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ R : ℝ, μ (Set.Icc (-R) R)ᶜ = 0

/-- `R` is an R-transform of `µ` on the disc of radius `ε` (p. 14): `R` is analytic on
`|w| < ε` and `K(w) = 1/w + R(w)` inverts the Cauchy transform there,
`G_µ(1/w + R(w)) = w` for `0 < |w| < ε`. (Near `0` such an `R` is unique: `1/w + R(w) → ∞`, where
`G_µ` is injective; it is the paper's `R_µ = K_µ − 1/w`.) -/
def IsRTransform (μ : Measure ℝ) (R : ℂ → ℂ) (ε : ℝ) : Prop :=
  0 < ε ∧ AnalyticOnNhd ℂ R (Metric.ball 0 ε) ∧
    ∀ w : ℂ, w ≠ 0 → ‖w‖ < ε → cauchyTransform μ (w⁻¹ + R w) = w

/-- `ρ = µ ⊞ ν` (p. 13, b); (74), p. 14): `ρ` is a compactly supported probability measure and,
on a common disc around `0`, `R_ρ = R_µ + R_ν`. -/
def IsFreeConv (μ ν ρ : Measure ℝ) : Prop :=
  IsCompactProb ρ ∧ ∃ (ε : ℝ) (Rμ Rν Rρ : ℂ → ℂ), IsRTransform μ Rμ ε ∧ IsRTransform ν Rν ε ∧
    IsRTransform ρ Rρ ε ∧ ∀ w ∈ Metric.ball (0 : ℂ) ε, Rρ w = Rμ w + Rν w

/-- The free additive convolution `µ ⊞ ν` (the measure `ρ` of `IsFreeConv`, unique when it exists;
the zero measure otherwise, which does not occur for compactly supported probability measures). -/
def freeConv (μ ν : Measure ℝ) : Measure ℝ :=
  if h : ∃ ρ, IsFreeConv μ ν ρ then h.choose else 0

/-- The `r`-fold free convolution `µ^{⊞r}` (`µ^{⊞0} = δ₀`, the unit of `⊞`). -/
def freePow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | r + 1 => freeConv (freePow μ r) μ

/-- The dilation `D_cµ`, the push-forward of `µ` under `x ↦ cx` (p. 13). -/
def dilate (c : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  μ.map (fun x => c * x)

/-- The Bernoulli law `b_t = (1 − t)δ₀ + tδ₁` (p. 6, p. 14). -/
def bern (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - t) • Measure.dirac 0 + ENNReal.ofReal t • Measure.dirac 1

/-- The free convolution `µ₁ ⊞ ⋯ ⊞ µ_m` of a list of measures (`δ₀` for the empty list). -/
def freeConvList : List (Measure ℝ) → Measure ℝ
  | [] => Measure.dirac 0
  | μ :: l => freeConv μ (freeConvList l)

/-- `µ_{a,t} = ⊞_{i=1}^k (D_{a_i/k} b_t)^{⊞k}` ((75), p. 14). -/
def muAT (k : ℕ) (a : Fin k → ℝ) (t : ℝ) : Measure ℝ :=
  freeConvList ((List.finRange k).map fun i => freePow (dilate (a i / k) (bern t)) k)

/-- `µ_X = ⊞_{i=1}^k (D_{a_i/k} b_t)^{⊞k}` for `X ∈ M_k` with eigenvalues `a_1, …, a_k` ((93), p. 17),
the eigenvalues taken in increasing order. -/
def muX (k : ℕ) (t : ℝ) (X : Matrix (Fin k) (Fin k) ℂ) : Measure ℝ :=
  freeConvList (((spec X).sort (· ≤ ·)).map fun a => freePow (dilate (a / k) (bern t)) k)

/-- `F(X) = ∫ log x dµ_X(x)` ((94), p. 17). -/
def Flog (k : ℕ) (t : ℝ) (X : Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  ∫ x, Real.log x ∂(muX k t X)

/-- The right spectral edge `max supp µ` (the supremum of the closed support of `µ`). -/
def maxSupp (μ : Measure ℝ) : ℝ :=
  sSup μ.support

/-- `c_1 = −k(1 − t)/D_{k,t}` with `D_{k,t} = k⁴t − 2k²t + 1` ((95), p. 17, Appendix A-C notation). -/
def c1 (k : ℕ) (t : ℝ) : ℝ :=
  -((k : ℝ) * (1 - t)) / ((k : ℝ) ^ 4 * t - 2 * (k : ℝ) ^ 2 * t + 1)

/-- `c_0 = (−1 − k c_1)/k²` ((95), p. 17). -/
def c0 (k : ℕ) (t : ℝ) : ℝ :=
  (-1 - (k : ℝ) * c1 k t) / (k : ℝ) ^ 2

end RenyiNonaddAllP


