-- Prove2me | Definitions.hex_59.hex_5d.Def_DiffusionBanner_Setting
-- name    : DiffusionBanner_Setting
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:13.269139+00:00
-- url     : https://prove2.me/theorems/595da75c-a2c1-5d60-9d7e-a7b7cca942f5
-- title:
--   Image generation auction — alignments, randomized allocation rules and the expected alignment
-- statement:
--   The image space $\mathcal I$ is an arbitrary measurable space; bidders are $\mathrm{Fin}\,n$.
--
--   1. **Alignments** (p. 9): bidder $i$'s alignment $\alpha_i=\alpha(\cdot,c_i):\mathcal I\to[0,1]$ with its public caption $c_i$, measurable. A bidder of type $m_i\ge0$ values image $I$ at $v_i(I)=m_i\,\alpha_i(I)$.
--   2. **Randomized allocation rule**: a map $\mu$ from bid profiles $b\in\mathbb R^n$ to probability measures on $\mathcal I$, the law of the output image.
--   3. **Expected alignment** (p. 11): $x_i(b_i,b_{-i}) := \mathbb E[\alpha(I,c_i)\mid b,c] = \int \alpha_i\,d\mu(b)$.
--   4. **Expected value** of a type-$m$ bidder $i$ at profile $b$: $\int m\,\alpha_i\,d\mu(b)$.
--   5. **Expected utility** under price rule (7): expected value minus $p_i(b)$, where $p$ is the Myerson payment (7) of the expected alignment.
--
--   **Formalization Note** The paper's allocation rule (run the composite-score reverse diffusion $k$ times and output the sample of largest bid welfare $\sum_i b_i\alpha_i$, p. 10) is modelled only through its output law; diffusion, CLIP and the $k$-sample argmax are not formalized, and the paper's rule is one such map. The system prompt (bidder 0, fixed type $m_0$, not strategic) is absorbed in the allocation rule. The expected value is the integral of the value, not $m\,x_i$ by definition. Measurability of $\alpha_i$ makes the expectation meaningful.
-- source:
--   Sun, Huang, Zhu, Daras and Daskalakis, Diffusion Based Auctions for Multi-Winner Banner Ads, arXiv:2610.14473v1, Section 3.2 and Section 3.5.1, pp. 9-11

import Mathlib
import Definitions.hex_ef.hex_b2.Def_DiffusionBanner_Mechanism

namespace DiffusionBanner

/-!
# The image generation auction: alignments, randomized allocation rules, expected alignment

Sun, Huang, Zhu, Daras and Daskalakis, *Diffusion Based Auctions for Multi-Winner Banner Ads*,
arXiv:2610.14473v1, Section 3.2 (p. 9) and Section 3.5.1 (p. 11).

**Formalization Note.**
* The image space `𝓘` (natural images, which the paper leaves unspecified) is an arbitrary
  measurable space `Img`. Bidders are `Fin n`.
* Captions are fixed and public, so bidder `i`'s alignment `α(·, c_i)` is a fixed function
  `α i : Img → ℝ` with values in `[0, 1]` (p. 9). Measurability is part of `IsAlignment`: the
  paper takes expectations of `α(I, c_i)` for a random image `I`, which presumes it.
* The randomized allocation rule (k composite-score reverse diffusion runs, output the sample of
  largest bid welfare, p. 10) is modelled only through its output law: a map from bid profiles to
  probability measures on images. The diffusion process, CLIP and the k-sample argmax are not
  formalized; the paper's rule is one such map.
* `expectedAlignment μ α b i = E[α(I, c_i) | b, c]` is the paper's `x_i(b_i, b_{-i})` (p. 11).
* `expectedValue μ α i m b = E[m · α(I, c_i)]` is the expected value of a type-`m` bidder
  (valuation `v_i(I) = m_i · α(I, c_i)`, p. 9). It is defined as the integral of the value, not as
  `m · x_i`; that they agree is part (a) of the goal.
* `expectedUtility` charges the Myerson price (7) computed from the expected alignment.
* The system prompt (bidder 0 of p. 9, with fixed type `m_0`, not strategic) is absorbed in the
  allocation rule.
-/

open MeasureTheory

/-- Alignment functions (p. 9): bidder `i`'s alignment `α(·, c_i)` is measurable with values in
`[0, 1]`. -/
def IsAlignment {Img : Type*} [MeasurableSpace Img] {n : ℕ} (α : Fin n → Img → ℝ) : Prop :=
  (∀ i, Measurable (α i)) ∧ ∀ i I, 0 ≤ α i I ∧ α i I ≤ 1

/-- A randomized allocation rule: the law of the output image as a function of the bid profile. -/
abbrev RandomizedAllocation (Img : Type*) [MeasurableSpace Img] (n : ℕ) : Type _ :=
  (Fin n → ℝ) → ProbabilityMeasure Img

/-- The expected alignment `x_i(b_i, b_{-i}) := E[α(I, c_i) | b, c]` (p. 11). -/
noncomputable def expectedAlignment {Img : Type*} [MeasurableSpace Img] {n : ℕ}
    (μ : RandomizedAllocation Img n) (α : Fin n → Img → ℝ) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ I, α i I ∂(μ b : Measure Img)

/-- The expected value `E[v_i(I)] = E[m · α(I, c_i)]` of a bidder `i` of type `m` when the bid
profile is `b` (pp. 9, 11). -/
noncomputable def expectedValue {Img : Type*} [MeasurableSpace Img] {n : ℕ}
    (μ : RandomizedAllocation Img n) (α : Fin n → Img → ℝ) (i : Fin n) (m : ℝ)
    (b : Fin n → ℝ) : ℝ :=
  ∫ I, m * α i I ∂(μ b : Measure Img)

/-- Expected quasi-linear utility of a type-`m` bidder `i` at the bid profile `b` when charged the
Myerson price (7) of the expected alignment (p. 11). -/
noncomputable def expectedUtility {Img : Type*} [MeasurableSpace Img] {n : ℕ}
    (μ : RandomizedAllocation Img n) (α : Fin n → Img → ℝ) (i : Fin n) (m : ℝ)
    (b : Fin n → ℝ) : ℝ :=
  expectedValue μ α i m b - myersonPayment (expectedAlignment μ α) b i

end DiffusionBanner


