-- Prove2me | Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
-- name    : ProphetLDP_IsLDP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:34.887643+00:00
-- url     : https://prove2.me/theorems/8a436789-dee6-5cd6-af16-63de3bf83e91
-- title:
--   ε-locally differentially private mechanisms Q_ε (eq. (2)) and Bernoulli reports
-- statement:
--   A **mechanism** is a Markov kernel $Q(\cdot\mid x)$ from the value space $\mathbb R_{\ge0}$ to a measurable output space $\Omega$. It is **$\varepsilon$-LDP** (eq. (2)) if
--   $$Q(S\mid x)\le e^{\varepsilon}\,Q(S\mid x')\qquad\text{for all values }x,x'\ge0\text{ and every measurable }S\subseteq\Omega .$$
--   $\mathcal Q_\varepsilon$ is the class of such mechanisms. A **binary** mechanism ($\mathcal Q_{\varepsilon,B}$, §4.2) is an $\varepsilon$-LDP kernel into $\{0,1\}$, encoded as `Bool` (`true` is the report $1$); constant reports are allowed. $\mathrm{Ber}(p)$ is `bern p`, the law on `Bool` giving `true` probability $p$.
--
--   **Formalization Note.** `IsLDP ε Q` bundles "Markov kernel" with inequality (2); $e^\varepsilon$ is `ENNReal.ofReal (Real.exp ε)`. The output space is arbitrary (any measurable space); "$S\subset\mathrm{Range}(Q)$" is read as every measurable set of reports.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, §3.1, eq. (2), p. 6; binary mechanisms Q_{ε,B}, §4.2, p. 9

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# ε-locally differentially private mechanisms and Bernoulli reports

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, §3.1, eq. (2), p. 6 (PDF 7); binary mechanisms `Q_{ε,B}`, §4.2, p. 9 (PDF 10).

"A randomised mechanism `Q` satisfies `ε`-LDP if `∀ x, x' ∈ X, ∀ S ⊂ Range(Q), Q(S | x) ≤ e^ε Q(S | x')`
(2) … We denote `Q_ε` the set of `ε`-LDP mechanisms." "`Q_{ε,B} = {Q ∈ Q_ε : Range(Q) = {0, 1}}`."

**Formalization Note.**
* The input universe is the value space `ℝ≥0` (the paper's values are non-negative, `X_i ∈ ℝ_+`).
  A mechanism is a Markov kernel `Q : Kernel ℝ≥0 Ω` into an arbitrary measurable output space `Ω`;
  `Q x S` is `Q(S | x)`. "`S ⊂ Range(Q)`" is read as "every measurable `S ⊆ Ω`".
* `IsLDP ε Q` bundles the two requirements: `Q` is a Markov kernel (each `Q(· | x)` is a probability
  law) and the privacy inequality (2), with `e^ε` as `ENNReal.ofReal (Real.exp ε)`. The theorems take
  `0 ≤ ε` as the paper does.
* A binary mechanism (`Q_{ε,B}`) is an `IsLDP` kernel into `Bool`, with `true` for the report `1`
  and `false` for `0`. A constant report is allowed (the cases `1` and `0` of eq. (14)).
* `bern p` is the Bernoulli law `Ber(p)` on `Bool` (`P(true) = p`), for `p ∈ [0, 1]`.
-/

/-- `Q` is an `ε`-LDP mechanism (eq. (2), p. 6): a Markov kernel from values to reports with
`Q(S | x) ≤ e^ε Q(S | x')` for all values `x, x'` and every measurable set `S` of reports. -/
def IsLDP (ε : ℝ) {Ω : Type*} [MeasurableSpace Ω] (Q : Kernel ℝ≥0 Ω) : Prop :=
  IsMarkovKernel Q ∧
    ∀ (x x' : ℝ≥0) (S : Set Ω), MeasurableSet S → Q x S ≤ ENNReal.ofReal (Real.exp ε) * Q x' S

/-- The Bernoulli law `Ber(p)` on `Bool`: `true` (the report `1`) with probability `p`. -/
noncomputable def bern (p : ℝ≥0∞) : Measure Bool :=
  p • Measure.dirac true + (1 - p) • Measure.dirac false

end ProphetLDP


