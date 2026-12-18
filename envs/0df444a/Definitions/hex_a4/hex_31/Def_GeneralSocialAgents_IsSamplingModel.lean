-- Prove2me | Definitions.hex_a4.hex_31.Def_GeneralSocialAgents_IsSamplingModel
-- name    : GeneralSocialAgents_IsSamplingModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:52.125483+00:00
-- url     : https://prove2.me/theorems/a4315171-8a7a-582a-a526-b1286c1122d6
-- title:
--   The two-stage sample (Assumptions 1–2) and the estimators Λ̂_s, Λ̄_S (Eqs. (3)–(4))
-- statement:
--   On a probability space, settings $s_i$ and human responses $y_{i,j}$ ($i,j\in\mathbb N$) form the sampling model of Assumptions 1–2 if they are measurable, the cells $(s_i,(y_{i,j})_j)$ are mutually independent across $i$, and each cell has the law of: draw $s\sim\pi$, then draw $y_{\cdot}$ i.i.d. from $P(\cdot\mid s)$. With $m:X\to\mathbb N$ the number of human responses per setting, Eq. (3) is $\hat\Lambda_{s_i}=\frac1{m(s_i)}\sum_{j<m(s_i)}r(s_i,y_{i,j})$ and Eq. (4) is $\bar\Lambda_S=\frac1n\sum_{i<n}\hat\Lambda_{s_i}$.
--
--   Differences from the source:
--   - reading: S = {s1, …, sn} ⊂ X "randomly sampled from π" (Assumption 1), with n → ∞ over a finite X → settings are an i.i.d. sequence s_0, s_1, … with law π (drawn with replacement); a repeated setting is a new cell with fresh responses; reason: footnote 18 takes "expectation over the i.i.d. draw of the settings"; n → ∞ over a finite X is impossible without replacement
--   - reading: Assumption 2: humans randomly assigned; responses within a setting are independent draws from P(y|s) → the cells (s_i, (y_{i,j})_j) are mutually independent across i, each with law π.bind (x ↦ δ_x ⊗ P(·|x)^{⊗ℕ}) (IsSamplingModel); reason: the proof treats the Λ̂_{s_i} as i.i.d.; this is exactly the independence the proof uses, and nothing stronger
--   - encoding: y_{s,1}, …, y_{s,m_s}, settings s_1, …, s_n, sums from 1 → 0-based indices: responses y_{i,0}, …, y_{i,m(s_i)−1} of an infinite i.i.d. sequence, draws i < n; reason: index shift; the unused responses j ≥ m(s_i) do not enter any estimator
--   - generalization: the paper's response set Y is countable and discrete → `cellLaw`, `IsSamplingModel`, and the estimator declarations are reusable for arbitrary measurable Y; reason: every source instance is recovered by the countable discrete typeclass assumptions on all claim-bearing theorems
-- source:
--   arXiv:2508.17407v5, §4, Assumptions 1–2, Equations (3)–(4), pp. 23–24 (PDF 24–25)

import Definitions.hex_47.hex_4e.Def_GeneralSocialAgents_Lambda

/-!
# General Social Agents (arXiv:2508.17407v5): the two-stage sample and the estimators (pp. 23–24)

Data (pp. 23–24, PDF 24–25): settings `s₁, …, s_n` and, for each sampled setting `s`, human
responses `y_s = (y_{s,1}, …, y_{s,m_s})`. Assumptions 1–2, read as in the proof of Proposition 1
(footnote 18, "the i.i.d. draw of the settings"): the cells `(s_i, (y_{i,j})_j)` are i.i.d. across
draws `i`; `s_i ∼ π`; given `s_i`, the responses `y_{i,0}, y_{i,1}, …` are i.i.d. with law
`P(·|s_i)`. Settings are drawn with replacement; a repeated setting is a new cell with fresh
responses. Only the first `m(s_i)` responses of cell `i` are used. Indices start at `0`.

Equations (3)–(4) (p. 24, PDF 25):
`Λ̂_s = (1/m_s) ∑_{j=1}^{m_s} [log P̂_{θ′}(y_{s,j}|s) − log P̂_{θ″}(y_{s,j}|s)]` and
`Λ̄_S = (1/n) ∑_{s∈S} Λ̂_s` (an average over the `n` draws).
-/

namespace GeneralSocialAgents

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {X Y Ω : Type*}

/-- The law of one cell `(s, (y_j)_{j∈ℕ})`: `s ∼ π`, and given `s = x` the responses are i.i.d.
`P(·|x)`. This is `π.bind (x ↦ δ_x ⊗ P(·|x)^{⊗ℕ})`, written as the finite mixture
`∑ₓ π(x) • (δ_x ⊗ P(·|x)^{⊗ℕ})`. -/
noncomputable def cellLaw [Fintype X] [MeasurableSpace X] [MeasurableSpace Y] (π : PMF X)
    (P : X → PMF Y) : Measure (X × (ℕ → Y)) :=
  ∑ x, π x • (Measure.dirac x).prod (Measure.infinitePi fun _ : ℕ => (P x).toMeasure)

/-- The sampling model of Assumptions 1–2 on a probability space `(Ω, μ)`: the settings
`s i : Ω → X` and responses `y i j : Ω → Y` (draw `i`, response `j`) are measurable, the cells
`ω ↦ (s i ω, (y i j ω)_j)` are mutually independent across `i`, and each has law `cellLaw π P`. -/
structure IsSamplingModel [Fintype X] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    (μ : Measure Ω) (π : PMF X) (P : X → PMF Y) (s : ℕ → Ω → X) (y : ℕ → ℕ → Ω → Y) :
    Prop where
  measurable_s : ∀ i, Measurable (s i)
  measurable_y : ∀ i j, Measurable (y i j)
  iIndep : iIndepFun (fun i ω => (s i ω, fun j => y i j ω)) μ
  law : ∀ i, μ.map (fun ω => (s i ω, fun j => y i j ω)) = cellLaw π P

/-- Equation (3) for one cell: at setting `x` with response sequence `ys`,
`(1/m_x) ∑_{j<m_x} [log P̂_{θ′}(ys_j|x) − log P̂_{θ″}(ys_j|x)]`. -/
noncomputable def perSettingEstimate (Q₁ Q₂ : X → PMF Y) (m : X → ℕ) (x : X) (ys : ℕ → Y) : ℝ :=
  (m x : ℝ)⁻¹ * ∑ j ∈ Finset.range (m x), logRatio Q₁ Q₂ x (ys j)

/-- Equation (3): `Λ̂_{s_i}`, the per-setting estimate of draw `i`. -/
noncomputable def LambdaHat (Q₁ Q₂ : X → PMF Y) (m : X → ℕ) (s : ℕ → Ω → X)
    (y : ℕ → ℕ → Ω → Y) (i : ℕ) (ω : Ω) : ℝ :=
  perSettingEstimate Q₁ Q₂ m (s i ω) (fun j => y i j ω)

/-- Equation (4): `Λ̄_S = (1/n) ∑_{i<n} Λ̂_{s_i}` for the first `n` draws. -/
noncomputable def LambdaBarS (Q₁ Q₂ : X → PMF Y) (m : X → ℕ) (s : ℕ → Ω → X)
    (y : ℕ → ℕ → Ω → Y) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, LambdaHat Q₁ Q₂ m s y i ω

end GeneralSocialAgents


