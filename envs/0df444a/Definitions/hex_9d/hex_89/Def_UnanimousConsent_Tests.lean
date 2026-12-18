-- Prove2me | Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
-- name    : UnanimousConsent_Tests
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:07.558285+00:00
-- url     : https://prove2.me/theorems/9d890064-27a5-52a9-aa7d-24497420f759
-- title:
--   Tests in the posterior formulation: Bayes-plausible measures on posteriors, realizable signals, binary and deterministic binary tests
-- statement:
--   **Tests** (Section 2, pp. 6-7). The paper views a test as an element of $\Delta(\Delta(\Theta))$ subject to Bayesian plausibility and uses this formulation interchangeably with $(S,\sigma)$. Here a **posterior** is a Borel probability measure on $\mathbb R$ (weak topology, Giry σ-algebra), and a **test** is a probability measure $\tau$ on posteriors with $\int\psi(B)\,d\tau(\psi)=G(B)$ for every Borel $B$.
--
--   * The **realizable signals** of $\tau$ are the points of its support (every neighbourhood has positive probability).
--   * $\tau$ is **binary** if it has at most two realizable signals (footnote 17: the one-signal test counts).
--   * For measurable $\Theta_1\subseteq\Theta$, the **deterministic binary test** $t_{\Theta_1}=G(\Theta_1)\,\delta_{G(\cdot\mid\Theta_1)}+G(\Theta_0)\,\delta_{G(\cdot\mid\Theta_0)}$, $\Theta_0=\Theta\setminus\Theta_1$ (Theorem 2, p. 12): the proposal posterior $G(\cdot\mid\Theta_1)$ and the null posterior $G(\cdot\mid\Theta_0)$.
--
--   **Formalization Note.** The conditional $G(\cdot\mid A)$ of a $G$-null set is undefined; it is then the point mass $\delta_0$, which enters $t_{\Theta_1}$ with weight $0$. Under Bayes plausibility almost every posterior, and hence every realizable one (a closed condition), gives full mass to $\Theta$, so posteriors are the elements of $\Delta(\Theta)$.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section 2, pp. 6-7 (PDF 7-8); Theorem 1 and footnote 17, pp. 10-11; Theorem 2, p. 12

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model

open MeasureTheory Set ProbabilityTheory

namespace UnanimousConsent

/-- A posterior (a belief about the state): a Borel probability measure on `ℝ`. The posteriors
that occur (realizable signals of a test) give full mass to `Θ`, so they are the elements of
`Δ(Θ)` of the paper (Section 2, p. 7). The space carries the weak topology and the Giry
σ-algebra. -/
abbrev Posterior : Type := ProbabilityMeasure ℝ

/-- A test in the posterior formulation (Section 2, p. 7: "we can view a test as an element of
`Δ(Δ(Θ))` subject to the Bayesian plausibility condition"): a probability measure `τ` on
posteriors whose average posterior is the prior, `∫ ψ(B) dτ(ψ) = G(B)` for every Borel `B`. -/
def IsTest (G : Measure ℝ) (τ : Measure Posterior) : Prop :=
  IsProbabilityMeasure τ ∧
    ∀ B : Set ℝ, MeasurableSet B → ∫ ψ, (ψ : Measure ℝ).real B ∂τ = G.real B

/-- The realizable signals (posteriors) of a test: the support of `τ` in the weak topology,
i.e. the posteriors every neighbourhood of which has positive probability. -/
def realizable (τ : Measure Posterior) : Set Posterior := τ.support

/-- A binary test (Theorem 1 and footnote 17, pp. 10-11): at most two realizable signals; the
uninformative one-signal test counts. -/
def IsBinary (τ : Measure Posterior) : Prop := (realizable τ).encard ≤ 2

/-- The conditional prior `G(· | A)`, as a posterior. For a `G`-null set `A` the conditional is
undefined; the value is then the point mass `δ₀` (it is only ever used with weight `G(A) = 0`). -/
noncomputable def condPost (G : Measure ℝ) (A : Set ℝ) : Posterior :=
  if h : G A ≠ 0 ∧ G A ≠ ⊤ then ⟨G[|A], cond_isProbabilityMeasure_of_finite h.1 h.2⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- The deterministic binary test `t_{Θ₁}` with proposal states `Θ₁` (Theorem 2, p. 12): it sends
the proposal signal when `θ ∈ Θ₁` and the null signal when `θ ∈ Θ₀ := Θ \ Θ₁`. In the posterior
formulation it puts weight `G(Θ₁)` on the proposal posterior `G(· | Θ₁)` and weight `G(Θ₀)` on the
null posterior `G(· | Θ₀)`; a term of weight `0` vanishes. -/
noncomputable def detTest (G : Measure ℝ) (Θ₁ : Set ℝ) :
    Measure Posterior :=
  G Θ₁ • Measure.dirac (condPost G Θ₁) +
    G (stateSpace \ Θ₁) • Measure.dirac (condPost G (stateSpace \ Θ₁))

end UnanimousConsent


