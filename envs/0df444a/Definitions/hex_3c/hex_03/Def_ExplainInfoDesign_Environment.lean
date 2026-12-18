-- Prove2me | Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment
-- name    : ExplainInfoDesign_Environment
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:22.415506+00:00
-- url     : https://prove2.me/theorems/3c03b1af-e1ac-5237-aaae-df6541cc6a66
-- title:
--   The information design environment: K-signaling schemes, posterior means, expected utility, priors and interim utilities (Section 2)
-- statement:
--   **Environment** (Section 2, pp. 6-8; Section 4, p. 14). States lie in a real vector space $E$ ($\mathbb R$ for $m=1$, $\mathbb R^m$ in Section 4).
--
--   * A **$K$-signaling scheme** is an information policy with at most $K$ signals: measurable functions $\pi(s\mid\theta)\ge 0$, $s\in\{0,\dots,K-1\}$, with $\sum_s\pi(s\mid\theta)=1$ for every state $\theta$.
--   * For a prior $F$: the probability of signal $s$ is $\Pr(s)=\int\pi(s\mid\theta)\,dF(\theta)$; its **posterior mean** is $\mu_{\pi,s}=\int\theta\,\pi(s\mid\theta)\,dF(\theta)/\Pr(s)$; the designer's **expected utility** is $U(\pi)=\int\mathbb E_{s\sim\pi(\cdot\mid\theta)}[u(\mu_{\pi,s})]\,dF(\theta)=\sum_s\Pr(s)\,u(\mu_{\pi,s})$.
--   * $F$ is a **prior on $\Theta$** if it is a probability measure with $F(\Theta^c)=0$; a **continuous prior** on $\Theta$ is in addition absolutely continuous with respect to Lebesgue measure and has full support on $\Theta$ (every open set meeting $\Theta$ has positive probability).
--   * An **interim utility** on $\Theta$ is upper semicontinuous on $\Theta$ with values in $[0,1]$; it is **binary-valued** if $u(x)\in\{0,1\}$ on $\Theta$.
--   * The state spaces $[0,1]$ and $[0,1]^m$, the uniform prior $\mathrm{Uniform}[0,1]$ and the uniform prior on $[0,1]^m$ (Lebesgue measure restricted to the unit cube).
--
--   **Formalization Note.** The signal space is $\{0,\dots,K-1\}$: any finite signal space with $|S|\le K$ embeds into it, unused signals having probability $0$. A signal of probability $0$ gets the posterior mean $0$ (Lean's $0^{-1}=0$); it enters $U$ with weight $0$. Utilities and policies are functions on the ambient space; only their values on the state space matter.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Section 2, pp. 6-8 (PDF 7-9); Section 4, p. 14 (PDF 15)

import Mathlib

open MeasureTheory Set

namespace ExplainInfoDesign

/-- A `K`-signaling scheme (Chen, Lin, Tang and Tucker-Foltz, *Explainable Information Design*,
arXiv:2508.14196v4, Section 2, pp. 7-8): an information policy `π(· | θ) ∈ Δ(S)` with a signal
space of at most `K` signals. The signal space is `Fin K` (any finite `S` with `|S| ≤ K` embeds into
it; unused signals are sent with probability `0`), and `sig s θ = π(s | θ)` is a measurable
function of the state.

**Formalization Note.** The policy is defined on the whole ambient space `E`; only its values on
the support of the prior enter any quantity. -/
structure Scheme (E : Type*) [MeasurableSpace E] (K : ℕ) where
  /-- `sig s θ = π(s | θ)`, the probability of sending signal `s` at state `θ` -/
  sig : Fin K → E → ℝ
  measurable_sig : ∀ s, Measurable (sig s)
  sig_nonneg : ∀ s θ, 0 ≤ sig s θ
  sum_sig : ∀ θ, ∑ s, sig s θ = 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- The unconditional probability `∫ π(s | θ) dF(θ)` with which signal `s` is sent (p. 15). -/
noncomputable def sigProb (F : Measure E) {K : ℕ} (π : Scheme E K) (s : Fin K) : ℝ :=
  ∫ θ, π.sig s θ ∂F

/-- The posterior mean `μ_{π,s} = ∫ θ π(s | θ) dF(θ) / ∫ π(s | θ) dF(θ)` of signal `s` (p. 7).

**Formalization Note.** For a signal of probability `0` Lean's `0⁻¹ = 0` gives the value `0`;
such a signal is multiplied by its probability `0` in `expUtil` and never matters. -/
noncomputable def postMean (F : Measure E) {K : ℕ} (π : Scheme E K) (s : Fin K) : E :=
  (sigProb F π s)⁻¹ • ∫ θ, π.sig s θ • θ ∂F

/-- The designer's expected utility `U(π) = ∫ E_{s ∼ π(·|θ)}[u(μ_{π,s})] dF(θ)
= Σ_s Pr(s) · u(μ_{π,s})` (p. 7). -/
noncomputable def expUtil (F : Measure E) (u : E → ℝ) {K : ℕ} (π : Scheme E K) : ℝ :=
  ∑ s, sigProb F π s * u (postMean F π s)

/-- `F` is a prior on the state space `Θ`: a probability measure giving full mass to `Θ`
(Section 2, p. 6; Section 4, p. 14). -/
structure IsPrior (Θ : Set E) (F : Measure E) : Prop where
  isProbability : IsProbabilityMeasure F
  null_compl : F Θᶜ = 0

/-- `F` has full support on `Θ`: every open set meeting `Θ` has positive prior probability. -/
def IsFullSupport (Θ : Set E) (F : Measure E) : Prop :=
  ∀ U : Set E, IsOpen U → (U ∩ Θ).Nonempty → 0 < F U

/-- A continuous prior on `Θ` (Section 2, p. 6: "an absolutely continuous prior probability
distribution F with full support on [0, 1]"; Section 4: the same on `[0,1]^m`): a prior on `Θ`,
absolutely continuous with respect to Lebesgue measure `volume`, with full support on `Θ`. -/
def IsContinuousPrior (Θ : Set E) (F : Measure E) : Prop :=
  IsPrior Θ F ∧ F ≪ volume ∧ IsFullSupport Θ F

/-- An interim utility on the state space `Θ` (p. 7 and footnote 2): `u` is upper
semicontinuous on `Θ` and takes values in `[0, 1]` there.

**Formalization Note.** `u` is a function on the ambient space; posterior means of signals of
positive probability lie in `Θ` (a closed convex set in every use), so only `u` on `Θ` matters. -/
structure IsUtility (Θ : Set E) (u : E → ℝ) : Prop where
  usc : UpperSemicontinuousOn u Θ
  mem_Icc : ∀ x ∈ Θ, u x ∈ Icc (0 : ℝ) 1

/-- A binary-valued interim utility: `u(x) ∈ {0, 1}` for every state `x ∈ Θ` (Proposition 3.2,
p. 12; Theorem 4.3, p. 22). -/
def IsBinary (Θ : Set E) (u : E → ℝ) : Prop :=
  ∀ x ∈ Θ, u x = 0 ∨ u x = 1

/-- The single-dimensional state space `[0, 1]` (Section 2). -/
def stateInterval : Set ℝ := Icc 0 1

/-- The uniform prior `Uniform[0, 1]` (Section 3.2, p. 12). -/
noncomputable def unifUnit : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- The state space `[0, 1]^m ⊆ ℝ^m` of Section 4 (p. 14). -/
def cube (m : ℕ) : Set (Fin m → ℝ) := Icc 0 1

/-- The uniform prior over `[0, 1]^m` (Section 4.2, p. 22): Lebesgue measure restricted to the
unit cube, which has volume `1`. -/
noncomputable def unifCube (m : ℕ) : Measure (Fin m → ℝ) := volume.restrict (cube m)

end ExplainInfoDesign


