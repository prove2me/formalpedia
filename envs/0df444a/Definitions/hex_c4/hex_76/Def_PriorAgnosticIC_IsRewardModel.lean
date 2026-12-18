-- Prove2me | Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
-- name    : PriorAgnosticIC_IsRewardModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:23.364172+00:00
-- url     : https://prove2.me/theorems/c476d3fa-1f83-5fd8-9cc4-9a0d473ff517
-- title:
--   Definition 3.1 — reward belief, reward laws with given means, and the agent's reward model
-- statement:
--   A reward belief $\mathcal P$ is a probability measure on sequences of mean vectors $\mu=(\mu_1,\dots,\mu_T)$ with every $\mu_t\in[0,1]^A$ (almost surely). A reward law with means $\mu$ is a family of probability laws $\nu_t$ on $[0,1]^A$ with mean vector $\mu_t$. An agent's reward model is a Markov kernel sending every $\mu\in([0,1]^A)^T$ to the law of the reward sequence, the product over rounds of reward laws with means $\mu_t$ (rewards independent across days, not necessarily identically distributed).
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Definition 3.1 and Section 3, p. 5 (PDF 5)

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace PriorAgnosticIC

/-- A **reward belief** `P` (Definition 3.1): a probability measure on sequences of mean vectors
`μ = (μ_0, …, μ_{T−1})`, `μ t a` = the mean reward of action `a` in round `t`, with every
`μ_t ∈ [0,1]^A` (almost surely).

arXiv:2602.20465v1, Definition 3.1, p. 5 (PDF 5). -/
def IsRewardBelief {A : Type*} [Fintype A] {T : ℕ} (P : Measure (Fin T → A → ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ ∀ᵐ μ ∂P, ∀ t a, μ t a ∈ Set.Icc (0 : ℝ) 1

/-- A **reward law with mean vectors `μ`**: for every round `t`, `ν t` is a probability law of the
reward vector `u_t ∈ [0,1]^A` whose mean is `μ_t` (any joint law across the actions of a round).

arXiv:2602.20465v1, Section 3, p. 5 (PDF 5): "the reward for playing action a on day t is drawn
independently (but not necessarily identically) each day t from a distribution with mean µ_{t,a}". -/
def IsRewardLaw {A : Type*} [Fintype A] {T : ℕ} (μ : Fin T → A → ℝ)
    (ν : Fin T → ProbabilityMeasure (A → ℝ)) : Prop :=
  (∀ t, ∀ᵐ x ∂(ν t : Measure (A → ℝ)), ∀ a, x a ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ t a, ∫ x, x a ∂(ν t : Measure (A → ℝ)) = μ t a

/-- An agent's **reward model**: a Markov kernel sending a mean sequence `μ ∈ ([0,1]^A)^T` to the
law of the reward sequence `(u_0, …, u_{T−1})`, which is a product (rewards independent across
rounds) of reward laws with means `μ_t`.

arXiv:2602.20465v1, Section 3 and Definition 3.1, p. 5 (PDF 5).

**Formalization Note.** The paper fixes only the means; the kernel may be any choice of laws with
those means, measurable in `μ` (so that expectations over `μ ∼ P` are defined). -/
def IsRewardModel {A : Type*} [Fintype A] {T : ℕ}
    (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ)) : Prop :=
  IsMarkovKernel κ ∧
    ∀ μ : Fin T → A → ℝ, (∀ t a, μ t a ∈ Set.Icc (0 : ℝ) 1) →
      ∃ ν : Fin T → ProbabilityMeasure (A → ℝ), IsRewardLaw μ ν ∧
        κ μ = Measure.pi (fun t => (ν t : Measure (A → ℝ)))

end PriorAgnosticIC


