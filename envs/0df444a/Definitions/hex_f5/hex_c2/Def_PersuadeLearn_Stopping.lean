-- Prove2me | Definitions.hex_f5.hex_c2.Def_PersuadeLearn_Stopping
-- name    : PersuadeLearn_Stopping
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:13.271983+00:00
-- url     : https://prove2.me/theorems/f5c22183-78d2-536f-a979-0333c9fc8a49
-- title:
--   Randomized stopping rules, problem (2), and the mass-elimination formulation (§2.1, Lemma 1)
-- statement:
--   A randomized stopping rule is a family of measurable maps $\tau_t(x_1,\dots,x_t)\in[0,1]$ with $P(\tau=t\mid\tau\ge t,X_1,\dots,X_t)=\tau_t$ (history dependent); in Lean $\tau_t$ is a measurable function of the path depending only on $X_1,\dots,X_t$. The continuation measure $\mu_t=P_{X_t}[\cdot\mid\tau\ge t]P[\tau\ge t]$ and the stopped measure $\nu_t=P_{X_t}[\cdot\mid\tau=t]P[\tau=t]$ are the laws of $X_t$ on $\{\tau\ge t\}$ and $\{\tau=t\}$. $\mathcal T$ is the set of rules with $E[X_t;\tau=t]\ge l\,P(\tau=t)$ for all $t$ (constraint (1), read multiplicatively). The utility is $\sum_{t=1}^T P[\tau=t]w_t$, $V^*$ its supremum over $\mathcal T$, and an optimal rule is one in $\mathcal T$ attaining it. The mass-elimination formulation: sequences with $\mu_1$ given, $\nu_t\le\mu_t$, $\int x\,d\nu_t\ge l|\nu_t|$, $\mu_{t+1}=\sigma_t\circ(\mu_t-\nu_t)$; objective $\sum_t|\nu_t|w_t$; its supremum from a positive finite $\mu_1$ is $v_T(\mu_1)$.
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 2.1, pp. 6–7, and Lemma 1, p. 9 (PDF 6–7, 9)

import Mathlib
import Definitions.hex_64.hex_23.Def_PersuadeLearn_Model

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- A randomized stopping rule (arXiv:2407.13964v1, Section 2.1, pp. 6–7 (PDF 6–7)): measurable
maps `τ_t : [0, 1]^t → [0, 1]`, `t = 1, …, T`, with
`P(τ = t | τ ≥ t, X_1 = x_1, …, X_t = x_t) = τ_t(x_1, …, x_t)`.

**Formalization Note.** `τ t` is a function on paths `ω = (X_1, X_2, …)` that is measurable,
takes values in `[0, 1]`, and depends only on the first `t` coordinates `X_1, …, X_t`; this is
exactly a measurable function of `(x_1, …, x_t)`. History dependence is allowed. -/
def IsStoppingRule (T : ℕ∞) (τ : ℕ → (ℕ → Belief) → ℝ) : Prop :=
  ∀ t, InHorizon T t →
    Measurable (τ t) ∧ (∀ ω, 0 ≤ τ t ω ∧ τ t ω ≤ 1) ∧
    ∀ ω ω' : ℕ → Belief, (∀ i < t, ω i = ω' i) → τ t ω = τ t ω'

/-- `P(τ ≥ t | X_1, …, X_{t−1}) = ∏_{s=1}^{t−1} (1 − τ_s)` along a path. -/
def survival (τ : ℕ → (ℕ → Belief) → ℝ) (t : ℕ) (ω : ℕ → Belief) : ℝ :=
  ∏ s ∈ Finset.Ico 1 t, (1 - τ s ω)

/-- The continuation measure `μ_t = P_{X_t}[· | τ ≥ t] P[τ ≥ t]`, the law of `X_t` on the event
`{τ ≥ t}` (arXiv:2407.13964v1, proof of Lemma 1, p. 31 (PDF 31)). -/
noncomputable def contLaw (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (τ : ℕ → (ℕ → Belief) → ℝ) (t : ℕ) : Measure Belief :=
  ((pathLaw μ₁ σ).withDensity (fun ω => ENNReal.ofReal (survival τ t ω))).map (X t)

/-- The stopped measure `ν_t = P_{X_t}[· | τ = t] P[τ = t]`, the law of `X_t` on the event
`{τ = t}` (arXiv:2407.13964v1, proof of Lemma 1, p. 31 (PDF 31)). Its mass is `P(τ = t)` and
its first moment is `E[X_t ; τ = t]`. -/
noncomputable def stopLaw (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (τ : ℕ → (ℕ → Belief) → ℝ) (t : ℕ) : Measure Belief :=
  ((pathLaw μ₁ σ).withDensity
    (fun ω => ENNReal.ofReal (survival τ t ω * τ t ω))).map (X t)

/-- The set `𝒯` of the paper (arXiv:2407.13964v1, p. 7 (PDF 7)): randomized stopping rules
satisfying the incentive constraint (1) `E[X_t | τ = t] ≥ l` for all `t = 1, …, T`.

**Formalization Note.** (1) is read multiplicatively, `E[X_t ; τ = t] ≥ l P(τ = t)`, so a period
with `P(τ = t) = 0` satisfies it (the conditional expectation is undefined there). -/
def IsFeasibleRule (l : ℝ) (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (τ : ℕ → (ℕ → Belief) → ℝ) : Prop :=
  IsStoppingRule T τ ∧ ∀ t, InHorizon T t → IsIC l (stopLaw μ₁ σ τ t)

/-- The sender's utility `∑_{t=1}^T P[τ = t] w_t` of a stopping rule (arXiv:2407.13964v1,
equation (2), p. 7 (PDF 7)).

**Formalization Note.** For `T = ∞` the series has nonnegative terms bounded by `w_1 P(τ < ∞)`
under admissible weights, so the `tsum` is the series' value. -/
noncomputable def ruleValue (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (w : ℕ → ℝ) (τ : ℕ → (ℕ → Belief) → ℝ) : ℝ :=
  ∑' t : ℕ, if InHorizon T t then w t * mass (stopLaw μ₁ σ τ t) else 0

/-- `V* = sup_{τ ∈ 𝒯} ∑_{t=1}^T P[τ = t] w_t`, the value of the sender's problem (2)
(arXiv:2407.13964v1, p. 7 (PDF 7)).

**Formalization Note.** The set is nonempty (never stopping is feasible) and bounded by `w_1`
under admissible weights, so the real `sSup` is the supremum. -/
noncomputable def senderValue (l : ℝ) (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (w : ℕ → ℝ) : ℝ :=
  sSup {v | ∃ τ, IsFeasibleRule l μ₁ σ T τ ∧ ruleValue μ₁ σ T w τ = v}

/-- An optimal stopping rule for the sender: a rule in `𝒯` attaining `V*`, i.e. whose utility is
at least that of every rule in `𝒯` (arXiv:2407.13964v1, p. 7 and Theorem 1, p. 14 (PDF 7, 14)).
Attainment is part of optimality, also for `T = ∞`. -/
def IsOptimalRule (l : ℝ) (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (w : ℕ → ℝ) (τ : ℕ → (ℕ → Belief) → ℝ) : Prop :=
  IsFeasibleRule l μ₁ σ T τ ∧
    ∀ τ', IsFeasibleRule l μ₁ σ T τ' → ruleValue μ₁ σ T w τ' ≤ ruleValue μ₁ σ T w τ

/-- The constraints of the mass-elimination reformulation (arXiv:2407.13964v1, Lemma 1, p. 9
(PDF 9)): positive measures with `μ_1` the initial measure, `ν_t ≤ μ_t` (setwise),
`ν̄_t ≥ l`, and `μ_{t+1} = σ_t ∘ (μ_t − ν_t)` for `t = 1, …, T − 1`.

**Formalization Note.** `ν̄_t ≥ l` is read multiplicatively (`IsIC`), so `ν_t = 0` is allowed.
The initial measure may be any positive finite measure; for a probability measure this is the
problem of Lemma 1, and for a general positive measure it defines the value `v_T(μ)` used in
Section 4 (p. 28). For `ν ≤ μ` finite, `μ − ν` is the setwise difference. -/
def IsFeasibleSeq (l : ℝ) (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief) (T : ℕ∞)
    (μ ν : ℕ → Measure Belief) : Prop :=
  μ 1 = μ₁ ∧ (∀ t, InHorizon T t → ν t ≤ μ t ∧ IsIC l (ν t)) ∧
    ∀ t, 1 ≤ t → ((t + 1 : ℕ) : ℕ∞) ≤ T → μ (t + 1) = (μ t - ν t).bind (σ t)

/-- The objective `∑_{t=1}^T |ν_t| w_t` of the mass-elimination reformulation
(arXiv:2407.13964v1, Lemma 1, p. 9 (PDF 9)). -/
noncomputable def seqValue (T : ℕ∞) (w : ℕ → ℝ) (ν : ℕ → Measure Belief) : ℝ :=
  ∑' t : ℕ, if InHorizon T t then w t * mass (ν t) else 0

/-- The optimal value of the mass-elimination problem started from the positive finite measure
`μ₁` (arXiv:2407.13964v1, Lemma 1, p. 9; the value `v_T(μ)` of the proof of Theorem 2, p. 28
(PDF 9, 28)).

**Formalization Note.** The set is nonempty (`ν ≡ 0`) and bounded by `w_1 |μ₁|` under admissible
weights (the eliminated masses sum to at most `|μ₁|`), so the real `sSup` is the supremum. -/
noncomputable def measValue (l : ℝ) (σ : ℕ → Kernel Belief Belief) (T : ℕ∞) (w : ℕ → ℝ)
    (μ₁ : Measure Belief) : ℝ :=
  sSup {v | ∃ μ ν, IsFeasibleSeq l μ₁ σ T μ ν ∧ seqValue T w ν = v}

end PersuadeLearn


