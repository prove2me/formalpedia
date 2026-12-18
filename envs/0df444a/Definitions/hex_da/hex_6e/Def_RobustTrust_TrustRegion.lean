-- Prove2me | Definitions.hex_da.hex_6e.Def_RobustTrust_TrustRegion
-- name    : RobustTrust_TrustRegion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:16.704035+00:00
-- url     : https://prove2.me/theorems/da6e163d-642b-5fb9-83d8-ce26091c57b4
-- title:
--   Vis(T, m), trust region strategies (Definition 1), equivalent strategies, non-hollow sets, the regret d_σ (4) and the Bregman distance D_U (5)
-- statement:
--   $\mathrm{Vis}(T,m)$ is the set of $p\in T$ with $(1-\lambda)m+\lambda p\notin T$ for all $\lambda\in[0,1)$. A strategy $\sigma$ is a *trust region strategy* with trust region $T$ (nonempty, compact) and projection $P:\Delta(\Omega)\to T$ if $\hat\sigma(m)$ is Bayes-optimal for $m$ when $m\in T$, and for $P(m)\in\mathrm{Vis}(T,m)$ when $m\notin T$, at every message. Two strategies are *equivalent* if, with some adversarial strategy against each, they induce the same joint law of (state, type, message, action). A set is *non-hollow* if it contains every $x$ such that every line within the simplex through $x$ (direction $d\ne0$, $\sum d=0$) meets it on both sides of $x$. $d_\sigma(m,\mu)=U(m)-\sup_{\hat\sigma\in BR(\mu)\cap\mathrm{Im}(\sigma)}U(\hat\sigma,m)$. $\nabla U(\mu)$ is the Bayes-optimal payoff profile at $\mu$ (unique under regularity, also at boundary beliefs) and $D_U(m,\mu)=U(m)-U(\mu)-\nabla U(\mu)\cdot(m-\mu)$.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Definition 1, p. 13 (PDF 14); Section 3.1 and footnote 13, p. 12 (PDF 13); Section 3.2, pp. 13, 15 (PDF 14, 16); Section 3.3, eqs. (4)–(5) and footnote 16, pp. 16–17 (PDF 17–18)

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model

open MeasureTheory ProbabilityTheory

namespace RobustTrust

variable {Ω : Type} [Fintype Ω]

/-- `Vis(T, m)`, the part of the boundary of `T` visible from `m` (arXiv:2602.09490v3,
Section 3.1, p. 12 and footnote 13 (PDF 13)): the points `p ∈ T` such that
`(1 − λ) m + λ p ∉ T` for every `λ ∈ [0, 1)`. -/
def visible (T : Set (Belief Ω)) (m : Belief Ω) : Set (Belief Ω) :=
  {p | p ∈ T ∧ ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ q ∈ T, q.1 ≠ (1 - t) • m.1 + t • p.1}

/-- Trust region strategy (arXiv:2602.09490v3, Definition 1, p. 13 (PDF 14)): `σ` is a TRS with
trust region `T` and projection `P` if `T ⊆ ∆(Ω)` is nonempty and compact, `P : ∆(Ω) → T`,
(1) for `m ∈ T`, `σ̂(m)` is Bayes-optimal for `m`, and (2) for `m ∉ T`, `σ̂(m)` is Bayes-optimal
for `P(m)`, where `P(m) ∈ Vis(T, m)`.

**Formalization Note.** Both clauses are required at every message `m ∈ ∆(Ω)` (the proof of
Theorem 1 constructs them at every message); `P` is an arbitrary function, as in the definition
(measurability of `P` is a property of the paper's construction, footnote 31, not part of
Definition 1). -/
def IsTRS (D : DecisionProblem Ω) (σ : AgentStrat D) (T : Set (Belief Ω))
    (P : Belief Ω → Belief Ω) : Prop :=
  T.Nonempty ∧ IsCompact T ∧ (∀ m, P m ∈ T) ∧
    (∀ m ∈ T, IsBayesOptimal D m (privAt D σ m)) ∧
    ∀ m ∉ T, P m ∈ visible T m ∧ IsBayesOptimal D (P m) (privAt D σ m)

/-- The probability that the state is `ω` and that (type, message, action) lies in `S`, when the
agent uses `σ` and the misaligned adviser uses `β` (arXiv:2602.09490v3, Section 3.2, p. 13
(PDF 14)): the adviser's posterior is `s ∼ τ`, the state is `ω` with probability `s(ω)`, the
message is `s` with probability `α` and `m ∼ β(· | s)` otherwise, the type is `θ ∼ f(· | ω)` and
the action is `a ∼ σ(· | m, θ)`. -/
noncomputable def outcomeProb (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (α : ℝ)
    (β : ReportStrat Ω) (σ : AgentStrat D) (ω : Ω) (S : Set (D.Θ × Belief Ω × D.A)) : ℝ :=
  ∫ s, s.1 ω * (α * ∫ θ, ∫ a, S.indicator (fun _ => (1 : ℝ)) (θ, s, a) ∂(σ.1 (s, θ)) ∂(D.f ω) +
    (1 - α) * ∫ m, ∫ θ, ∫ a, S.indicator (fun _ => (1 : ℝ)) (θ, m, a) ∂(σ.1 (m, θ)) ∂(D.f ω)
      ∂(β.1 s)) ∂τ

/-- Equivalent strategies (arXiv:2602.09490v3, Section 3.2, p. 13 (PDF 14)): "two strategies of
the agent [are] equivalent if, together with some corresponding adviser's adversarial
strategies, they induce the same joint distribution over states, types, messages, and actions."

**Formalization Note.** `β` is adversarial against `σ`, `β'` against `σ'` (the literal
quantifier: each strategy with its own adversarial strategy). Equality of the joint distribution
on `Ω × Θ × ∆(Ω) × A` is equality of `outcomeProb` on every `{ω} × S` with `S` measurable; since
`Ω` is finite and discrete this is equality of the joint laws. -/
def Equivalent (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (α : ℝ) (σ σ' : AgentStrat D) :
    Prop :=
  ∃ β β' : ReportStrat Ω, IsAdversarial D τ α σ β ∧ IsAdversarial D τ α σ' β' ∧
    ∀ (ω : Ω) (S : Set (D.Θ × Belief Ω × D.A)), MeasurableSet S →
      outcomeProb D τ α β σ ω S = outcomeProb D τ α β' σ' ω S

/-- Non-hollow set (arXiv:2602.09490v3, Section 3.2, p. 15 (PDF 16)): `A ⊆ ∆(Ω)` contains every
point `x` such that every line within the simplex through `x` intersects `A` on both sides of
`x`.

**Formalization Note.** A line within the simplex through `x` has a nonzero direction `d` with
`∑_ω d(ω) = 0`; it meets `A` on both sides of `x` when `x + t d ∈ A` and `x − t' d ∈ A` for some
`t, t' > 0`. -/
def IsNonHollow (A : Set (Belief Ω)) : Prop :=
  ∀ x : Belief Ω,
    (∀ d : Ω → ℝ, d ≠ 0 → ∑ ω, d ω = 0 →
      (∃ t : ℝ, 0 < t ∧ ∃ q ∈ A, q.1 = x.1 + t • d) ∧
        (∃ t : ℝ, 0 < t ∧ ∃ q ∈ A, q.1 = x.1 - t • d)) → x ∈ A

/-- `Im(σ)`, the set of private strategies used by `σ` (arXiv:2602.09490v3, Section 3.3, p. 16
(PDF 17)). -/
def usedStrats (D : DecisionProblem Ω) (σ : AgentStrat D) : Set (PrivStrat D) :=
  Set.range (privAt D σ)

/-- The regret `d_σ(m, μ) = U(m) − sup_{σ̂ ∈ BR(μ) ∩ Im(σ)} U(σ̂, m)` (arXiv:2602.09490v3,
equation (4), p. 16 (PDF 17)), defined for `μ ∈ T` and `m ∈ ∆(Ω)`.

**Formalization Note.** A real supremum. For a TRS `σ` with trust region `T` and `μ ∈ T`, the set
`BR(μ) ∩ Im(σ)` contains `σ̂(μ)` (Definition 1, clause 1), and the values are bounded by `U(m)`,
so the supremum is the true one wherever the paper uses `d_σ`; it is only applied to `μ ∈ T`. -/
noncomputable def regret (D : DecisionProblem Ω) (σ : AgentStrat D) (m μ : Belief Ω) : ℝ :=
  indirectU D m -
    sSup ((fun s : PrivStrat D => privPayoff D s m) ''
      {s | s ∈ usedStrats D σ ∧ IsBayesOptimal D μ s})

/-- The Bayes-optimal payoff profile at `μ`, written `∇U(μ)` in arXiv:2602.09490v3, Section 3.3,
p. 17 and footnote 16 (PDF 18): in a regular problem the state-contingent payoff profile of a
Bayes-optimal private strategy, which is unique, and which the paper uses also at boundary
beliefs.

**Formalization Note.** Defined as the profile of a chosen Bayes-optimal private strategy at `μ`
(one exists since `W` is compact); under regularity (i) every choice gives the same profile, so
this is the paper's `∇U(μ)`. The `else` branch (no Bayes-optimal strategy) never occurs for an
admissible problem. -/
noncomputable def bayesProfile (D : DecisionProblem Ω) (μ : Belief Ω) : Ω → ℝ :=
  by classical exact
    if h : ∃ s : PrivStrat D, IsBayesOptimal D μ s then payoffProfile D h.choose else 0

/-- The Bregman distance `D_U(m, μ) = U(m) − U(μ) − ∇U(μ) · (m − μ)` associated with the indirect
utility (arXiv:2602.09490v3, equation (5), p. 17 (PDF 18)), with `∇U(μ)` the Bayes-optimal
payoff profile at `μ` (`bayesProfile`), also at boundary beliefs (footnote 16). -/
noncomputable def bregman (D : DecisionProblem Ω) (m μ : Belief Ω) : ℝ :=
  indirectU D m - indirectU D μ - dot (bayesProfile D μ) (m.1 - μ.1)

end RobustTrust


