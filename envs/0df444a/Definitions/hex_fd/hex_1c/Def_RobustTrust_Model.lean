-- Prove2me | Definitions.hex_fd.hex_1c.Def_RobustTrust_Model
-- name    : RobustTrust_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:04.900018+00:00
-- url     : https://prove2.me/theorems/fd1c8e4d-d048-535b-9e81-883c2ff407cc
-- title:
--   The robust-advice model: beliefs, decision problem, strategies, payoffs V(β, σ), V(σ), V*, Bayes-optimality, U(μ), W, regularity (§2, §3.1)
-- statement:
--   Beliefs are points of the simplex $\Delta(\Omega)$ over a finite state space. A *decision problem* consists of compact metric type and action spaces $\Theta$, $A$ (Borel σ-algebras), a signal function $f:\Omega\to\Delta(\Theta)$ and a payoff $u(a,\omega,\theta)$; it is *admissible* when $A\neq\emptyset$, each $f(\cdot\mid\omega)$ is a probability measure, $u$ is jointly measurable, continuous in $a$, and $\int_\Theta\sup_a|u(a,\omega,\theta)|\,f(d\theta\mid\omega)<\infty$. The adviser's information is a full-support prior $\mu_0$ and the distribution $\tau\in\Delta(\Delta(\Omega))$ of his posteriors with barycenter $\mu_0$; $M=\operatorname{supp}\tau$.
--   A private strategy is a Markov kernel $\hat\sigma:\Theta\to\Delta(A)$ with payoff profile $w(\hat\sigma)(\omega)=\int\int u\,d\hat\sigma\,df(\cdot\mid\omega)$ and payoff $U(\hat\sigma,\mu)=\mu\cdot w(\hat\sigma)$; an agent strategy is a Markov kernel $\sigma:\Delta(\Omega)\times\Theta\to\Delta(A)$ (defined at every message), with $\hat\sigma(m)=\sigma(m,\cdot)$; a reporting strategy is a Markov kernel $\beta:\Delta(\Omega)\to\Delta(\Delta(\Omega))$. $V(\beta,\sigma)=\alpha\int s\cdot w(\hat\sigma(s))\,\tau(ds)+(1-\alpha)\int\int s\cdot w(\hat\sigma(m))\,\beta(dm\mid s)\,\tau(ds)$, $V(\sigma)=\inf_\beta V(\beta,\sigma)$, $V^*=\sup_\sigma V(\sigma)$; $\beta$ is adversarial against $\sigma$ if it attains the infimum, $\sigma$ is optimal if it attains $V^*$. $\hat\sigma$ is Bayes-optimal for $\mu$ if it maximizes $U(\cdot,\mu)$; $U(\mu)=\sup_{\hat\sigma}U(\hat\sigma,\mu)$; $W=\{w(\hat\sigma)\}$. The problem is regular if (i) at every prior all Bayes-optimal private strategies have the same payoff profile and (ii) no private strategy is Bayes-optimal at two distinct interior priors.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 2, pp. 9–11 (PDF 10–12) incl. footnotes 6, 7, 10; Section 3.1, p. 12 (PDF 13); Section 3.3, p. 16 (PDF 17); Appendix A.1, p. 43 (PDF 44)

import Mathlib

open MeasureTheory ProbabilityTheory

namespace RobustTrust

/-- Beliefs about the finite state `Ω`: the probability simplex `∆(Ω)` (Dworczak and Smolin,
*Robust Trust*, arXiv:2602.09490v3, Section 2, p. 9 (PDF 10)). A belief `μ` is a point of
Mathlib's `stdSimplex ℝ Ω`; `μ.1 ω` is the probability of `ω`. The adviser's signal is identified
with the posterior it induces, so signals, messages, interim beliefs and agent types of
Appendix B.1 all live here. It carries the subspace topology and Borel σ-algebra of `Ω → ℝ`. -/
abbrev Belief (Ω : Type) [Fintype Ω] : Type := ↥(stdSimplex ℝ Ω)

/-- The dot product `p · w = ∑_ω p(ω) w(ω)` on `ℝ^Ω` (arXiv:2602.09490v3, Section 3.3, p. 17
(PDF 18)): an agent with belief `p` who uses a private strategy with state-contingent payoff
profile `w` gets `p · w` (Appendix A.1, p. 43 (PDF 44)). -/
def dot {Ω : Type} [Fintype Ω] (p w : Ω → ℝ) : ℝ := ∑ ω, p ω * w ω

/-- The agent's standalone decision problem (arXiv:2602.09490v3, Section 2, p. 9 (PDF 10)):
a type space `Θ` and an action space `A`, both compact metric spaces with their Borel
σ-algebras, a signal function `f : Ω → ∆(Θ)` (the distribution of the agent's private type in
each state) and an ex-post payoff `u(a, ω, θ)`. The standing assumptions on `f` and `u` are the
separate predicate `DecisionProblem.IsAdmissible`. -/
structure DecisionProblem (Ω : Type) where
  /-- the agent's type space -/
  Θ : Type
  /-- the agent's action space -/
  A : Type
  [metricΘ : MetricSpace Θ]
  [compactΘ : CompactSpace Θ]
  [measΘ : MeasurableSpace Θ]
  [borelΘ : BorelSpace Θ]
  [metricA : MetricSpace A]
  [compactA : CompactSpace A]
  [measA : MeasurableSpace A]
  [borelA : BorelSpace A]
  /-- the signal function `f(· | ω)` -/
  f : Ω → Measure Θ
  /-- the ex-post payoff `u(a, ω, θ)` -/
  u : A → Ω → Θ → ℝ

attribute [instance] DecisionProblem.metricΘ DecisionProblem.compactΘ DecisionProblem.measΘ
  DecisionProblem.borelΘ DecisionProblem.metricA DecisionProblem.compactA DecisionProblem.measA
  DecisionProblem.borelA

variable {Ω : Type} [Fintype Ω]

/-- The standing assumptions on the decision problem (arXiv:2602.09490v3, Section 2, p. 9 and
footnotes 6–7 (PDF 10)): the action space is nonempty (the agent chooses an action), each
`f(· | ω)` is a probability measure, `u` is jointly measurable in `(a, θ)` for each state,
continuous in `a`, and uniformly integrably bounded:
`∫_Θ sup_{a ∈ A} |u(a, ω, θ)| f(dθ | ω) < ∞` for every `ω`.

**Formalization Note.** `u` is NOT assumed bounded and `Θ`, `A` are NOT assumed finite. The
envelope `θ ↦ ⨆ a, |u(a, ω, θ)|` is a genuine supremum (finite, since `a ↦ u(a, ω, θ)` is
continuous on the compact `A`); `Integrable` includes its almost-everywhere measurability, which
footnote 6 requires of every function. -/
def DecisionProblem.IsAdmissible (D : DecisionProblem Ω) : Prop :=
  Nonempty D.A ∧ (∀ ω, IsProbabilityMeasure (D.f ω)) ∧
    (∀ ω, Measurable (fun p : D.A × D.Θ => D.u p.1 ω p.2)) ∧
    (∀ ω θ, Continuous (fun a => D.u a ω θ)) ∧
    (∀ ω, Integrable (fun θ => ⨆ a, |D.u a ω θ|) (D.f ω))

/-- The adviser's information (arXiv:2602.09490v3, Section 2, p. 9 (PDF 10)): a full-support
prior `μ₀` and the distribution `τ ∈ ∆(∆(Ω))` of the adviser's posteriors, which is
Bayes-plausible (its barycenter is `μ₀`).

**Formalization Note.** The paper starts from a signal function `π : Ω → ∆(S)` and identifies
each signal with the posterior it induces. The joint law of the state and the adviser's posterior
is then `P(ω, ds) = s(ω) τ(ds)` (equivalently `μ₀(ω) π(ds | ω)`), so `(μ₀, τ)` with
Bayes-plausibility describes exactly the same adviser information. -/
def IsAdviserInfo (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) : Prop :=
  IsProbabilityMeasure τ ∧ (∀ ω, 0 < μ₀.1 ω) ∧ ∀ ω, ∫ s, s.1 ω ∂τ = μ₀.1 ω

/-- The support `M = supp(τ)` of the adviser's posteriors (arXiv:2602.09490v3, Section 2, p. 9
(PDF 10)): Mathlib's closed support of a measure. -/
def adviserSupport (τ : Measure (Belief Ω)) : Set (Belief Ω) := τ.support

/-- A private strategy `σ̂ : Θ → ∆(A)` (arXiv:2602.09490v3, Section 3.1, p. 12 (PDF 13)):
a Markov kernel from types to actions (possibly randomized). -/
def PrivStrat (D : DecisionProblem Ω) : Type := {κ : Kernel D.Θ D.A // IsMarkovKernel κ}

/-- An agent strategy `σ : ∆(Ω) × Θ → ∆(A)` (arXiv:2602.09490v3, Section 2, p. 9 (PDF 10)):
a Markov kernel, jointly measurable in the message `m` and the type `θ`, defined at **every**
message `m ∈ ∆(Ω)` (not only at messages in `M`). The set of all of them is `Σ`. -/
def AgentStrat (D : DecisionProblem Ω) : Type :=
  {κ : Kernel (Belief Ω × D.Θ) D.A // IsMarkovKernel κ}

/-- A reporting strategy `β` of the misaligned adviser (arXiv:2602.09490v3, Section 2, p. 10
(PDF 11)): a Markov kernel from the adviser's belief to messages in `∆(Ω)`. The set of all of
them is `B`. The misaligned adviser may send **any** message in `∆(Ω)`.

**Formalization Note.** The paper's `β : M → ∆(∆(Ω))` is defined on `M`; here it is defined on
all of `∆(Ω)`. Only its values on `M` (indeed `τ`-almost everywhere) enter any payoff, and every
kernel on `M` extends to one on `∆(Ω)`, so the two sets give the same payoffs. -/
def ReportStrat (Ω : Type) [Fintype Ω] : Type :=
  {κ : Kernel (Belief Ω) (Belief Ω) // IsMarkovKernel κ}

/-- The state-contingent payoff profile of a private strategy (arXiv:2602.09490v3, Appendix A.1,
p. 43 (PDF 44)): `w(σ̂)(ω) = ∫_Θ ∫_A u(a, ω, θ) σ̂(da | θ) f(dθ | ω)`. An agent with interim
belief `μ` using `σ̂` gets `U(σ̂, μ) = μ · w(σ̂)` (equation (3), p. 12 (PDF 13), footnote 12). -/
noncomputable def payoffProfile (D : DecisionProblem Ω) (σ : PrivStrat D) : Ω → ℝ :=
  fun ω => ∫ θ, ∫ a, D.u a ω θ ∂(σ.1 θ) ∂(D.f ω)

/-- The expected payoff `U(σ̂, μ) = E_{ω∼μ, σ̂}[u(a, ω, θ)] = μ · w(σ̂)` of a private strategy at
the interim belief `μ` (arXiv:2602.09490v3, equation (3), p. 12 (PDF 13)). -/
noncomputable def privPayoff (D : DecisionProblem Ω) (σ : PrivStrat D) (μ : Belief Ω) : ℝ :=
  dot μ.1 (payoffProfile D σ)

/-- The private strategy `σ̂(m)` that an agent strategy prescribes after the message `m`
(arXiv:2602.09490v3, Section 3.1, p. 12 (PDF 13): `σ ∼ (σ̂(m))_{m ∈ ∆(Ω)}`). -/
noncomputable def privAt (D : DecisionProblem Ω) (σ : AgentStrat D) (m : Belief Ω) :
    PrivStrat D :=
  ⟨σ.1.comap (Prod.mk m) measurable_prodMk_left, by
    have := σ.2
    exact Kernel.IsMarkovKernel.comap _ _⟩

/-- The payoff mapping `g_σ(m) = w(σ̂(m))` of an agent strategy (arXiv:2602.09490v3, Lemma 2,
p. 43 (PDF 44)). -/
noncomputable def stratProfile (D : DecisionProblem Ω) (σ : AgentStrat D) (m : Belief Ω) :
    Ω → ℝ :=
  payoffProfile D (privAt D σ m)

/-- The agent's expected payoff `V(β, σ) = α E_{id,σ}[u] + (1 − α) E_{β,σ}[u]`
(arXiv:2602.09490v3, Section 2, p. 10 and footnote 10 (PDF 11)) when the adviser is aligned
(reports his posterior `s` truthfully) with probability `α` and otherwise uses `β`.

**Formalization Note.** Footnote 10 writes
`E_{β,σ}[u] = ∑_ω μ₀(ω) ∫_S ∫_{∆(Ω)} ∫_Θ ∫_A u(a, ω, θ) σ(da | m, θ) f(dθ | ω) β(dm | s) π(ds | ω)`.
With `μ₀(ω) π(ds | ω) = s(ω) τ(ds)` (posterior identification) this is
`∫ τ(ds) ∫ β(dm | s) s · w(σ̂(m))`, which is what is written here (the form of Appendix A.1,
p. 44 (PDF 45)). All integrands are bounded measurable functions under `IsAdmissible`
(`|w(σ̂)(ω)| ≤ ∫ sup_a |u| df(·|ω) < ∞`), so the Bochner integrals are the true expectations. -/
noncomputable def payoffV (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (α : ℝ)
    (β : ReportStrat Ω) (σ : AgentStrat D) : ℝ :=
  α * ∫ s, dot s.1 (stratProfile D σ s) ∂τ +
    (1 - α) * ∫ s, ∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s) ∂τ

/-- The worst-case payoff `V(σ) = inf_{β ∈ B} V(β, σ)` (arXiv:2602.09490v3, equation (1),
p. 10 (PDF 11)).

**Formalization Note.** A real infimum over the nonempty set of all reporting strategies; under
`IsAdmissible` the values `V(β, σ)` are bounded, so this is the true infimum. -/
noncomputable def worstCase (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (α : ℝ)
    (σ : AgentStrat D) : ℝ :=
  ⨅ β : ReportStrat Ω, payoffV D τ α β σ

/-- The optimal guaranteed value `V* = sup_{σ ∈ Σ} V(σ)` (arXiv:2602.09490v3, equation (2),
p. 10 (PDF 11)); a real supremum of a nonempty bounded family under `IsAdmissible`. -/
noncomputable def optValue (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (α : ℝ) : ℝ :=
  ⨆ σ : AgentStrat D, worstCase D τ α σ

/-- `β` is an adversarial strategy against `σ` (arXiv:2602.09490v3, Section 2, p. 10 (PDF 11)):
it attains the infimum in (1). -/
def IsAdversarial (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (α : ℝ) (σ : AgentStrat D)
    (β : ReportStrat Ω) : Prop :=
  ∀ β' : ReportStrat Ω, payoffV D τ α β σ ≤ payoffV D τ α β' σ

/-- `σ` is an optimal strategy (arXiv:2602.09490v3, Section 2, p. 10 (PDF 11)): it attains the
supremum `V*` in (2), i.e. its worst-case payoff is at least that of every strategy. -/
def IsOptimal (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (α : ℝ) (σ : AgentStrat D) :
    Prop :=
  ∀ σ' : AgentStrat D, worstCase D τ α σ' ≤ worstCase D τ α σ

/-- A private strategy is Bayes-optimal for the belief `μ` (arXiv:2602.09490v3, Section 3.1,
p. 12 (PDF 13)): it maximizes `U(·, μ)` over all private strategies. -/
def IsBayesOptimal (D : DecisionProblem Ω) (μ : Belief Ω) (σ : PrivStrat D) : Prop :=
  ∀ σ' : PrivStrat D, privPayoff D σ' μ ≤ privPayoff D σ μ

/-- The indirect utility `U(μ) = max_{σ̂} U(σ̂, μ)` (arXiv:2602.09490v3, Section 3.3, p. 16
(PDF 17)), written as a supremum (it is attained, since `W` is compact by Lemma 2); a real
supremum of a nonempty bounded family under `IsAdmissible`. -/
noncomputable def indirectU (D : DecisionProblem Ω) (μ : Belief Ω) : ℝ :=
  ⨆ σ : PrivStrat D, privPayoff D σ μ

/-- The set `W = {w(σ̂) : σ̂ a private strategy}` of feasible payoff profiles
(arXiv:2602.09490v3, Appendix A.1, p. 43 (PDF 44)). -/
def feasibleProfiles (D : DecisionProblem Ω) : Set (Ω → ℝ) := Set.range (payoffProfile D)

/-- Regularity of the agent's standalone decision problem (arXiv:2602.09490v3, Section 2, p. 11
(PDF 12)): (i) for any prior, all optimal decision rules (private strategies) induce the same
profile of state-contingent expected payoffs; (ii) no decision rule is optimal at two distinct
interior priors (beliefs with every coordinate positive). -/
def IsRegular (D : DecisionProblem Ω) : Prop :=
  (∀ (μ : Belief Ω) (σ σ' : PrivStrat D), IsBayesOptimal D μ σ → IsBayesOptimal D μ σ' →
      payoffProfile D σ = payoffProfile D σ') ∧
    ∀ (σ : PrivStrat D) (μ μ' : Belief Ω), (∀ ω, 0 < μ.1 ω) → (∀ ω, 0 < μ'.1 ω) → μ ≠ μ' →
      IsBayesOptimal D μ σ → IsBayesOptimal D μ' σ → False

end RobustTrust


