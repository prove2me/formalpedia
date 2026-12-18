-- Prove2me | Definitions.hex_4e.hex_f3.Def_RobustTrust_LP
-- name    : RobustTrust_LP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:39.526216+00:00
-- url     : https://prove2.me/theorems/4ef3747e-2ff8-5b59-ac80-3820f18920ff
-- title:
--   Section 5.1 objects: finite adviser support, u_{iθa}, the primal (P) and dual (D) linear programs, the finite game, interim beliefs μ̂_j (10), T^imp and the enlarged region T
-- statement:
--   Finite $\Theta$, $A$ and $M=\{\mu_1,\dots,\mu_I\}$ with $\tau_i>0$, $\sum\tau_i=1$, $\sum\tau_i\mu_i=\mu_0$. $u_{i\theta a}=\sum_\omega\mu_i(\omega)f(\theta\mid\omega)u(a,\omega,\theta)$. (P): maximize $\sum_i\tau_i[\alpha\sum_{\theta,a}u_{i\theta a}\sigma_{i\theta a}+(1-\alpha)U_i]$ s.t. $\sigma_j(\theta)\in\Delta(A)$, $U_i\le\sum_{\theta,a}u_{i\theta a}\sigma_{j\theta a}$. (D): minimize $\sum_{j,\theta}U_{j\theta}$ s.t. $\beta_i\in\Delta(M)$, $U_{j\theta}\ge\sum_i\tau_i[\alpha1_{i=j}+(1-\alpha)\beta_{ij}]u_{i\theta a}$. The finite game payoff, $\hat\mu_j$ of (10), $T^{imp}=\{\hat\mu_j\}$, and $T=\{\mu:\exists w\in W$ Bayes-optimal at $\mu$ with $\mu_i\cdot w\ge U^*_i\ \forall i\}$.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 5.1, pp. 31–33 (PDF 32–34)

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model

open MeasureTheory ProbabilityTheory

namespace RobustTrust

variable {Ω : Type} [Fintype Ω]

/-- The adviser's information with finite support `M = {μ₁, …, μ_I}` and `τ_i = τ(μ_i)`
(arXiv:2602.09490v3, Section 5.1, p. 31 (PDF 32)): `τ = ∑_i τ_i δ_{μ_i}`. -/
noncomputable def finiteTau {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) :
    Measure (Belief Ω) :=
  ∑ i, ENNReal.ofReal (τw i) • Measure.dirac (μs i)

/-- The standing assumptions of Section 5.1 on the adviser (arXiv:2602.09490v3, p. 31 (PDF 32)):
the posteriors `μ_i` are distinct, `τ_i > 0`, `∑_i τ_i = 1`, and Bayes-plausibility
`∑_i τ_i μ_i = μ₀` with `μ₀` of full support. -/
def IsFiniteAdvice {I : ℕ} (μ₀ : Belief Ω) (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) : Prop :=
  Function.Injective μs ∧ (∀ i, 0 < τw i) ∧ ∑ i, τw i = 1 ∧ (∀ ω, 0 < μ₀.1 ω) ∧
    ∀ ω, ∑ i, τw i * (μs i).1 ω = μ₀.1 ω

section Finite

variable (D : DecisionProblem Ω) [Fintype D.Θ] [Fintype D.A]

/-- `u_{iθa} = ∑_ω μ_i(ω) f(θ | ω) u(a, ω, θ)` (arXiv:2602.09490v3, Section 5.1, p. 31
(PDF 32)), with `f(θ | ω) = f({θ} | ω)` for the finite type space. -/
noncomputable def uCoef {I : ℕ} (μs : Fin I → Belief Ω) (i : Fin I) (θ : D.Θ) (a : D.A) : ℝ :=
  ∑ ω, (μs i).1 ω * (D.f ω).real {θ} * D.u a ω θ

/-- A strategy matrix `σ_{jθa} ≥ 0`, `∑_a σ_{jθa} = 1` (the first two constraints of (P),
arXiv:2602.09490v3, p. 31 (PDF 32)): the probability of action `a` after message `μ_j` and type
`θ`. -/
def IsStrategyMatrix {I : ℕ} (σv : Fin I → D.Θ → D.A → ℝ) : Prop :=
  (∀ j θ, ∑ a, σv j θ a = 1) ∧ ∀ j θ a, 0 ≤ σv j θ a

/-- A reporting matrix `β_{ij} ≥ 0`, `∑_j β_{ij} = 1` (the first two constraints of (D),
arXiv:2602.09490v3, p. 32 (PDF 33)): the probability of reporting `μ_j` at the true belief
`μ_i`. -/
def IsReportMatrix {I : ℕ} (βv : Fin I → Fin I → ℝ) : Prop :=
  (∀ i, ∑ j, βv i j = 1) ∧ ∀ i j, 0 ≤ βv i j

/-- Feasibility in the primal linear program (P) (arXiv:2602.09490v3, p. 31 (PDF 32)):
`σ` is a strategy matrix and `U_i ≤ ∑_{θ,a} u_{iθa} σ_{jθa}` for all `i, j`. -/
def PrimalFeasible {I : ℕ} (μs : Fin I → Belief Ω) (σv : Fin I → D.Θ → D.A → ℝ)
    (Uv : Fin I → ℝ) : Prop :=
  IsStrategyMatrix D σv ∧ ∀ i j, Uv i ≤ ∑ θ, ∑ a, uCoef D μs i θ a * σv j θ a

/-- The objective of (P): `∑_i τ_i [α ∑_{θ,a} u_{iθa} σ_{iθa} + (1 − α) U_i]`
(arXiv:2602.09490v3, p. 31 (PDF 32)). -/
noncomputable def primalObj {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (σv : Fin I → D.Θ → D.A → ℝ) (Uv : Fin I → ℝ) : ℝ :=
  ∑ i, τw i * (α * ∑ θ, ∑ a, uCoef D μs i θ a * σv i θ a + (1 - α) * Uv i)

/-- The value of (P), a real supremum over the feasible set (nonempty; the objective is bounded
above on it). -/
noncomputable def lpPrimalValue {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ) : ℝ :=
  sSup {v | ∃ σv Uv, PrimalFeasible D μs σv Uv ∧ primalObj D μs τw α σv Uv = v}

/-- An optimal solution `(σ*, U*)` of (P). -/
def IsPrimalOptimal {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (σv : Fin I → D.Θ → D.A → ℝ) (Uv : Fin I → ℝ) : Prop :=
  PrimalFeasible D μs σv Uv ∧ ∀ σv' Uv', PrimalFeasible D μs σv' Uv' →
    primalObj D μs τw α σv' Uv' ≤ primalObj D μs τw α σv Uv

/-- Feasibility in the dual linear program (D) (arXiv:2602.09490v3, p. 32 (PDF 33)): `β` is a
reporting matrix and `U_{jθ} ≥ ∑_i τ_i [α 1_{i=j} + (1 − α) β_{ij}] u_{iθa}` for all `j, θ, a`. -/
def DualFeasible {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (βv : Fin I → Fin I → ℝ) (Ub : Fin I → D.Θ → ℝ) : Prop :=
  IsReportMatrix βv ∧ ∀ j θ a,
    ∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j) * uCoef D μs i θ a ≤ Ub j θ

/-- The objective of (D): `∑_{j,θ} U_{jθ}`. -/
def dualObj {I : ℕ} (Ub : Fin I → D.Θ → ℝ) : ℝ := ∑ j, ∑ θ, Ub j θ

/-- The value of (D), a real infimum over the feasible set (nonempty and bounded below). -/
noncomputable def lpDualValue {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ) : ℝ :=
  sInf {v | ∃ βv Ub, DualFeasible D μs τw α βv Ub ∧ dualObj D Ub = v}

/-- An optimal solution `(β*, Ū*)` of (D). -/
def IsDualOptimal {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (βv : Fin I → Fin I → ℝ) (Ub : Fin I → D.Θ → ℝ) : Prop :=
  DualFeasible D μs τw α βv Ub ∧ ∀ βv' Ub', DualFeasible D μs τw α βv' Ub' →
    dualObj D Ub ≤ dualObj D Ub'

/-- The agent's payoff in the finite game in which messages are restricted to `M`, the agent
uses the strategy matrix `σ` and the misaligned adviser the reporting matrix `β`:
`∑_i τ_i [α ∑_{θ,a} u_{iθa} σ_{iθa} + (1 − α) ∑_j β_{ij} ∑_{θ,a} u_{iθa} σ_{jθa}]`
(arXiv:2602.09490v3, Section 5.1, pp. 31–32 (PDF 32–33)). -/
noncomputable def lpGamePayoff {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (σv : Fin I → D.Θ → D.A → ℝ) (βv : Fin I → Fin I → ℝ) : ℝ :=
  ∑ i, τw i * (α * ∑ θ, ∑ a, uCoef D μs i θ a * σv i θ a +
    (1 - α) * ∑ j, βv i j * ∑ θ, ∑ a, uCoef D μs i θ a * σv j θ a)

/-- The state-contingent payoff profile of the private strategy `σ̂_j(θ)(a) = σ_{jθa}`
(arXiv:2602.09490v3, Section 5.1, p. 33 (PDF 34)):
`w(ω) = ∑_θ f(θ | ω) ∑_a u(a, ω, θ) σ_{jθa}`. -/
noncomputable def lpProfile {I : ℕ} (σv : Fin I → D.Θ → D.A → ℝ) (j : Fin I) : Ω → ℝ :=
  fun ω => ∑ θ, (D.f ω).real {θ} * ∑ a, D.u a ω θ * σv j θ a

end Finite

/-- The interim belief after message `μ_j` (arXiv:2602.09490v3, equation (10), p. 33 (PDF 34)):
`μ̂_j = ∑_i μ_i τ_i [α 1_{i=j} + (1 − α) β*_{ij}] / ∑_i τ_i [α 1_{i=j} + (1 − α) β*_{ij}]`. -/
noncomputable def interimBelief {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (βv : Fin I → Fin I → ℝ) (j : Fin I) : Ω → ℝ :=
  fun ω => (∑ i, (μs i).1 ω * τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j)) /
    (∑ i, τw i * (α * (if i = j then 1 else 0) + (1 - α) * βv i j))

/-- `T^imp = {μ̂_1, …, μ̂_I}`, the beliefs implemented on the equilibrium path
(arXiv:2602.09490v3, Section 5.1, p. 33 (PDF 34)). -/
def implementedSet {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (α : ℝ)
    (βv : Fin I → Fin I → ℝ) : Set (Belief Ω) :=
  {μ | ∃ j, μ.1 = interimBelief μs τw α βv j}

/-- `w ∈ W` is Bayes-optimal at `μ`: `μ · w = max_{w̃ ∈ W} μ · w̃`. -/
def IsBayesOptimalProfile (D : DecisionProblem Ω) (μ : Belief Ω) (w : Ω → ℝ) : Prop :=
  w ∈ feasibleProfiles D ∧ ∀ w' ∈ feasibleProfiles D, dot μ.1 w' ≤ dot μ.1 w

/-- The enlarged trust region (arXiv:2602.09490v3, Section 5.1, p. 33 (PDF 34)):
`T = {μ ∈ ∆(Ω) : ∃ w ∈ W with μ · w = max_{w̃ ∈ W} μ · w̃ and μ_i · w ≥ U*_i ∀ i}`. -/
def guaranteeRegion {I : ℕ} (D : DecisionProblem Ω) (μs : Fin I → Belief Ω) (Us : Fin I → ℝ) :
    Set (Belief Ω) :=
  {μ | ∃ w, IsBayesOptimalProfile D μ w ∧ ∀ i, Us i ≤ dot (μs i).1 w}

/-- The payoff profiles that may be used without lowering any guarantee `U*_i`: Bayes-optimal at
some belief and `μ_i · w ≥ U*_i` for every `i` (arXiv:2602.09490v3, Section 5.1, p. 33
(PDF 34)). -/
def guaranteeProfiles {I : ℕ} (D : DecisionProblem Ω) (μs : Fin I → Belief Ω) (Us : Fin I → ℝ) :
    Set (Ω → ℝ) :=
  {w | (∃ μ, IsBayesOptimalProfile D μ w) ∧ ∀ i, Us i ≤ dot (μs i).1 w}

end RobustTrust


