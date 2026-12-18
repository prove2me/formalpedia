-- Prove2me | Definitions.hex_d8.hex_4d.Def_PriorAgnosticIC_IsApproxICAgent
-- name    : PriorAgnosticIC_IsApproxICAgent
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:16.011486+00:00
-- url     : https://prove2.me/theorems/d84d3c36-30b5-5405-afea-005b5f8b6516
-- title:
--   Definitions 3.8-3.9 — interim payoffs at the compliant profile and approximate incentive compatibility for one agent
-- statement:
--   With reward belief $\mathcal P$, reward model $\kappa$ and temporal belief $\mathcal D$ ($\tau\sim\mathcal D$ independent), at the compliant profile: $\Pr(I_\tau=a)=E[\sum_t\mathcal D(t)1[\tilde I_t=a]]$ and the interim payoff of $\sigma:A\to A$ given $a$ is $U(\sigma\mid a)=E[\sum_t\mathcal D(t)\mu_{t,\sigma(\tilde I_t)}1[\tilde I_t=a]]/\Pr(I_\tau=a)$. Compliance is an $\epsilon$-best response when $U(\mathrm{id}\mid a)\ge U(\sigma'\mid a)-\epsilon$ for every $\sigma'$ and every $a$ with $\Pr(I_\tau=a)>0$.
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Definitions 3.8-3.9, pp. 7-8 (PDF 7-8)

import Mathlib
import Definitions.hex_bc.hex_5e.Def_PriorAgnosticIC_agentExp

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace PriorAgnosticIC

/-- Agent's belief that her recommendation is `a`, at the compliant profile:
`Pr(I_τ = a | σ*_{−i}) = E[Σ_t D(t) 1[Ĩ_t = a]]` (`τ ∼ D` independent of the run). -/
noncomputable def recProb {A : Type*} [Fintype A] [DecidableEq A] {T : ℕ} (alg : BanditAlg A)
    (P : Measure (Fin T → A → ℝ)) (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (D : Fin T → ℝ) (a : A) : ℝ :=
  agentExp alg P κ (fun _ _ I => ∑ t, D t * (if I t = a then 1 else 0))

/-- Agent's interim expected payoff from the strategy `σ : A → A` given the recommendation `a`,
when all other agents comply (Definition 3.8):
`U(σ | a) = E[µ_{τ,σ(I_τ)} | I_τ = a, σ*_{−i}]
  = E[Σ_t D(t) µ_{t,σ(Ĩ_t)} 1[Ĩ_t = a]] / Pr(I_τ = a | σ*_{−i})`.

arXiv:2602.20465v1, Definition 3.8, pp. 7-8 (PDF 7-8), and equation (2), p. 16. -/
noncomputable def interimPayoff {A : Type*} [Fintype A] [DecidableEq A] {T : ℕ}
    (alg : BanditAlg A) (P : Measure (Fin T → A → ℝ))
    (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ)) (D : Fin T → ℝ) (σ : A → A) (a : A) : ℝ :=
  agentExp alg P κ (fun μ _ I => ∑ t, D t * μ t (σ (I t)) * (if I t = a then 1 else 0)) /
    recProb alg P κ D a

/-- **Approximate incentive compatibility for one agent** (Definition 3.9): with reward belief `P`,
reward model `κ` and temporal belief `D`, compliance is an `ε`-best response when all others
comply: for every deviation `σ' : A → A` and every recommendation `a` of positive probability,
`E[µ_{τ,σ*(I_τ)} | I_τ = a, σ*_{−i}] ≥ E[µ_{τ,σ'(I_τ)} | I_τ = a, σ*_{−i}] − ε`.
"`alg` implements an IC Bayes `ε`-Nash equilibrium with error `ε_i` for agent `i`" means this holds
for every agent `i` with her own beliefs and `ε_i`.

arXiv:2602.20465v1, Definition 3.9, p. 8 (PDF 8). -/
def IsApproxICAgent {A : Type*} [Fintype A] [DecidableEq A] {T : ℕ} (alg : BanditAlg A)
    (P : Measure (Fin T → A → ℝ)) (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (D : Fin T → ℝ) (ε : ℝ) : Prop :=
  ∀ (σ' : A → A) (a : A), 0 < recProb alg P κ D a →
    interimPayoff alg P κ D σ' a - ε ≤ interimPayoff alg P κ D id a

end PriorAgnosticIC


