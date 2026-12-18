-- Prove2me | Definitions.hex_27.hex_24.Def_ScreeningFrontiers_Regulation
-- name    : ScreeningFrontiers_Regulation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:14.740126+00:00
-- url     : https://prove2.me/theorems/27245fc5-badd-569f-bb21-b38e2463ce30
-- title:
--   Regulating a data-rich monopolist (§5.5)
-- statement:
--   A regulation assigns each cost type $t$ a pricing rule $p(\theta,r;t)$ ($r\sim U[0,1]$) and a tax $T(t)$. Profit $\Pi(p,t)=E_{\theta,r}[(p(\theta,r)-c(\theta,t))1\{\theta\ge p(\theta,r)\}]$, consumer surplus $E_{\theta,r}[(\theta-p(\theta,r))_+]$. Feasible: measurable, IC and IR for the monopolist, finite expectations. Objective $E[CS+T]+\alpha E[\Pi-T]$. Uniform pricing: the rule depends neither on $\theta$ nor on $r$; discriminatory: deterministic with $p(\theta;t)\in\{\theta,\overline\theta+1\}$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 5.5, pp. 41–42

import Mathlib

open MeasureTheory Set

namespace ScreeningFrontiers

/-- A regulation mechanism (arXiv:2602.20087v2, Section 5.5, p. 41): the monopolist reporting cost
type `t` is assigned the pricing rule `θ, r ↦ price t θ r` (a posted price for consumer `θ` given
the randomization device `r`) and the transfer (tax) `tr t`. -/
structure RegMech where
  /-- the assigned pricing rule -/
  price : ℝ → ℝ → ℝ → ℝ
  /-- the tax paid by the monopolist (a subsidy if negative) -/
  tr : ℝ → ℝ

/-- The law of `(θ, r)`: consumer values `θ ∼ G` independent of the randomization device
`r ∼ U[0,1]`. -/
noncomputable def consumerRandLaw (G : Measure ℝ) : Measure (ℝ × ℝ) :=
  G.prod (volume.restrict (Icc 0 1))

/-- The monopolist's profit `Π(p,t) = E_{θ,r}[(p(θ,r) − c(θ,t)) 1{θ ≥ p(θ,r)}]` (p. 41). -/
noncomputable def regProfit (G : Measure ℝ) (c : ℝ → ℝ → ℝ) (rule : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, (if rule z.1 z.2 ≤ z.1 then rule z.1 z.2 - c z.1 t else 0) ∂(consumerRandLaw G)

/-- Expected consumer surplus `E_θ[CS(p,θ)] = E_{θ,r}[(θ − p(θ,r))₊]` (p. 41). -/
noncomputable def regConsumerSurplus (G : Measure ℝ) (rule : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z, max (z.1 - rule z.1 z.2) 0 ∂(consumerRandLaw G)

/-- A feasible regulation (p. 42): measurable, IC and IR for the monopolist
(`Π(p(t),t) − T(t) ≥ Π(p(t̂),t) − T(t̂)` and `≥ 0`), with the integrability that makes all
expectations finite. -/
def RegFeasible (T : Set ℝ) (G : Measure ℝ) (c : ℝ → ℝ → ℝ) (μ : Measure ℝ) (m : RegMech) : Prop :=
  Measurable (fun z : ℝ × ℝ × ℝ => m.price z.1 z.2.1 z.2.2) ∧ Measurable m.tr ∧
    (∀ t ∈ T, ∀ s ∈ T, Integrable
      (fun z : ℝ × ℝ => if m.price s z.1 z.2 ≤ z.1 then m.price s z.1 z.2 - c z.1 t else 0)
      (consumerRandLaw G)) ∧
    (∀ s ∈ T, Integrable (fun z : ℝ × ℝ => max (z.1 - m.price s z.1 z.2) 0) (consumerRandLaw G)) ∧
    (∀ t ∈ T, ∀ s ∈ T, regProfit G c (m.price s) t - m.tr s ≤ regProfit G c (m.price t) t - m.tr t) ∧
    (∀ t ∈ T, 0 ≤ regProfit G c (m.price t) t - m.tr t) ∧
    Integrable (fun t => regProfit G c (m.price t) t) μ ∧
    Integrable (fun t => regConsumerSurplus G (m.price t)) μ ∧ Integrable m.tr μ

/-- The regulator's objective (p. 42): `E[CS(p(t),θ) + T(t)] + α·E[Π(p(t),t) − T(t)]`. -/
noncomputable def regObjective (G : Measure ℝ) (c : ℝ → ℝ → ℝ) (μ : Measure ℝ) (α : ℝ)
    (m : RegMech) : ℝ :=
  ∫ t, (regConsumerSurplus G (m.price t) + m.tr t + α * (regProfit G c (m.price t) t - m.tr t)) ∂μ

/-- A uniform pricing regulation (p. 42): for every type the assigned pricing rule depends neither
on the consumer data `θ` nor on the randomization device `r`. -/
def IsUniformPricing (T : Set ℝ) (m : RegMech) : Prop :=
  ∀ t ∈ T, ∃ k : ℝ, ∀ θ r, m.price t θ r = k

/-- A discriminatory pricing regulation (p. 42): for every type the assigned pricing rule is
deterministic and specifies either full price discrimination or no trade,
`p(θ,r;t) ∈ {θ, θ̄ + 1}`. -/
def IsDiscriminatoryPricing (T : Set ℝ) (θh : ℝ) (m : RegMech) : Prop :=
  ∀ t ∈ T, ∀ θ r r', m.price t θ r = m.price t θ r' ∧
    (m.price t θ r = θ ∨ m.price t θ r = θh + 1)

end ScreeningFrontiers


