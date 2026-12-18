-- Prove2me | Definitions.hex_ff.hex_d6.Def_PayPersuade_Autonomy
-- name    : PayPersuade_Autonomy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:44.068714+00:00
-- url     : https://prove2.me/theorems/ffd660d1-9c3b-5d78-896b-9430df785ad1
-- title:
--   Earned-autonomy primitives, the rent function X, prices Λ, slack ω, and Definition 4
-- statement:
--   The manager–worker game of §4.2: Θ = [θ̲, θ̄], A = [θ̲, αθ̄ + (1−α)s], u = −(a−θ)², v = −[α(a−θ)² + (1−α)(a−s)²], α ∈ [1/2, 1), i.i.d. states. Defined here: the wedge b(θ) = (1−α)(s−θ); s̄ = Var_{μ₀}(θ); the rent-function property of X (for each λ ≥ 0, X(λ) solves X = s̄ + E_{μ₀}[max{δX − b²/(1+λ)², 0}]); the slack ω(λ, θ) = δX(λ) − b(θ)²/(1+λ)²; Λ(θ), the least λ ∈ [0, k] with b(θ)²/(1+λ)² ≤ δX(λ), or k if there is none; the price path Λ₀ = 0, Λ_{τ+1} = max{Λ_τ, Λ(θ_τ)}; earned autonomy (Definition 4: reveal the state, recommend θ_τ + b(θ_τ)/(1+Λ_{τ+1}), pay max{b(θ_τ)²/(1+k)² − δX(k), 0}); and the discounted posterior variance E_σ[Σ δ^τ s_τ].
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, §4.2 pp. 16–17, Supplemental Appendix pp. 46–48

import Definitions.hex_84.hex_81.Def_PayPersuade_Core
set_option linter.unusedSectionVars false

/-!
# The manager–worker application: earned autonomy (arXiv:2503.06007v6, §4.2 pp. 16–17,
Supplemental Appendix pp. 46–50)

`Θ = [θ̲, θ̄]`, `A = [θ̲, αθ̄ + β]` with `β = (1-α)s`, `α ∈ [1/2, 1)`,
`u(a, θ) = -(a - θ)²`, `v(a, θ) = -[α(a - θ)² + (1 - α)(a - s)²]`, i.i.d. states.
The wedge is `b(θ) = (1 - α)(s - θ)`, `s̄ = Var_{μ₀}(θ)`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PayPersuade

/-- The manager–worker environment of §4.2 on `Θ = [θlo, θhi]`, `A = [θlo, αθhi + (1-α)s]`. -/
def IsAutonomy {θlo θhi α s : ℝ}
    (E : Env (Icc θlo θhi) (Icc θlo (α * θhi + (1 - α) * s)) Unit) (μ₀ : Belief (Icc θlo θhi)) :
    Prop :=
  1 / 2 ≤ α ∧ α < 1 ∧ (∀ a θ, E.u a θ = -(((a : ℝ) - θ) ^ 2)) ∧
    (∀ a θ, E.v a θ = -(α * ((a : ℝ) - θ) ^ 2 + (1 - α) * ((a : ℝ) - s) ^ 2)) ∧ E.IsIID μ₀

/-- The wedge `b(θ) = (1 - α)(s - θ)` between Sender's and Receiver's favorite actions. -/
def wedge (α s θ : ℝ) : ℝ := (1 - α) * (s - θ)

/-- The mean of a belief on an interval. -/
noncomputable def beliefMean {θlo θhi : ℝ} (μ : Belief (Icc θlo θhi)) : ℝ :=
  ∫ θ, (θ : ℝ) ∂(μ : Measure (Icc θlo θhi))

/-- The variance of a belief on an interval. -/
noncomputable def beliefVar {θlo θhi : ℝ} (μ : Belief (Icc θlo θhi)) : ℝ :=
  ∫ θ, ((θ : ℝ) - beliefMean μ) ^ 2 ∂(μ : Measure (Icc θlo θhi))

section Defs

variable {θlo θhi α s : ℝ} (E : Env (Icc θlo θhi) (Icc θlo (α * θhi + (1 - α) * s)) Unit)
  (μ₀ : Belief (Icc θlo θhi))

/-- `X` is the rent function: for every `λ ≥ 0`, `X(λ)` is the solution of
`X = s̄ + E_{μ₀}[max{δX - b(θ)²/(1+λ)², 0}]` (p. 16; the solution is unique). -/
def IsRentFunction (X : ℝ → ℝ) : Prop :=
  ∀ lam, 0 ≤ lam → X lam = beliefVar μ₀ +
    ∫ θ, max (E.δ * X lam - wedge α s θ ^ 2 / (1 + lam) ^ 2) 0 ∂(μ₀ : Measure (Icc θlo θhi))

/-- The slack `ω(λ, θ) = δX(λ) - b(θ)²/(1+λ)²` (p. 46). -/
noncomputable def slack (X : ℝ → ℝ) (lam θ : ℝ) : ℝ := E.δ * X lam - wedge α s θ ^ 2 / (1 + lam) ^ 2

open Classical in
/-- `Λ(θ) = min {λ ∈ [0, k] : b(θ)²/(1+λ)² ≤ δX(λ)}`, and `Λ(θ) = k` if no such `λ` exists. -/
noncomputable def priceThreshold (X : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if ∃ lam ∈ Icc 0 E.k, wedge α s θ ^ 2 / (1 + lam) ^ 2 ≤ E.δ * X lam then
    sInf {lam | lam ∈ Icc 0 E.k ∧ wedge α s θ ^ 2 / (1 + lam) ^ 2 ≤ E.δ * X lam}
  else E.k

section Play
variable [Nonempty (Icc θlo (α * θhi + (1 - α) * s))]

/-- The state revealed in period `τ` along a trajectory (the mean of the period-`τ` posterior,
which is the state when the posterior is degenerate). -/
noncomputable def revealedState
    (x : Path (Icc θlo θhi) (Icc θlo (α * θhi + (1 - α) * s)) Unit) (τ : ℕ) : ℝ :=
  beliefMean (x.rec τ).post

/-- The price process `Λ₀ = 0`, `Λ_{τ+1} = max {Λ_τ, Λ(θ_τ)}` (Definition 4). -/
noncomputable def pricePath (X : ℝ → ℝ)
    (x : Path (Icc θlo θhi) (Icc θlo (α * θhi + (1 - α) * s)) Unit) : ℕ → ℝ
  | 0 => 0
  | τ + 1 => max (pricePath X x τ) (priceThreshold E X (revealedState x τ))

/-- Definition 4: `σ` displays earned autonomy: in every period Sender reveals the state,
recommends `a_τ = θ_τ + b(θ_τ)/(1 + Λ_{τ+1})` and pays
`t_τ = max {b(θ_τ)²/(1+k)² - δX(k), 0}` (deviations are punished with no information and no
transfers, which is the model's penal code). -/
def EarnedAutonomy (X : ℝ → ℝ) (σ : Contract E μ₀) : Prop :=
  ∀ τ, ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey,
    FullyReveals (σ.experiment τ (x.hist τ)) ∧
    ((x.rec τ).recAct : ℝ) = revealedState x τ +
      wedge α s (revealedState x τ) / (1 + pricePath E X x (τ + 1)) ∧
    σ.transfer τ (x.hist τ, (x.rec τ).post, (x.rec τ).recAct) =
      max (wedge α s (revealedState x τ) ^ 2 / (1 + E.k) ^ 2 - E.δ * X E.k) 0

/-- Sender reveals the state and recommends `a_τ(·)` as in Definition 4 in every period. -/
def RevealsAndRecommendsRatchet (X : ℝ → ℝ) (σ : Contract E μ₀) : Prop :=
  ∀ τ, ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey,
    FullyReveals (σ.experiment τ (x.hist τ)) ∧
    ((x.rec τ).recAct : ℝ) = revealedState x τ +
      wedge α s (revealedState x τ) / (1 + pricePath E X x (τ + 1))

/-- `E_σ[Σ_τ δ^τ s_τ]`, with `s_τ` the variance of Receiver's realized posterior in period `τ`. -/
noncomputable def discountedPosteriorVariance (σ : Contract E μ₀) : ℝ :=
  ∫ x, ∑' τ : ℕ, E.δ ^ τ * beliefVar (x.rec τ).post
    ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey

end Play

end Defs

end PayPersuade


