-- Prove2me | Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static
-- name    : CalibMechDesign_Static
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:30.551479+00:00
-- url     : https://prove2.me/theorems/1e1981a1-be5f-5be6-afff-cb2557bc98e2
-- title:
--   Single-agent model, calibrated mechanisms, posterior maps, two-stage mechanisms and Bayes plausibility
-- statement:
--   Single agent ($N=1$), finite types $\Theta$, allocations $A$ and states $\Omega$; prior $\mu_0\in\Delta(\Omega)$, type law $f(\cdot\mid\omega)\in\Delta(\Theta)$, payoff $u:A\times\Theta\times\Omega\to\mathbb R$, outside option $a_\varnothing\in A$.
--
--   1. **Mechanism** (Eq. 2): $\varphi:\Theta\times\Omega\times[0,1]\to\Delta(A)$, measurable in $\varepsilon\sim U[0,1]$. Its outcome distribution under truthful participation is $\vartheta(a,\theta,\omega)=\mu_0(\omega)f(\theta\mid\omega)\int_0^1\varphi(\theta,\omega,\varepsilon)(a)\,d\varepsilon$.
--   2. **Calibrated information structure** (Definition 1, $N=1$): $\pi_\varphi(\omega,\varepsilon)=\varphi(\cdot,\omega,\varepsilon)\in\Delta(A)^\Theta$.
--   3. **Posterior map**: a measurable $T:\Delta(A)^\Theta\to\Delta(\Omega)$ with $\mu_0(\omega)\lambda\{\varepsilon:\pi(\omega,\varepsilon)\in B\}=\int_B T(s)(\omega)\,\tau(ds)$ for all $\omega$ and Borel $B$, where $\tau$ is the law of the signal (disintegration, Appendix B).
--   4. **IC/IR at a belief**: the agent of type $\theta$ told $\mu$ (or with posterior $\mu$) holds $\propto\mu(\omega)f(\theta\mid\omega)$; the rule $r:\Theta\to\Delta(A)$ is IC if truthful reporting maximizes, and IR if it beats $a_\varnothing$, both multiplied by the normalizing constant.
--   5. **$M_{\rm cal}$** (Definition 2): $\varphi$ satisfies IC$(\theta,s^*)$ and IR$(\theta,s^*)$ for every $\theta$ and almost every signal $s^*$.
--   6. **Two-stage mechanism** (Definition 3): an experiment $\beta:\Omega\to\Delta(\Delta(\Omega))$ and a measurable $\alpha:\Theta\times\Delta(\Omega)\to\Delta(A)$; outcome $\vartheta(a,\theta,\omega)=\mu_0(\omega)f(\theta\mid\omega)\int\alpha(a\mid\theta,\mu)\beta(d\mu\mid\omega)$ (Eq. 5). $\beta$ is **Bayes plausible** when $\mu_0(\omega)\beta(D\mid\omega)=\int_D\mu(\omega)\tau_\beta(d\mu)$, $\tau_\beta=\mu_0\otimes\beta$; it is IC and IR when $\alpha(\cdot\mid\cdot,\mu)$ is IC and IR for every $\mu$ in the support of $\tau_\beta$.
--   7. Designer values $E[w]$ of calibrated and two-stage mechanisms; "at most $n$ beliefs" ($\tau_\beta$ carried by $n$ points) and "at most $n$ allocation rules" ($\pi_\varphi$ takes at most $n$ values).
--
--   **Formalization Note** Distributions on finite sets are simplex vectors; $\Delta(\Omega)$ is `stdSimplex ℝ Ω` with the subspace topology and Borel structure; $\varepsilon$ lives on `unitInterval` with Lebesgue measure. IC/IR at a signal hold for almost every signal because conditional laws given a continuous signal are defined only a.e.; for a finite-support signal this is every signal in the support. Bayes plausibility is the consistency of the labels used by the proofs (PDF 41, 48), which implies the mean condition of footnote 19. "Support" is the topological support of $\tau_\beta$.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Section 2 and Definitions 1–3, pp. 6–13 (PDF 7–14); Appendix B, pp. 38–40

import Mathlib

/-!
# Calibrated mechanisms and two-stage mechanisms for a single agent

Doval and Smolin, *Calibrated Mechanism Design*, arXiv:2512.17858v2, Section 2 (pp. 6–9, PDF 7–10),
Definitions 1–3, Section 3 (pp. 12–13, PDF 13–14), Appendix B (pp. 38–40, PDF 39–41).

**Formalization Note.**
* `Θ`, `A`, `Ω` are finite types. A distribution on a finite set `X` is a vector in
  `stdSimplex ℝ X`. Beliefs `Δ(Ω)` are the points of the simplex, `Belief Ω`, with the subspace
  topology and the subspace (Borel) σ-algebra of `Ω → ℝ`.
* The randomization device `ε ~ U[0,1]` lives on `unitInterval` with its (probability) `volume`.
* A mechanism `φ : Θ × Ω × [0,1] → Δ(A)` is a function `φ θ ω ε : A → ℝ` with values in the
  simplex, measurable in `ε` (`IsMechanism`).
* The calibrated information structure of a single agent is `π_φ(ω,ε) = φ(·,ω,ε)`, a point of
  `S* = Δ(A)^Θ ⊆ (Θ → A → ℝ)` (`calibSignal`).
* Conditioning on a signal is done as in Appendix B (Bogachev/Kallenberg disintegration): a
  **posterior map** `T : S* → Δ(Ω)` is a measurable map with
  `μ0(ω) λ(π_ω⁻¹(B)) = ∫_B T(s)(ω) τ(ds)` for every state `ω` and Borel set `B` of signals,
  where `τ = Σ_ω μ0(ω) λ∘π_ω⁻¹` is the law of the signal. It exists and is unique `τ`-a.e.
* An agent of type `θ` who observes a signal with posterior `T(s)` holds the belief
  `∝ T(s)(ω) f(θ|ω)` (footnote 41). The constraints `IC(θ,s*)` and `IR(θ,s*)` are written
  multiplied by the (nonnegative) normalizing constant, so that a type with probability zero
  given the signal is unconstrained (its posterior is undefined); see `ICAt`, `IRAt`.
* `IC(θ,s*)`, `IR(θ,s*)` are required for `τ`-almost every signal (equivalently, for every state
  of positive prior probability and Lebesgue-a.e. `ε`): conditional expectations given a
  signal are only defined almost everywhere. For a calibrated structure with finite support this
  is "every signal in the support".
* Bayes plausibility of an experiment `β : Ω → Δ(Δ(Ω))` is the consistency of the labels
  (the label `μ` is the Bayesian posterior of `ω` given `μ`):
  `μ0(ω) β(D|ω) = ∫_D μ(ω) τ_β(dμ)` for every `ω` and Borel `D`, with `τ_β = μ0 ⊗ β`. This is
  the form used in the proofs (PDF 41, 48); it implies the mean condition of footnote 19.
* "On the support of `μ0 ⊗ β`" is the topological support `Measure.support` of `τ_β` in `Δ(Ω)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CalibMechDesign

/-- Beliefs `Δ(Ω)`: the probability simplex over the finite state space `Ω`. -/
abbrev Belief (Ω : Type*) [Fintype Ω] := ↥(stdSimplex ℝ Ω)

/-- Primitives of the single-agent model (Section 2 with `N = 1`): prior `μ0 ∈ Δ(Ω)`, type law
`f(·|ω) ∈ Δ(Θ)`, agent payoff `u : A × Θ × Ω → ℝ` and outside option `a∅ ∈ A` (footnote 11). -/
structure Model (Ω Θ A : Type*) [Fintype Ω] [Fintype Θ] [Fintype A] where
  μ0 : Ω → ℝ
  μ0_mem : μ0 ∈ stdSimplex ℝ Ω
  f : Ω → Θ → ℝ
  f_mem : ∀ ω, f ω ∈ stdSimplex ℝ Θ
  u : A → Θ → Ω → ℝ
  a0 : A

variable {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]

/-! ### Experiments and Bayes plausibility -/

/-- `β : Ω → Δ(Δ(Ω))` is a Blackwell experiment: each `β ω` is a probability measure. -/
def IsExperiment (β : Ω → Measure (Belief Ω)) : Prop :=
  ∀ ω, IsProbabilityMeasure (β ω)

/-- The belief distribution `τ_β = μ0 ⊗ β` (footnote 19), the marginal on `Δ(Ω)`. -/
noncomputable def beliefDist (μ0 : Ω → ℝ) (β : Ω → Measure (Belief Ω)) : Measure (Belief Ω) :=
  ∑ ω, ENNReal.ofReal (μ0 ω) • β ω

/-- Bayes plausibility in the consistency form: `μ0(ω) β(D|ω) = ∫_D μ(ω) τ_β(dμ)`. -/
def BayesPlausible (μ0 : Ω → ℝ) (β : Ω → Measure (Belief Ω)) : Prop :=
  ∀ (ω : Ω) (D : Set (Belief Ω)), MeasurableSet D →
    ENNReal.ofReal (μ0 ω) * β ω D =
      ∫⁻ μ in D, ENNReal.ofReal ((μ : Ω → ℝ) ω) ∂(beliefDist μ0 β)

/-- An allocation rule `α : Θ × Δ(Ω) → Δ(A)`: simplex-valued and measurable in the belief. -/
def IsAllocRule (α : Θ → Belief Ω → A → ℝ) : Prop :=
  (∀ θ μ, α θ μ ∈ stdSimplex ℝ A) ∧ ∀ θ a, Measurable (fun μ => α θ μ a)

/-! ### Incentive constraints at a belief -/

/-- Incentive compatibility of the direct mechanism `r : Θ → Δ(A)` for an agent whose type `θ`
is drawn from `f(·|ω)` and who is told the (designer) belief `μ`: her belief is
`∝ μ(ω) f(θ|ω)` (footnotes 17, 41), and the inequality is multiplied by the normalizing
constant. -/
def ICAt (M : Model Ω Θ A) (μ : Ω → ℝ) (r : Θ → A → ℝ) : Prop :=
  ∀ θ θ' : Θ, ∑ ω, μ ω * M.f ω θ * ∑ a, r θ' a * M.u a θ ω ≤
    ∑ ω, μ ω * M.f ω θ * ∑ a, r θ a * M.u a θ ω

/-- Individual rationality of `r : Θ → Δ(A)` at belief `μ` (outside option `a∅`). -/
def IRAt (M : Model Ω Θ A) (μ : Ω → ℝ) (r : Θ → A → ℝ) : Prop :=
  ∀ θ : Θ, ∑ ω, μ ω * M.f ω θ * M.u M.a0 θ ω ≤
    ∑ ω, μ ω * M.f ω θ * ∑ a, r θ a * M.u a θ ω

/-! ### Two-stage mechanisms (Definition 3) -/

/-- The outcome distribution of a two-stage mechanism with experiment `β` and allocation rule `α`
when types have law `fθ(·|ω)`: `ϑ(a,θ,ω) = μ0(ω) fθ(θ|ω) ∫ α(a|θ,μ) β(dμ|ω)` (Equation 5). -/
noncomputable def twoStageOutcome (μ0 : Ω → ℝ) (fθ : Ω → Θ → ℝ) (β : Ω → Measure (Belief Ω))
    (α : Θ → Belief Ω → A → ℝ) : A → Θ → Ω → ℝ :=
  fun a θ ω => μ0 ω * fθ ω θ * ∫ μ, α θ μ a ∂(β ω)

/-- `ϑ` is implementable by a two-stage mechanism whose allocation rule satisfies the constraint
`C μ (α(·|·,μ))` at every belief `μ` in the support of `τ_β = μ0 ⊗ β`. -/
def TwoStageImplementableWith (μ0 : Ω → ℝ) (fθ : Ω → Θ → ℝ)
    (C : Belief Ω → (Θ → A → ℝ) → Prop) (ϑ : A → Θ → Ω → ℝ) : Prop :=
  ∃ (β : Ω → Measure (Belief Ω)) (α : Θ → Belief Ω → A → ℝ),
    IsExperiment β ∧ BayesPlausible μ0 β ∧ IsAllocRule α ∧
    (∀ μ ∈ (beliefDist μ0 β).support, C μ (fun θ => α θ μ)) ∧
    ϑ = twoStageOutcome μ0 fθ β α

/-- An incentive compatible and individually rational two-stage mechanism of the model `M`
(Definition 3): `β` is a Bayes-plausible experiment, `α` an allocation rule, and on the support of
`μ0 ⊗ β` the rule `α(·|·,μ)` is IC and IR for the agent who is told `μ`. -/
def IsICIRTwoStage (M : Model Ω Θ A) (β : Ω → Measure (Belief Ω))
    (α : Θ → Belief Ω → A → ℝ) : Prop :=
  IsExperiment β ∧ BayesPlausible M.μ0 β ∧ IsAllocRule α ∧
    ∀ μ ∈ (beliefDist M.μ0 β).support,
      ICAt M (μ : Ω → ℝ) (fun θ => α θ μ) ∧ IRAt M (μ : Ω → ℝ) (fun θ => α θ μ)

/-- Implementability by an IC and IR two-stage mechanism (Equation 5). -/
def TwoStageImplementable (M : Model Ω Θ A) (ϑ : A → Θ → Ω → ℝ) : Prop :=
  ∃ (β : Ω → Measure (Belief Ω)) (α : Θ → Belief Ω → A → ℝ),
    IsICIRTwoStage M β α ∧ ϑ = twoStageOutcome M.μ0 M.f β α

/-- The designer's expected payoff `E[w]` from a two-stage mechanism. -/
noncomputable def twoStageValue (M : Model Ω Θ A) (w : A → Θ → Ω → ℝ)
    (β : Ω → Measure (Belief Ω)) (α : Θ → Belief Ω → A → ℝ) : ℝ :=
  ∑ ω, M.μ0 ω * ∑ θ, M.f ω θ * ∫ μ, ∑ a, α θ μ a * w a θ ω ∂(β ω)

/-- `β` induces at most `n` beliefs: `τ_β` is carried by a finite set of at most `n` beliefs. -/
def InducesAtMostBeliefs (μ0 : Ω → ℝ) (β : Ω → Measure (Belief Ω)) (n : ℕ) : Prop :=
  ∃ S : Finset (Belief Ω), S.card ≤ n ∧ beliefDist μ0 β (↑S)ᶜ = 0

/-! ### Calibrated mechanisms (Definitions 1–2, `N = 1`) -/

/-- A mechanism `φ : Θ × Ω × [0,1] → Δ(A)` (Equation 2), measurable in `ε`. -/
def IsMechanism (φ : Θ → Ω → unitInterval → A → ℝ) : Prop :=
  (∀ θ ω ε, φ θ ω ε ∈ stdSimplex ℝ A) ∧ ∀ θ ω a, Measurable (fun ε => φ θ ω ε a)

/-- The calibrated information structure of a single agent (Definition 1 with `N = 1`):
`π_φ(ω,ε) = φ(·,ω,ε) ∈ Δ(A)^Θ`. -/
def calibSignal (φ : Θ → Ω → unitInterval → A → ℝ) (ω : Ω) (ε : unitInterval) : Θ → A → ℝ :=
  fun θ a => φ θ ω ε a

/-- The law of a signal `π : Ω × [0,1] → X` when `ω ~ μ0` and `ε ~ U[0,1]` are independent. -/
noncomputable def signalDist {X : Type*} [MeasurableSpace X] (μ0 : Ω → ℝ)
    (π : Ω → unitInterval → X) : Measure X :=
  ∑ ω, ENNReal.ofReal (μ0 ω) • (volume : Measure unitInterval).map (π ω)

/-- `T` is a posterior map (disintegration of `μ0 ⊗ λ` along the signal `π`, Appendix B):
`μ0(ω) λ{ε : π(ω,ε) ∈ B} = ∫_B T(s)(ω) τ(ds)` for all `ω` and Borel `B`. -/
def IsPosteriorMap {X : Type*} [MeasurableSpace X] (μ0 : Ω → ℝ) (π : Ω → unitInterval → X)
    (T : X → Belief Ω) : Prop :=
  Measurable T ∧ ∀ (ω : Ω) (B : Set X), MeasurableSet B →
    ENNReal.ofReal (μ0 ω) * (volume : Measure unitInterval) (π ω ⁻¹' B) =
      ∫⁻ s in B, ENNReal.ofReal (((T s : Belief Ω) : Ω → ℝ) ω) ∂(signalDist μ0 π)

/-- `φ ∈ M_cal` (Definition 2, `N = 1`): for almost every signal `s* = π_φ(ω,ε)`, every type
`θ` prefers truthful reporting (`IC(θ,s*)`) and participation (`IR(θ,s*)`) given her posterior. -/
def CalibICIR (M : Model Ω Θ A) (φ : Θ → Ω → unitInterval → A → ℝ) : Prop :=
  ∃ T : (Θ → A → ℝ) → Belief Ω, IsPosteriorMap M.μ0 (calibSignal φ) T ∧
    ∀ ω, 0 < M.μ0 ω → ∀ᵐ ε ∂(volume : Measure unitInterval),
      ICAt M ((T (calibSignal φ ω ε) : Belief Ω) : Ω → ℝ) (calibSignal φ ω ε) ∧
      IRAt M ((T (calibSignal φ ω ε) : Belief Ω) : Ω → ℝ) (calibSignal φ ω ε)

/-- The outcome distribution of `φ` under truthful full participation:
`ϑ(a,θ,ω) = μ0(ω) f(θ|ω) ∫₀¹ φ(θ,ω,ε)(a) dε`. -/
noncomputable def calibOutcome (M : Model Ω Θ A) (φ : Θ → Ω → unitInterval → A → ℝ) :
    A → Θ → Ω → ℝ :=
  fun a θ ω => M.μ0 ω * M.f ω θ * ∫ ε, φ θ ω ε a

/-- `ϑ` is implementable by an incentive compatible and individually rational calibrated
mechanism. -/
def CalibImplementable (M : Model Ω Θ A) (ϑ : A → Θ → Ω → ℝ) : Prop :=
  ∃ φ : Θ → Ω → unitInterval → A → ℝ, IsMechanism φ ∧ CalibICIR M φ ∧ ϑ = calibOutcome M φ

/-- The designer's expected payoff `E[w(φ(θ,ω,ε),θ,ω)]` (objective of `OPT_cal`). -/
noncomputable def calibValue (M : Model Ω Θ A) (w : A → Θ → Ω → ℝ)
    (φ : Θ → Ω → unitInterval → A → ℝ) : ℝ :=
  ∑ ω, M.μ0 ω * ∑ θ, M.f ω θ * ∫ ε, ∑ a, φ θ ω ε a * w a θ ω

/-- `φ` induces at most `n` allocation rules: its calibrated information structure takes at most
`n` values. -/
def InducesAtMostRules (φ : Θ → Ω → unitInterval → A → ℝ) (n : ℕ) : Prop :=
  ∃ S : Finset (Θ → A → ℝ), S.card ≤ n ∧ ∀ ω ε, calibSignal φ ω ε ∈ S

end CalibMechDesign


